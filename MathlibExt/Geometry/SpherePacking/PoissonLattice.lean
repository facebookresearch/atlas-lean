/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`SpherePacking/CohnElkies/PoissonSummationGeneral.lean` (`thefundamentaltheor3m/Sphere-Packing-Lean`
at commit 5df95c5124ba691f0d377dbe8a54d6972276b0ef):
The source file names no copyright holder or authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted portions: the Fourier transform under a linear change of variables, the standard lattice
and its dual, and the reduction of Poisson summation over a full-rank lattice to the standard
lattice. Changes made: ported to Lean 4.36 and Mathlib v4.36.0, moved into the `MathlibExt`
namespace, and replaced the source's proof of Poisson summation over `ℤ^d` by
`SchwartzMap.tsum_eq_tsum_fourier_euclideanSpace` from
`MathlibExt.Analysis.Fourier.PoissonSummation`; added the Fourier transform of a rescaled Schwartz
function (`MathlibExt.Fourier.fourier_comp_smulOfNeZero_apply`).
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.RCLike.Inner
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import MathlibExt.Analysis.Fourier.PoissonSummation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Poisson summation over a full-rank lattice

For a Schwartz function `f : ℝ^d → ℂ`, a full-rank discrete `ℤ`-lattice `L ⊆ ℝ^d` with dual
lattice `L*` (for the Euclidean inner product) and a point `v`,
`∑_{ℓ ∈ L} f (v + ℓ) = (1 / covolume L) ∑_{m ∈ L*} 𝓕 f m · exp (2πi ⟪v, m⟫)`
(`MathlibExt.EuclideanLattice.poissonSummation_lattice`). The case `L = ℤ^d` is
`SchwartzMap.tsum_eq_tsum_fourier_euclideanSpace`; the general case follows by the linear change of
variables sending a basis of `ℤ^d` to a basis of `L`
(`MathlibExt.Fourier.fourier_comp_linearEquiv`).
For a Schwartz function `f` on `ℝⁿ` and `c ≠ 0`, the Fourier transform of `x ↦ f (c • x)` is
`w ↦ |c|⁻ⁿ • 𝓕 f (c⁻¹ • w)` (`MathlibExt.Fourier.fourier_comp_smulOfNeZero_apply`).
-/

open scoped BigOperators FourierTransform Real InnerProductSpace
open MeasureTheory Module

namespace MathlibExt.Fourier

section FourierLinearEquiv

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Change-of-variables for the Fourier transform under an invertible linear map. For
`A : V ≃ₗ[ℝ] V`, `𝓕 (f ∘ A) w = |det A|⁻¹ • 𝓕 f ((A.symm).adjoint w)`. -/
public theorem fourier_comp_linearEquiv (A : V ≃ₗ[ℝ] V) (f : V → ℂ) (w : V) :
    𝓕 (fun x ↦ f (A x)) w =
      (abs (LinearMap.det (A : V →ₗ[ℝ] V)))⁻¹ •
        𝓕 f (((A.symm : V ≃ₗ[ℝ] V).toLinearMap).adjoint w) := by
  simp only [Real.fourier_eq]
  let g : V → ℂ := fun y ↦ Real.fourierChar (-(inner ℝ (A.symm y) w)) • f y
  let e : V ≃ᵐ V := A.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  calc (∫ x : V, Real.fourierChar (-(inner ℝ x w)) • f (A x)) =
        ∫ y : V, g y ∂Measure.map (⇑A) (volume : Measure V) := by
          simpa [g, e] using (MeasureTheory.integral_map_equiv (μ := (volume : Measure V)) e g).symm
    _ = (abs (LinearMap.det (A : V →ₗ[ℝ] V)))⁻¹ • ∫ y : V, g y := by
          rw [show Measure.map (⇑A) (volume : Measure V) =
              ENNReal.ofReal |(LinearMap.det (A : V →ₗ[ℝ] V))⁻¹| • (volume : Measure V) by
            simpa using Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure V))
              (LinearEquiv.isUnit_det' A).ne_zero, MeasureTheory.integral_smul_measure]
          rw [show ((ENNReal.ofReal |(LinearMap.det (A : V →ₗ[ℝ] V))⁻¹|).toReal : ℝ) =
            |LinearMap.det (A : V →ₗ[ℝ] V)|⁻¹ by simp [abs_inv]]
    _ = _ := by simp [g, show (fun y : V ↦ Real.fourierChar (-(inner ℝ (A.symm y) w)) • f y) =
                    fun y : V ↦
                      Real.fourierChar (-(inner ℝ y
                        (((A.symm : V ≃ₗ[ℝ] V).toLinearMap).adjoint w))) • f y by
                  funext y; simp [LinearMap.adjoint_inner_right]]

end FourierLinearEquiv

/-- **Fourier transform of a rescaled Schwartz function.** For `c ≠ 0` and a Schwartz function
`f : ℝⁿ → ℂ`, the Fourier transform of `x ↦ f (c • x)` (the composition of `f` with the scaling
`LinearEquiv.smulOfNeZero c hc`) at `w` is `(|c| ^ n)⁻¹ • 𝓕 f (c⁻¹ • w)`. -/
public theorem fourier_comp_smulOfNeZero_apply {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) (w : EuclideanSpace ℝ (Fin n)) :
    𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (LinearEquiv.smulOfNeZero (K := ℝ) (M := EuclideanSpace ℝ (Fin n)) c
          hc).toContinuousLinearEquiv f) w =
      (|c| ^ n)⁻¹ • 𝓕 f (c⁻¹ • w) := by
  set A := LinearEquiv.smulOfNeZero (K := ℝ) (M := EuclideanSpace ℝ (Fin n)) c hc
  have hA : (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = c • LinearMap.id := by
    ext x; simp [A]
  have hsymm : ((A.symm : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = c⁻¹ • LinearMap.id := by
    refine LinearMap.ext fun y => ?_
    change A.symm y = _
    rw [LinearEquiv.symm_apply_eq]
    simp [A, smul_smul, hc]
  have hfun : (⇑(SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv f) :
      EuclideanSpace ℝ (Fin n) → ℂ) = fun y => f (A y) := by
    funext y; simp
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, hfun, fourier_comp_linearEquiv A (⇑f) w,
    hA, hsymm, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace,
    Fintype.card_fin, abs_pow, map_smulₛₗ, LinearMap.adjoint_id]
  simp

end MathlibExt.Fourier

namespace MathlibExt.EuclideanLattice

open MathlibExt.Fourier

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/--
Reindex the chosen `ℤ`-basis of a full-rank lattice in `ℝ^d` by `Fin d`.

This is useful for building `Basis (Fin d) ℤ Λ` via `.reindex` without carrying around an
abstract basis-index type.
-/
public noncomputable def latticeBasisIndexEquiv (Λ : Submodule ℤ E)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    (Module.Free.ChooseBasisIndex ℤ Λ) ≃ (Fin d) := by
  refine Fintype.equivFinOfCardEq ?_
  rw [← Module.finrank_eq_card_chooseBasisIndex (R := ℤ) (M := Λ),
    ZLattice.rank (K := ℝ) (L := Λ),
    finrank_euclideanSpace, Fintype.card_fin]

section StandardLattice

/-- The standard `ℤ`-lattice in `E = ℝ^d`, i.e. the span of the standard basis over `ℤ`. -/
@[expose] public noncomputable def standardLattice (d : ℕ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℤ (Set.range ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis))

namespace standardLattice

/-- The standard lattice is discrete. -/
public instance instDiscreteTopology : DiscreteTopology (standardLattice d) := by
  unfold standardLattice; infer_instance

/-- The standard lattice spans `ℝ^d` over `ℝ`. -/
public instance instIsZLattice : IsZLattice ℝ (standardLattice d) := by
  unfold standardLattice; infer_instance

end standardLattice

/-- Embed an integer vector `k : ℤ^d` into `E = ℝ^d`. -/
@[expose] public noncomputable def intVec (k : Fin d → ℤ) : E :=
  WithLp.toLp (2 : ENNReal) (fun i : Fin d => (k i : ℝ))

/-- The coordinates of `intVec k` are the integers `k i`. -/
@[simp] public lemma intVec_apply (k : Fin d → ℤ) (i : Fin d) :
    intVec (d := d) k i = (k i : ℝ) := by simp [intVec]

/-- Every integer vector lies in the standard lattice. -/
public lemma intVec_mem_standardLattice (k : Fin d → ℤ) :
    intVec (d := d) k ∈ standardLattice d := by
  rw [show intVec (d := d) k =
      ∑ i : Fin d, (k i) • ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis i) by
    ext j; simp [intVec, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      Pi.single_apply]]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Every element of the standard lattice comes from an integer vector via `intVec`. -/
public lemma exists_intVec_eq_of_mem_standardLattice (x : E)
    (hx : x ∈ standardLattice d) : ∃ n : Fin d → ℤ, x = intVec (d := d) n := by
  choose n hn using (Module.Basis.mem_span_iff_repr_mem (R := ℤ)
    (b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis) x).1
    (by simpa [standardLattice] using hx)
  exact ⟨n, by ext i; simpa [intVec_apply] using (hn i).symm⟩

/-- The dual of the standard lattice (for the Euclidean inner product) is the standard lattice. -/
public lemma dualSubmodule_standardLattice_eq :
    LinearMap.BilinForm.dualSubmodule (B := (innerₗ E : LinearMap.BilinForm ℝ E))
        (standardLattice d) = standardLattice d := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx y hy ↦ ?_⟩
  · choose n hn using show ∀ i : Fin d, ∃ n : ℤ, (n : ℝ) = x i from fun i ↦ by
      rcases Submodule.mem_one.mp (show inner ℝ x (EuclideanSpace.basisFun (Fin d) ℝ i) ∈
          (1 : Submodule ℤ ℝ) by
        simpa [innerₗ_apply_apply] using hx _ (Submodule.subset_span ⟨i, by simp⟩)) with ⟨n, hn⟩
      exact ⟨n, by simpa [-EuclideanSpace.basisFun_apply] using hn⟩
    exact (show x = intVec (d := d) n by ext i; simp [intVec_apply, hn i]) ▸
      intVec_mem_standardLattice (d := d) n
  · rcases exists_intVec_eq_of_mem_standardLattice (d := d) x hx with ⟨n, rfl⟩
    rcases exists_intVec_eq_of_mem_standardLattice (d := d) y hy with ⟨m, rfl⟩
    exact Submodule.mem_one.mpr ⟨∑ i : Fin d, n i * m i, by
      simp only [innerₗ_apply_apply, intVec, PiLp.inner_apply, map_sum, Int.cast_mul,
        algebraMap_int_eq, eq_intCast]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show inner ℝ ((n i : ℝ)) ((m i : ℝ)) = (n i : ℝ) * (m i : ℝ) from
        (RCLike.inner_apply' (n i : ℝ) (m i : ℝ)).trans (by simp)]⟩


/-- **The standard lattice is unimodular.** The standard lattice `ℤ^d ⊆ ℝ^d` has covolume `1`. -/
public lemma covolume_standardLattice : ZLattice.covolume (standardLattice d) = 1 := by
  let b₀ : Basis (Fin d) ℝ E := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let b : Basis (Fin d) ℤ (standardLattice d) :=
    Basis.span (b₀.linearIndependent.restrict_scalars' ℤ)
  have hb : ((↑) : standardLattice d → E) ∘ b = b₀ := funext fun i ↦
    congrArg Subtype.val (Basis.span_apply _ i)
  have hvol : (volume : Measure E).real (ZSpan.fundamentalDomain b₀) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume),
      OrthonormalBasis.coe_toBasis, measureReal_def, OrthonormalBasis.volume_parallelepiped,
      ENNReal.toReal_one]
  rw [ZLattice.covolume_eq_det_mul_measureReal (L := standardLattice d) (μ := volume) b b₀, hb,
    Basis.det_self, abs_one, one_mul, hvol]

/-- **Integer vectors and the standard lattice.** The bijection `n ↦ intVec n` between integer
vectors `Fin d → ℤ` and the standard lattice `ℤ^d ⊆ ℝ^d`. -/
@[expose] public noncomputable def equivIntVec : (Fin d → ℤ) ≃ standardLattice d :=
  Equiv.ofBijective
    (fun n : Fin d → ℤ => ⟨intVec (d := d) n, intVec_mem_standardLattice (d := d) n⟩)
    ⟨fun a b hab => funext fun i => by
      simpa [intVec_apply] using congrArg (fun x : E => x i) (congrArg Subtype.val hab),
    fun ℓ =>
      let ⟨n, hn⟩ := exists_intVec_eq_of_mem_standardLattice (d := d) (x := (ℓ : E)) ℓ.property
      ⟨n, Subtype.ext hn.symm⟩⟩

/-- **The equivalence with integer vectors is `intVec`.** The standard-lattice vector attached to
`n : ℤ^d` by `equivIntVec` is `intVec n`. -/
@[simp] public lemma coe_equivIntVec (n : Fin d → ℤ) :
    ((equivIntVec (d := d) n : standardLattice d) : E) = intVec n := rfl

/-- **Poisson summation over `ℤ^d`.** For a Schwartz function `f : ℝ^d → ℂ` and `v : ℝ^d`, the sum
of `f (v + ℓ)` over the standard lattice `ℓ ∈ ℤ^d` equals the sum over `n ∈ ℤ^d` of
`𝓕 f n · exp (2πi ⟪v, n⟫)`. -/
public theorem poissonSummation_standard (f : SchwartzMap E ℂ) (v : E) :
    (∑' ℓ : standardLattice d, f (v + (ℓ : E))) =
      ∑' n : Fin d → ℤ,
        (𝓕 (fun x : E => f x) (intVec (d := d) n)) *
          Complex.exp (2 * Real.pi * Complex.I * ⟪v, intVec (d := d) n⟫_[ℝ]) := by
  rw [← (equivIntVec (d := d)).tsum_eq]
  have h := SchwartzMap.tsum_eq_tsum_fourier_euclideanSpace f v
  have hχ (n : Fin d → ℤ) :
      (𝐞 ⟪(WithLp.toLp 2 (fun i ↦ (n i : ℝ)) : E), v⟫_ℝ : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I * ⟪v, intVec (d := d) n⟫_[ℝ]) := by
    rw [Real.fourierChar_apply, real_inner_comm, RCLike.inner_eq_wInner_one]
    congr 1
    push_cast
    simp only [intVec]
    ring
  simp only [hχ] at h
  exact h

end StandardLattice

/-- The dual `ℤ`-lattice with respect to the Euclidean inner product. -/
public noncomputable abbrev dualLattice (L : Submodule ℤ E) : Submodule ℤ E :=
  LinearMap.BilinForm.dualSubmodule (B := (innerₗ E : LinearMap.BilinForm ℝ E)) L

private noncomputable def zBasis (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    Basis (Fin d) ℤ L :=
  (Module.Free.chooseBasis ℤ L).reindex (latticeBasisIndexEquiv L)

private noncomputable def rBasis (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    Basis (Fin d) ℝ E := (zBasis (d := d) L).ofZLatticeBasis ℝ L

private noncomputable def stdBasis : Basis (Fin d) ℝ E :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

private noncomputable def A (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] : E ≃ₗ[ℝ] E :=
  (stdBasis (d := d)).equiv (rBasis (d := d) L) (Equiv.refl (Fin d))

@[simp] private lemma A_apply_stdBasis (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (i : Fin d) : (A (d := d) L) ((stdBasis (d := d)) i) = (rBasis (d := d) L) i := by
  simpa [A, stdBasis, rBasis] using Basis.equiv_apply
    (b := stdBasis (d := d)) (b' := rBasis (d := d) L) (e := Equiv.refl _) (i := i)

private lemma map_standardLattice_eq (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    Submodule.map ((A (d := d) L).toLinearMap.restrictScalars ℤ)
        (standardLattice d) = L := calc
    Submodule.map ((A (d := d) L).toLinearMap.restrictScalars ℤ) (standardLattice d) =
        Submodule.span ℤ ((fun a : E => (A (d := d) L) a) '' Set.range (stdBasis (d := d))) := by
          simp [standardLattice, stdBasis, Submodule.map_span]
    _ = Submodule.span ℤ (Set.range (rBasis (d := d) L)) := by
        rw [show (fun a : E => (A (d := d) L) a) '' (Set.range (stdBasis (d := d))) =
            Set.range (rBasis (d := d) L) from by
          simpa [show (fun a : E => (A (d := d) L) a) ∘ stdBasis (d := d) = rBasis (d := d) L from
            by funext i; simp [Function.comp]] using
            (Set.range_comp (g := fun a : E => (A (d := d) L) a) (f := stdBasis (d := d))).symm]
    _ = L := by simpa [rBasis] using
        Module.Basis.ofZLatticeBasis_span (K := ℝ) (L := L) (b := zBasis (d := d) L)

section CovolumeDet

variable (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]

private lemma covolume_eq_abs_det_A :
    ZLattice.covolume L =
      abs ((LinearMap.det : (E →ₗ[ℝ] E) →* ℝ) ((A L).toLinearMap)) := by
  have hvol : (volume : Measure E).real
      (ZSpan.fundamentalDomain ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis)) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume),
      OrthonormalBasis.coe_toBasis, measureReal_def, OrthonormalBasis.volume_parallelepiped,
      ENNReal.toReal_one]
  have hr : rBasis (d := d) L = fun i : Fin d => (zBasis (d := d) L i : E) :=
    funext fun i => by simp [rBasis]
  have hcovol : ZLattice.covolume L =
      |(stdBasis (d := d)).det (fun i : Fin d => (zBasis (d := d) L i : E))| := by
    simpa [stdBasis, hvol, Function.comp_def] using
      ZLattice.covolume_eq_det_mul_measureReal (L := L) (b := zBasis (d := d) L)
        (b₀ := stdBasis (d := d)) (μ := (volume : Measure E))
  rw [hcovol, ← hr]; simp [A, stdBasis]

end CovolumeDet

section PoissonSummationLattices

variable (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]

private noncomputable abbrev Aₗ : E ≃ₗ[ℝ] E := A L
private noncomputable abbrev Bₗ : E →ₗ[ℝ] E := (Aₗ L).symm.toLinearMap.adjoint
private noncomputable abbrev Aadjₗ : E →ₗ[ℝ] E := (Aₗ L).toLinearMap.adjoint

private noncomputable def equivStandardLattice : standardLattice d ≃ₗ[ℤ] L :=
  (LinearEquiv.restrictScalars ℤ (Aₗ L)).ofSubmodules (standardLattice d) L
    (by simpa [LinearEquiv.restrictScalars_apply] using map_standardLattice_eq (d := d) L)

@[simp] private lemma equivStandardLattice_apply (x : standardLattice d) :
    ((equivStandardLattice (d := d) L x : L) : E) = (Aₗ L) x := by simp [equivStandardLattice]

private lemma Bₗ_comp_Aadjₗ : (Bₗ L ∘ₗ Aadjₗ L) = (LinearMap.id : E →ₗ[ℝ] E) := by
  simp [Bₗ, Aadjₗ, ← LinearMap.adjoint_comp,
    show (Aₗ L).toLinearMap ∘ₗ (Aₗ L).symm.toLinearMap = LinearMap.id from by ext x; simp]

private noncomputable def adjointSymmEquiv : E ≃ₗ[ℝ] E where
  toLinearMap := Bₗ L
  invFun := Aadjₗ L
  left_inv x := by
    simpa using congrArg (fun f : E →ₗ[ℝ] E => f x) (show Aadjₗ L ∘ₗ Bₗ L = LinearMap.id by
      simp [Bₗ, Aadjₗ, ← LinearMap.adjoint_comp,
        show (Aₗ L).symm.toLinearMap ∘ₗ (Aₗ L).toLinearMap = LinearMap.id from by ext x; simp])
  right_inv x := by simpa using congrArg (fun f : E →ₗ[ℝ] E => f x) (Bₗ_comp_Aadjₗ L)

@[simp] private lemma adjointSymmEquiv_apply (x : E) : adjointSymmEquiv L x = Bₗ L x := rfl

@[simp] private lemma adjointSymmEquiv_toLinearMap :
    (adjointSymmEquiv L : E →ₗ[ℝ] E) = Bₗ L := rfl

private lemma map_standardLattice_adjointSymm_eq_dualSubmodule :
    Submodule.map ((Bₗ L).restrictScalars ℤ) (standardLattice d) = dualLattice (d := d) L := by
  ext x
  have hdualStd : dualLattice (d := d) (standardLattice d) = standardLattice d := by
    simpa [dualLattice] using dualSubmodule_standardLattice_eq (d := d)
  refine ⟨?_, fun hx => ⟨(Aadjₗ L) x, ?_, ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩ z hz
    obtain ⟨w, hw, rfl⟩ : (z : E) ∈
        Submodule.map ((Aₗ L).toLinearMap.restrictScalars ℤ) (standardLattice d) := by
      simpa [Aₗ, map_standardLattice_eq (d := d) L] using hz
    simpa [dualLattice, innerₗ_apply_apply,
      show inner ℝ ((Bₗ L) y) ((Aₗ L) w) = inner ℝ y w from by
        simpa [Bₗ, Aₗ] using LinearMap.adjoint_inner_left
          ((Aₗ L).symm.toLinearMap) ((Aₗ L) w) y] using
      (by simpa [hdualStd] using hy : y ∈ dualLattice (d := d) (standardLattice d)) w hw
  · suffices hydual : (Aadjₗ L) x ∈ dualLattice (d := d) (standardLattice d) by
      simpa [hdualStd] using hydual
    intro w hw
    have hwL : (Aₗ L) w ∈ L := by
      have : (Aₗ L) w ∈ Submodule.map ((Aₗ L).toLinearMap.restrictScalars ℤ)
          (standardLattice d) := ⟨w, hw, rfl⟩
      simpa [Aₗ, map_standardLattice_eq (d := d) L] using this
    simpa [dualLattice, innerₗ_apply_apply,
      show inner ℝ ((Aadjₗ L) x) w = inner ℝ x ((Aₗ L) w) from by
        simpa [Aadjₗ, Aₗ] using LinearMap.adjoint_inner_left ((Aₗ L).toLinearMap) w x] using
      hx ((Aₗ L) w) hwL
  · simpa using congrArg (fun f : E →ₗ[ℝ] E => f x) (Bₗ_comp_Aadjₗ L)

/-- LHS rewrite for `poissonSummation_lattice`: pull back the lattice sum along `A`. -/
private lemma poissonSummation_lattice_lhs (f : SchwartzMap E ℂ) (v : E) :
    (∑' ℓ : standardLattice d, f (v + (Aₗ L) (ℓ : E))) =
      ∑' ℓ : L, f (v + (ℓ : E)) := by
  simpa [equivStandardLattice_apply] using
    (equivStandardLattice (d := d) L).toEquiv.tsum_eq (f := fun ℓ : L => f (v + (ℓ : E)))

/-- Inner-product rewrite for exponentials: `⟪A.symm v, w⟫ = ⟪v, B w⟫`. -/
private lemma poissonSummation_lattice_inner_swap (v w : E) :
    ⟪(Aₗ L).symm v, w⟫_[ℝ] = ⟪v, (Bₗ L) w⟫_[ℝ] := by
  rw [show ⟪(Aₗ L).symm v, w⟫_[ℝ] = inner ℝ ((Aₗ L).symm v) w from
      (RCLike.inner_eq_wInner_one _ _).symm,
    show ⟪v, (Bₗ L) w⟫_[ℝ] = inner ℝ v ((Bₗ L) w) from
      (RCLike.inner_eq_wInner_one _ _).symm]
  simpa [Bₗ] using
    (LinearMap.adjoint_inner_right (((Aₗ L).symm : E ≃ₗ[ℝ] E).toLinearMap) v w).symm

/-- RHS rewrite for `poissonSummation_lattice`: descend the standard-lattice dual sum
to the dual lattice `L*` along `B = (A.symm).adjoint`. -/
private lemma poissonSummation_lattice_rhs (f : SchwartzMap E ℂ) (v : E) :
    (∑' n : Fin d → ℤ,
        (𝓕 (fun x : E => f ((Aₗ L) x))
          (intVec (d := d) n)) *
          Complex.exp (2 * π * Complex.I *
            ⟪(Aₗ L).symm v, intVec (d := d) n⟫_[ℝ])) =
      (1 / ZLattice.covolume L) *
        ∑' m : dualLattice (d := d) L,
          (𝓕 (fun x : E => f x) m) * Complex.exp (2 * π * Complex.I * ⟪v, m⟫_[ℝ]) := by
  let F : dualLattice (d := d) L → ℂ :=
    fun m => (𝓕 (fun x : E => f x) m) * Complex.exp (2 * π * Complex.I * ⟪v, m⟫_[ℝ])
  let detA : ℝ := (LinearMap.det : (E →ₗ[ℝ] E) →* ℝ) ((Aₗ L) : E →ₗ[ℝ] E)
  let cC : ℂ := ((abs detA)⁻¹ : ℝ)
  let iv : (Fin d → ℤ) → E := intVec (d := d)
  have hfourier (w : E) : 𝓕 (fun x : E => f ((Aₗ L) x)) w =
      cC * 𝓕 (fun x : E => f x) ((Bₗ L) w) := by
    simpa [Bₗ, detA, cC, Complex.real_smul] using
      fourier_comp_linearEquiv
        (A := Aₗ L) (f := fun x : E => f x) w
  rw [show (∑' n : Fin d → ℤ, (𝓕 (fun x : E => f ((Aₗ L) x)) (iv n)) *
            Complex.exp (2 * π * Complex.I * ⟪(Aₗ L).symm v, iv n⟫_[ℝ])) =
        cC * ∑' m : dualLattice (d := d) L, F m from by
    rw [← (equivIntVec.trans
      ((LinearEquiv.restrictScalars ℤ (adjointSymmEquiv L)).ofSubmodules _ _ <| by
          simpa [LinearEquiv.restrictScalars_apply] using
            map_standardLattice_adjointSymm_eq_dualSubmodule (d := d) (L := L)).toEquiv).tsum_eq
      (f := F), ← tsum_mul_left]
    exact tsum_congr fun n ↦ by
      simpa [F, mul_assoc, poissonSummation_lattice_inner_swap (L := L) v (w := iv n)] using
        congrArg (· * Complex.exp (2 * π * Complex.I * ⟪v, (Bₗ L) (iv n)⟫_[ℝ]))
          (hfourier (w := iv n))]
  simp [F, cC, show ZLattice.covolume L = abs detA from by
    simpa [Aₗ, detA] using covolume_eq_abs_det_A (d := d) (L := L), one_div]

/-- **Poisson summation over a full-rank lattice.** For a full-rank discrete `ℤ`-lattice
`L ⊆ ℝ^d`, a Schwartz function `f : ℝ^d → ℂ` and `v : ℝ^d`,
`∑_{ℓ ∈ L} f (v + ℓ) = (1 / covolume L) ∑_{m ∈ L*} 𝓕 f m · exp (2πi ⟪v, m⟫)`, where `L*` is the
dual lattice for the Euclidean inner product. -/
public theorem poissonSummation_lattice (f : SchwartzMap E ℂ) (v : E) :
    (∑' ℓ : L, f (v + (ℓ : E))) =
      (1 / ZLattice.covolume L) *
        ∑' m : dualLattice (d := d) L,
          (𝓕 (fun x : E => f x) m) * Complex.exp (2 * π * Complex.I * ⟪v, m⟫_[ℝ]) := by
  let A : E ≃ₗ[ℝ] E := Aₗ L
  let g : SchwartzMap E ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv f
  have hlhs : (∑' ℓ : standardLattice d, g (A.symm v + (ℓ : E))) =
      ∑' ℓ : L, f (v + (ℓ : E)) := by
    rw [tsum_congr (fun ℓ : standardLattice d => by simp [g, map_add] :
      ∀ ℓ : standardLattice d, g (A.symm v + (ℓ : E)) = f (v + A (ℓ : E)))]
    exact poissonSummation_lattice_lhs (L := L) f v
  have hrhs : (∑' n : Fin d → ℤ,
        (𝓕 (fun x : E => g x) (intVec (d := d) n)) *
          Complex.exp (2 * π * Complex.I *
            ⟪A.symm v, intVec (d := d) n⟫_[ℝ])) =
      (1 / ZLattice.covolume L) *
        ∑' m : dualLattice (d := d) L,
          (𝓕 (fun x : E => f x) m) * Complex.exp (2 * π * Complex.I * ⟪v, m⟫_[ℝ]) := by
    simpa [g, A] using poissonSummation_lattice_rhs (L := L) f v
  simpa [hlhs, hrhs] using
    poissonSummation_standard
      (d := d) (f := g) (v := A.symm v)

end PoissonSummationLattices

end MathlibExt.EuclideanLattice
