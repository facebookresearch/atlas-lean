/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Algebra.Module.ZLattice.Summable
public import MathlibExt.Geometry.SpherePackingDensityFour

/-!
# The Cohn–Elkies linear programming bound for periodic configurations

Source: H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Annals of
Mathematics 157 (2003), 689--714, arXiv:math/0110009, Theorem 3.1 and its proof via
Poisson summation (Section 3).

A lattice in `EuclideanSpace ℝ ι` is written as the image `A(ℤ^ι)` of the integer points
under a continuous linear equivalence `A`; its covolume is `|det A|` and its dual lattice is
`(A⁻¹)†(ℤ^ι)`.

* `integral_comp_continuousLinearEquiv`: `∫ h(Av) dv = |det A|⁻¹ ∫ h`.
* `fourier_comp_continuousLinearEquiv`: `𝓕(f ∘ A)(ξ) = |det A|⁻¹ 𝓕 f((A⁻¹)† ξ)`.
* `tsum_eq_tsum_fourier_lattice`: Poisson summation over a general full-rank lattice,
  derived from `SchwartzMap.tsum_eq_tsum_fourier_euclideanSpace`.
* `cohnElkies_periodic_upperBound`: Theorem 3.1 of Cohn–Elkies in count form. If the
  translates `x_j + A(ℤ^ι)` of `N` offsets are pairwise at distance at least `r`, and the
  Schwartz function `f` has `Re f ≤ 0` outside the ball of radius `r` and `Re 𝓕 f ≥ 0`
  everywhere, then `N · Re 𝓕 f(0) ≤ |det A| · Re f(0)`.

Only real parts are constrained, so no realness or radiality of `f` is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Real Complex WithLp
open scoped FourierTransform InnerProductSpace ComplexConjugate SchwartzMap

noncomputable section

namespace MathlibExt.Analysis.Fourier.CohnElkiesLP

variable {ι : Type*} [Fintype ι]

/-- **Integer points.** The point of `EuclideanSpace ℝ ι` with integer coordinates `n`. -/
def intPt (n : ι → ℤ) : EuclideanSpace ℝ ι := toLp 2 (fun i => (n i : ℝ))

omit [Fintype ι] in
theorem intPt_zero : intPt (0 : ι → ℤ) = 0 := by
  ext i; simp [intPt]

omit [Fintype ι] in
theorem intPt_eq_zero_iff (n : ι → ℤ) : intPt n = 0 ↔ n = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ intPt_zero⟩
  funext i
  have := congrArg (fun v : EuclideanSpace ℝ ι => v i) h
  simpa [intPt] using this

/-- **Lattice determinant.** For a continuous linear equivalence `A` of `EuclideanSpace ℝ ι`,
the absolute value of its determinant: the covolume of the lattice `A(ℤ^ι)`. -/
def latticeDet (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) : ℝ :=
  |LinearMap.det (A.toLinearEquiv.toLinearMap)|

/-- **Dual-lattice map.** The adjoint of `A⁻¹`, which maps `ℤ^ι` onto the dual lattice of
`A(ℤ^ι)`. -/
def dualMap (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  ContinuousLinearMap.adjoint (A.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)

omit [Fintype ι] in
/-- The integer lattice `ℤ^ι` has covolume one. -/
theorem latticeDet_refl :
    latticeDet (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ ι)) = 1 := by
  rw [latticeDet, show (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ ι)).toLinearEquiv.toLinearMap
    = LinearMap.id from rfl, LinearMap.det_id, abs_one]

omit [Fintype ι] in
theorem det_ne_zero (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    LinearMap.det (A.toLinearEquiv.toLinearMap) ≠ 0 :=
  (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero

omit [Fintype ι] in
theorem latticeDet_pos (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) : 0 < latticeDet A :=
  abs_pos.mpr (det_ne_zero A)

/-- **Linear change of variables.** `∫ h(A v) dv = |det A|⁻¹ ∫ h(w) dw`. -/
theorem integral_comp_continuousLinearEquiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)
    (h : EuclideanSpace ℝ ι → F) :
    ∫ v, h (A v) = (latticeDet A)⁻¹ • ∫ w, h w := by
  have hemb := (A.toHomeomorph.measurableEmbedding.integral_map
    (μ := (volume : Measure (EuclideanSpace ℝ ι))) h).symm
  change ∫ v, h (A.toHomeomorph v) = _
  rw [hemb]
  have hmap : Measure.map (⇑A.toHomeomorph) (volume : Measure (EuclideanSpace ℝ ι)) =
      ENNReal.ofReal |(LinearMap.det (A.toLinearEquiv.toLinearMap))⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume (det_ne_zero A)
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]
  rfl

/-- **Fourier transform of a linear change of variables.**
`𝓕(f ∘ A)(ξ) = |det A|⁻¹ 𝓕 f((A⁻¹)† ξ)`. -/
theorem fourier_comp_continuousLinearEquiv (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)
    (f : EuclideanSpace ℝ ι → ℂ) (ξ : EuclideanSpace ℝ ι) :
    𝓕 (f ∘ A) ξ = (latticeDet A)⁻¹ • 𝓕 f (dualMap A ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_comp_continuousLinearEquiv A]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [Function.comp_apply, dualMap]
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp

/-- Integer translates of a Schwartz function are absolutely summable. -/
theorem summable_norm_schwartz_intPt (g : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    Summable fun n : ι → ℤ => ‖g (intPt n)‖ := by
  classical
  set b := (EuclideanSpace.basisFun ι ℝ).toBasis
  set L := Submodule.span ℤ (Set.range b)
  set N := Fintype.card ι + 1
  have hfin : Module.finrank ℤ L < N := by
    rw [show Module.finrank ℤ L = Fintype.card ι from
      Module.finrank_eq_card_basis (b.restrictScalars ℤ)]
    exact Nat.lt_succ_self _
  have hL : Summable fun z : L => ‖(z : EuclideanSpace ℝ ι)‖⁻¹ ^ N :=
    ZLattice.summable_norm_pow_inv L N hfin
  have hcoe : ∀ n : ι → ℤ,
      (((b.restrictScalars ℤ).equivFun.symm n : L) : EuclideanSpace ℝ ι) = intPt n := by
    intro n
    ext i
    rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
    simp only [b, Submodule.coe_smul_of_tower, Module.Basis.restrictScalars_apply]
    simp [intPt, Pi.single_apply, EuclideanSpace.basisFun_apply]
  have hsum : Summable fun n : ι → ℤ => ‖intPt n‖⁻¹ ^ N := by
    have := ((((b.restrictScalars ℤ).equivFun.toEquiv.symm.summable_iff
      (f := fun z : L => ‖(z : EuclideanSpace ℝ ι)‖⁻¹ ^ N))).mpr hL)
    refine this.congr fun n => ?_
    exact congrArg (fun v : EuclideanSpace ℝ ι => ‖v‖⁻¹ ^ N) (hcoe n)
  refine Summable.of_norm_bounded_eventually
    (g := fun n : ι → ℤ => SchwartzMap.seminorm ℝ N 0 g * ‖intPt n‖⁻¹ ^ N)
    (hsum.mul_left _) ?_
  rw [Filter.eventually_cofinite]
  refine Set.Finite.subset (s := {(0 : ι → ℤ)}) (Set.finite_singleton _) ?_
  intro n hn
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hn ⊢
  by_contra hne
  apply hn
  have hne0 : intPt n ≠ 0 := fun h => hne ((intPt_eq_zero_iff n).mp h)
  have hpos : (0 : ℝ) < ‖intPt n‖ ^ N := pow_pos (norm_pos_iff.mpr hne0) _
  have hdecay := SchwartzMap.norm_pow_mul_le_seminorm ℝ g N (intPt n)
  rw [norm_norm, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  exact hdecay

/-- Shifted integer translates of a Schwartz function are summable. -/
theorem summable_schwartz_add_intPt (g : 𝓢(EuclideanSpace ℝ ι, ℂ)) (y : EuclideanSpace ℝ ι) :
    Summable fun n : ι → ℤ => g (y + intPt n) := by
  have h := summable_norm_schwartz_intPt (SchwartzMap.compSubConstCLM ℝ (-y) g)
  refine h.of_norm.congr fun n => ?_
  simp [SchwartzMap.compSubConstCLM_apply, add_comm]

/-- **Poisson summation over a general lattice.** For a lattice `A(ℤ^ι)` with covolume
`|det A|` and dual lattice `(A⁻¹)†(ℤ^ι)`,
`∑_{n} f(x + A n) = |det A|⁻¹ ∑_{m} 𝓕 f((A⁻¹)† m) 𝐞⟪(A⁻¹)† m, x⟫`. -/
theorem tsum_eq_tsum_fourier_lattice (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) (x : EuclideanSpace ℝ ι) :
    ∑' n : ι → ℤ, f (x + A (intPt n)) =
      ((latticeDet A)⁻¹ : ℂ) * ∑' m : ι → ℤ,
        𝓕 (⇑f) (dualMap A (intPt m)) * (𝐞 ⟪dualMap A (intPt m), x⟫_ℝ : ℂ) := by
  set g : 𝓢(EuclideanSpace ℝ ι, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ A f
  have hg : ⇑g = ⇑f ∘ A := rfl
  have key := SchwartzMap.tsum_eq_tsum_fourier_euclideanSpace g (A.symm x)
  have hL : ∀ n : ι → ℤ, g (A.symm x + toLp 2 (fun i ↦ (n i : ℝ))) = f (x + A (intPt n)) := by
    intro n
    rw [hg, Function.comp_apply, map_add, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hR : ∀ m : ι → ℤ, 𝓕 g (toLp 2 (fun i ↦ (m i : ℝ))) *
      (𝐞 ⟪(toLp 2 (fun i ↦ (m i : ℝ)) : EuclideanSpace ℝ ι), A.symm x⟫_ℝ : ℂ)
      = ((latticeDet A)⁻¹ : ℂ) *
        (𝓕 (⇑f) (dualMap A (intPt m)) * (𝐞 ⟪dualMap A (intPt m), x⟫_ℝ : ℂ)) := by
    intro m
    rw [SchwartzMap.fourier_coe, hg, fourier_comp_continuousLinearEquiv]
    have hin : ⟪(toLp 2 (fun i ↦ (m i : ℝ)) : EuclideanSpace ℝ ι), A.symm x⟫_ℝ
        = ⟪dualMap A (intPt m), x⟫_ℝ := by
      rw [dualMap, ContinuousLinearMap.adjoint_inner_left]
      rfl
    rw [hin, Complex.real_smul, mul_assoc]
    push_cast
    rfl
  simp only [hL, hR] at key
  rw [key, tsum_mul_left]

/-- The lattice sum of a Schwartz function over a translated lattice is summable. -/
theorem summable_schwartz_add_lattice (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) (z : EuclideanSpace ℝ ι) :
    Summable fun n : ι → ℤ => f (z + A (intPt n)) := by
  have h := summable_schwartz_add_intPt (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ A f)
    (A.symm z)
  refine h.congr fun n => ?_
  simp [map_add]

/-- The Fourier transform of a Schwartz function is summable over a dual lattice. -/
theorem summable_norm_fourier_dualLattice (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    Summable fun m : ι → ℤ => ‖𝓕 (⇑f) (dualMap A (intPt m))‖ := by
  set g : 𝓢(EuclideanSpace ℝ ι, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ A f
  have h1 : ∀ m : ι → ℤ, 𝓕 (⇑f) (dualMap A (intPt m)) = (latticeDet A : ℂ) * (𝓕 g) (intPt m) := by
    intro m
    rw [SchwartzMap.fourier_coe, show ⇑g = ⇑f ∘ A from rfl, fourier_comp_continuousLinearEquiv,
      Complex.real_smul, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ (latticeDet_pos A).ne',
      ofReal_one, one_mul]
  have := (summable_norm_schwartz_intPt (𝓕 g)).mul_left (latticeDet A)
  refine this.congr fun m => ?_
  rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (latticeDet_pos A).le]

/-- **Cohn–Elkies Theorem 3.1, count form.** Let `A(ℤ^ι)` be a lattice of covolume `|det A|`
and let `x : κ → ℝ^ι` be finitely many offsets, pairwise distinct modulo the lattice, such that
any two distinct points of the periodic configuration `⋃ⱼ (xⱼ + A(ℤ^ι))` are at distance at
least `r`. If the Schwartz function `f` has `Re f(y) ≤ 0` for `‖y‖ ≥ r` and
`Re 𝓕 f(ξ) ≥ 0` for all `ξ`, then `|κ| · Re 𝓕 f(0) ≤ |det A| · Re f(0)`. -/
theorem cohnElkies_periodic_upperBound {κ : Type*} [Fintype κ] [Nonempty κ]
    (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) (x : κ → EuclideanSpace ℝ ι) {r : ℝ}
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ))
    (hdist : ∀ j k (n : ι → ℤ), x j - x k + A (intPt n) = 0 → j = k)
    (hsep : ∀ j k (n : ι → ℤ), x j - x k + A (intPt n) ≠ 0 →
      r ≤ ‖x j - x k + A (intPt n)‖)
    (hf : ∀ y, r ≤ ‖y‖ → (f y).re ≤ 0)
    (hFf : ∀ ξ, 0 ≤ (𝓕 (⇑f) ξ).re) :
    (Fintype.card κ : ℝ) * (𝓕 (⇑f) 0).re ≤ latticeDet A * (f 0).re := by
  classical
  set c : ℝ := (latticeDet A)⁻¹ with hc
  have hdetpos := latticeDet_pos A
  have hcpos : 0 < c := inv_pos.mpr hdetpos
  set D : (ι → ℤ) → EuclideanSpace ℝ ι := fun m => dualMap A (intPt m) with hD
  set F : (ι → ℤ) → ℂ := fun m => 𝓕 (⇑f) (D m) with hF
  set e : (ι → ℤ) → κ → ℂ := fun m j => (𝐞 ⟪D m, x j⟫_ℝ : ℂ) with he_def
  set S : (ι → ℤ) → ℂ := fun m => ∑ j, e m j with hS
  have hFsum : Summable fun m => ‖F m‖ := summable_norm_fourier_dualLattice A f
  have he : ∀ m j k, (𝐞 ⟪D m, x j - x k⟫_ℝ : ℂ) = e m j * conj (e m k) := by
    intro m j k
    rw [inner_sub_right, AddChar.map_sub_eq_div, Circle.coe_div, div_eq_mul_inv,
      ← Circle.coe_inv, Circle.coe_inv_eq_conj]
  have hsumjk : ∀ j k, Summable fun m => F m * (𝐞 ⟪D m, x j - x k⟫_ℝ : ℂ) := by
    intro j k
    refine Summable.of_norm_bounded hFsum fun m => ?_
    rw [norm_mul, Circle.norm_coe, mul_one]
  have hpair : ∀ m, ∑ j, ∑ k, F m * (𝐞 ⟪D m, x j - x k⟫_ℝ : ℂ) =
      F m * ((Complex.normSq (S m) : ℝ) : ℂ) := by
    intro m
    simp_rw [he, ← Finset.mul_sum]
    congr 1
    rw [← Complex.mul_conj, hS, map_sum, Finset.sum_mul_sum]
    simp_rw [Finset.mul_sum]
  have hT : ∀ j k, ∑' n : ι → ℤ, f (x j - x k + A (intPt n)) =
      (c : ℂ) * ∑' m, F m * (𝐞 ⟪D m, x j - x k⟫_ℝ : ℂ) := fun j k => by
    rw [tsum_eq_tsum_fourier_lattice A f (x j - x k), hc, ofReal_inv]
  -- Poisson summation for every pair of offsets, summed over the pairs.
  have htotal : ∑ j, ∑ k, ∑' n : ι → ℤ, f (x j - x k + A (intPt n)) =
      (c : ℂ) * ∑' m, F m * ((Complex.normSq (S m) : ℝ) : ℂ) := by
    simp_rw [hT, ← Finset.mul_sum]
    congr 1
    have hk : ∀ j, ∑ k, ∑' m, F m * (𝐞 ⟪D m, x j - x k⟫_ℝ : ℂ) =
        ∑' m, ∑ k, F m * (𝐞 ⟪D m, x j - x k⟫_ℝ : ℂ) := fun j =>
      (Summable.tsum_finsetSum fun k _ => hsumjk j k).symm
    simp_rw [hk]
    rw [← Summable.tsum_finsetSum fun j _ => summable_sum fun k _ => hsumjk j k]
    exact tsum_congr hpair
  -- Upper bound: only the diagonal zero vector contributes positively.
  have hupper : ∀ j k, (∑' n : ι → ℤ, f (x j - x k + A (intPt n))).re ≤
      if j = k then (f 0).re else 0 := by
    intro j k
    have hs := summable_schwartz_add_lattice A f (x j - x k)
    rw [Complex.re_tsum hs]
    set b : (ι → ℤ) → ℝ := fun n => if n = 0 then (if j = k then (f 0).re else 0) else 0
    have hb : Summable b := (hasSum_ite_eq (0 : ι → ℤ) _).summable
    have hpt : ∀ n, (f (x j - x k + A (intPt n))).re ≤ b n := by
      intro n
      by_cases hcase : j = k ∧ n = 0
      · obtain ⟨rfl, rfl⟩ := hcase
        simp [b, intPt_zero]
      · have hz : x j - x k + A (intPt n) ≠ 0 := by
          intro hz
          have hjk := hdist j k n hz
          subst hjk
          have hn : n ≠ 0 := fun hn => hcase ⟨rfl, hn⟩
          apply hn
          rw [sub_self, zero_add, map_eq_zero_iff A A.injective, intPt_eq_zero_iff] at hz
          exact hz
        have hle := hf _ (hsep j k n hz)
        by_cases hn : n = 0
        · have hjk : j ≠ k := fun h => hcase ⟨h, hn⟩
          simpa [b, hn, hjk] using hle
        · simpa [b, hn] using hle
    calc ∑' n, (f (x j - x k + A (intPt n))).re ≤ ∑' n, b n :=
          Summable.tsum_le_tsum hpt (Complex.hasSum_re hs.hasSum).summable hb
      _ = if j = k then (f 0).re else 0 := tsum_ite_eq (0 : ι → ℤ) _
  have hsumUpper : (∑ j, ∑ k, ∑' n : ι → ℤ, f (x j - x k + A (intPt n))).re ≤
      (Fintype.card κ : ℝ) * (f 0).re := by
    rw [Complex.re_sum]
    calc ∑ j, (∑ k, ∑' n : ι → ℤ, f (x j - x k + A (intPt n))).re
        ≤ ∑ j, ∑ k, (if j = k then (f 0).re else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Complex.re_sum]
          exact Finset.sum_le_sum fun k _ => hupper j k
      _ = (Fintype.card κ : ℝ) * (f 0).re := by
          simp [Finset.sum_ite_eq, Finset.card_univ]
  -- Lower bound: keep only the zero frequency.
  have hsumm2 : Summable fun m => F m * ((Complex.normSq (S m) : ℝ) : ℂ) := by
    have := summable_sum (s := (Finset.univ : Finset κ)) fun j _ =>
      summable_sum (s := (Finset.univ : Finset κ)) fun k _ => hsumjk j k
    exact this.congr hpair
  have hre : ∀ m, (F m * ((Complex.normSq (S m) : ℝ) : ℂ)).re = (F m).re * Complex.normSq (S m) :=
    fun m => Complex.re_mul_ofReal _ _
  have hS0 : S 0 = (Fintype.card κ : ℂ) := by
    simp [hS, he_def, hD, intPt_zero, Finset.card_univ]
  have hlower : c * ((F 0).re * (Fintype.card κ : ℝ) ^ 2) ≤
      (∑ j, ∑ k, ∑' n : ι → ℤ, f (x j - x k + A (intPt n))).re := by
    rw [htotal, Complex.re_ofReal_mul, Complex.re_tsum hsumm2]
    refine mul_le_mul_of_nonneg_left ?_ hcpos.le
    simp_rw [hre]
    have hnn : ∀ m, 0 ≤ (F m).re * Complex.normSq (S m) := fun m =>
      mul_nonneg (hFf _) (Complex.normSq_nonneg _)
    have := Summable.le_tsum ((Complex.hasSum_re hsumm2.hasSum).summable.congr hre) 0
      (fun m _ => hnn m)
    rw [hS0, Complex.normSq_natCast] at this
    simpa [sq] using this
  have hF0 : F 0 = 𝓕 (⇑f) 0 := by simp [hF, hD, intPt_zero]
  have hcard : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have key := hlower.trans hsumUpper
  rw [hF0] at key
  -- `c · F₀ · N² ≤ N · f(0)` gives `N · F₀ ≤ |det A| · f(0)`.
  have h2 : c * ((Fintype.card κ : ℝ) * (𝓕 (⇑f) 0).re) ≤ (f 0).re := by
    have : c * ((𝓕 (⇑f) 0).re * (Fintype.card κ : ℝ) ^ 2) =
        (Fintype.card κ : ℝ) * (c * ((Fintype.card κ : ℝ) * (𝓕 (⇑f) 0).re)) := by ring
    rw [this] at key
    exact le_of_mul_le_mul_left key hcard
  have h3 := mul_le_mul_of_nonneg_left h2 hdetpos.le
  rwa [hc, ← mul_assoc, mul_inv_cancel₀ hdetpos.ne', one_mul] at h3

/-- **Cohn–Elkies Theorem 3.1, density form.** Under the hypotheses of
`cohnElkies_periodic_upperBound` and `Re 𝓕 f(0) > 0`, the number of lattice cosets per unit
volume is at most `Re f(0) / Re 𝓕 f(0)`. -/
theorem cohnElkies_periodic_centerCount_le {κ : Type*} [Fintype κ] [Nonempty κ]
    (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) (x : κ → EuclideanSpace ℝ ι) {r : ℝ}
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ))
    (hdist : ∀ j k (n : ι → ℤ), x j - x k + A (intPt n) = 0 → j = k)
    (hsep : ∀ j k (n : ι → ℤ), x j - x k + A (intPt n) ≠ 0 →
      r ≤ ‖x j - x k + A (intPt n)‖)
    (hf : ∀ y, r ≤ ‖y‖ → (f y).re ≤ 0)
    (hFf : ∀ ξ, 0 ≤ (𝓕 (⇑f) ξ).re) (hF0 : 0 < (𝓕 (⇑f) 0).re) :
    (Fintype.card κ : ℝ) / latticeDet A ≤ (f 0).re / (𝓕 (⇑f) 0).re := by
  have h := cohnElkies_periodic_upperBound A x f hdist hsep hf hFf
  rw [div_le_div_iff₀ (latticeDet_pos A) hF0]
  linarith

section Lattice

/-- **Basis lattice map.** The continuous linear equivalence of `EuclideanSpace ℝ ι` sending
the standard basis vector `eᵢ` to `bᵢ`; it maps `ℤ^ι` onto the lattice `span ℤ {bᵢ}`. -/
def basisEquiv (b : Module.Basis ι ℝ (EuclideanSpace ℝ ι)) :
    EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
  ((EuclideanSpace.basisFun ι ℝ).toBasis.equiv b (Equiv.refl ι)).toContinuousLinearEquiv

theorem basisEquiv_intPt (b : Module.Basis ι ℝ (EuclideanSpace ℝ ι)) (n : ι → ℤ) :
    basisEquiv b (intPt n) = ∑ i, (n i : ℝ) • b i := by
  classical
  have hn : intPt n = ∑ i, (n i : ℝ) • (EuclideanSpace.basisFun ι ℝ).toBasis i := by
    ext j
    simp [intPt, EuclideanSpace.basisFun_apply, Pi.single_apply]
  rw [hn, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  congr 1
  exact Module.Basis.equiv_apply _ _ _ _

/-- The lattice `span ℤ {bᵢ}` is exactly the image of the integer points under `basisEquiv b`. -/
theorem mem_span_iff_basisEquiv (b : Module.Basis ι ℝ (EuclideanSpace ℝ ι))
    (v : EuclideanSpace ℝ ι) :
    v ∈ Submodule.span ℤ (Set.range b) ↔ ∃ n : ι → ℤ, basisEquiv b (intPt n) = v := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun n => ?_
  rw [basisEquiv_intPt]
  simp only [Int.cast_smul_eq_zsmul]

end Lattice

section Packing4

open MathlibExt.Geometry.SpherePackingDensityFourWanted

open scoped Classical in
/-- **Cohn–Elkies bound for a periodic packing in `ℝ⁴`, coset-count form.** Let the packing
`P` with ball radius `ρ` have centers `⋃_{c ∈ F} (c + Λ)`, where `Λ = span ℤ {bᵢ}`, and let
`N` be the number of cosets of `Λ` met by the finite offset set `F` (nonempty). If the
Schwartz function `f` has `Re f(y) ≤ 0` for `‖y‖ ≥ 2ρ` and `Re 𝓕 f ≥ 0`, then
`N · Re 𝓕 f(0) ≤ covol(Λ) · Re f(0)`, where `covol(Λ) = |det (eᵢ ↦ bᵢ)|`. -/
theorem cohnElkies_periodicPacking_bound (P : Packing) (b : Module.Basis (Fin 4) ℝ Space)
    (offsets : Finset Space)
    (hP : P.centers = ⋃ c ∈ offsets,
      (fun w : Space => c + w) '' (Submodule.span ℤ (Set.range b) : Set Space))
    (hne : offsets.Nonempty) (f : 𝓢(Space, ℂ))
    (hf : ∀ y, 2 * P.radius ≤ ‖y‖ → (f y).re ≤ 0) (hFf : ∀ ξ, 0 ≤ (𝓕 (⇑f) ξ).re) :
    ((offsets.image
        (QuotientAddGroup.mk (s := (Submodule.span ℤ (Set.range b)).toAddSubgroup))).card : ℝ) *
      (𝓕 (⇑f) 0).re ≤ latticeDet (basisEquiv b) * (f 0).re := by
  classical
  set L := Submodule.span ℤ (Set.range b) with hL
  set Q := offsets.image (QuotientAddGroup.mk (s := L.toAddSubgroup)) with hQ
  set A := basisEquiv b
  have : Nonempty Q := ⟨⟨_, Finset.mem_image_of_mem _ hne.choose_spec⟩⟩
  let x : Q → Space := fun q => Quotient.out (q.1 : Space ⧸ L.toAddSubgroup)
  have hmk : ∀ q : Q, (QuotientAddGroup.mk (x q) : Space ⧸ L.toAddSubgroup) = q.1 :=
    fun q => Quotient.out_eq' _
  have hAL : ∀ n : Fin 4 → ℤ, A (intPt n) ∈ L := fun n =>
    (mem_span_iff_basisEquiv b _).mpr ⟨n, rfl⟩
  have hcenter : ∀ (q : Q) (v : Space), v ∈ L → x q + v ∈ P.centers := by
    intro q v hv
    obtain ⟨c, hc, hcq⟩ := Finset.mem_image.mp q.2
    have h1 : (QuotientAddGroup.mk c : Space ⧸ L.toAddSubgroup) = QuotientAddGroup.mk (x q) := by
      rw [hmk, hcq]
    have hl : -c + x q ∈ L := QuotientAddGroup.eq.mp h1
    rw [hP]
    refine Set.mem_biUnion hc ⟨-c + x q + v, L.add_mem hl hv, ?_⟩
    simp only
    abel
  have hdist : ∀ j k (n : Fin 4 → ℤ), x j - x k + A (intPt n) = 0 → j = k := by
    intro j k n h
    have hk : x k = x j + A (intPt n) :=
      (eq_of_sub_eq_zero (by rw [← h]; abel)).symm
    have : (QuotientAddGroup.mk (x j) : Space ⧸ L.toAddSubgroup) = QuotientAddGroup.mk (x k) := by
      refine QuotientAddGroup.eq.mpr ?_
      rw [hk, neg_add_cancel_left]
      exact hAL n
    rw [hmk, hmk] at this
    exact Subtype.ext this
  have hsep : ∀ j k (n : Fin 4 → ℤ), x j - x k + A (intPt n) ≠ 0 →
      2 * P.radius ≤ ‖x j - x k + A (intPt n)‖ := by
    intro j k n hz
    have h1 := hcenter j (A (intPt n)) (hAL n)
    have h2 : x k ∈ P.centers := by simpa using hcenter k 0 L.zero_mem
    have hne' : x j + A (intPt n) ≠ x k := by
      intro h; apply hz; rw [← h]; abel
    have hdisj := P.interior_disjoint h1 h2 hne'
    have := (disjoint_ball_ball_iff P.radius_pos P.radius_pos).mp hdisj
    rw [dist_eq_norm] at this
    have heq : x j + A (intPt n) - x k = x j - x k + A (intPt n) := by abel
    rw [heq] at this
    linarith
  have := cohnElkies_periodic_upperBound A x f hdist hsep hf hFf
  simpa [Fintype.card_coe] using this

open scoped Classical in
/-- **Cohn–Elkies bound for periodic packings in `ℝ⁴`.** Every nonempty periodic packing has a
lattice description in which the coset count `N` and the covolume obey
`N · Re 𝓕 f(0) ≤ covol · Re f(0)` for every Schwartz `f` that is admissible at radius `2ρ`. -/
theorem cohnElkies_bound_of_isPeriodic {P : Packing} (hP : P.IsPeriodic)
    (hne : P.centers.Nonempty) :
    ∃ (b : Module.Basis (Fin 4) ℝ Space) (offsets : Finset Space),
      P.centers = ⋃ c ∈ offsets,
        (fun w : Space => c + w) '' (Submodule.span ℤ (Set.range b) : Set Space) ∧
      ∀ f : 𝓢(Space, ℂ), (∀ y, 2 * P.radius ≤ ‖y‖ → (f y).re ≤ 0) →
        (∀ ξ, 0 ≤ (𝓕 (⇑f) ξ).re) →
        ((offsets.image
            (QuotientAddGroup.mk (s := (Submodule.span ℤ (Set.range b)).toAddSubgroup))).card
          : ℝ) * (𝓕 (⇑f) 0).re ≤ latticeDet (basisEquiv b) * (f 0).re := by
  obtain ⟨b, offsets, hcent⟩ := hP
  have hoff : offsets.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    rw [hcent] at hp
    obtain ⟨c, hc, -⟩ := Set.mem_iUnion₂.mp hp
    exact ⟨c, hc⟩
  exact ⟨b, offsets, hcent, fun f hf hFf =>
    cohnElkies_periodicPacking_bound P b offsets hcent hoff f hf hFf⟩

open scoped Classical in
/-- **Named open rung: density of a periodic packing.** For a packing with centers
`⋃_{c ∈ F} (c + Λ)`, the upper density is at most `N · vol(B_ρ) / covol(Λ)`, where `N` is the
number of cosets of `Λ` met by `F`. This is the lattice-point counting step of
Cohn–Elkies Appendix A. It is stated here as a hypothesis and not proved. -/
def PeriodicUpperDensityLe : Prop :=
  ∀ (P : Packing) (b : Module.Basis (Fin 4) ℝ Space) (offsets : Finset Space),
    P.centers = ⋃ c ∈ offsets,
      (fun w : Space => c + w) '' (Submodule.span ℤ (Set.range b) : Set Space) →
    upperDensity P ≤ ENNReal.ofReal
      (((offsets.image
          (QuotientAddGroup.mk (s := (Submodule.span ℤ (Set.range b)).toAddSubgroup))).card : ℝ) *
        (volume (Metric.ball (0 : Space) P.radius)).toReal / latticeDet (basisEquiv b))

/-- **Cohn–Elkies density bound for periodic packings, given the counting rung.** Under
`PeriodicUpperDensityLe`, every nonempty periodic packing `P` of radius `ρ` and every Schwartz
`f` with `Re f(y) ≤ 0` for `‖y‖ ≥ 2ρ`, `Re 𝓕 f ≥ 0` and `Re 𝓕 f(0) > 0` satisfy
`upperDensity P ≤ vol(B_ρ) · Re f(0) / Re 𝓕 f(0)`. -/
theorem upperDensity_le_of_cohnElkies (hD : PeriodicUpperDensityLe) {P : Packing}
    (hP : P.IsPeriodic) (hne : P.centers.Nonempty) (f : 𝓢(Space, ℂ))
    (hf : ∀ y, 2 * P.radius ≤ ‖y‖ → (f y).re ≤ 0) (hFf : ∀ ξ, 0 ≤ (𝓕 (⇑f) ξ).re)
    (hF0 : 0 < (𝓕 (⇑f) 0).re) :
    upperDensity P ≤ ENNReal.ofReal
      ((volume (Metric.ball (0 : Space) P.radius)).toReal * (f 0).re / (𝓕 (⇑f) 0).re) := by
  classical
  obtain ⟨b, offsets, hcent, hbound⟩ := cohnElkies_bound_of_isPeriodic hP hne
  refine (hD P b offsets hcent).trans (ENNReal.ofReal_le_ofReal ?_)
  set N : ℝ := ((offsets.image
    (QuotientAddGroup.mk (s := (Submodule.span ℤ (Set.range b)).toAddSubgroup))).card : ℝ)
  set V := (volume (Metric.ball (0 : Space) P.radius)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hdet := latticeDet_pos (basisEquiv b)
  have h := hbound f hf hFf
  rw [div_le_div_iff₀ hdet hF0]
  calc N * V * (𝓕 (⇑f) 0).re = V * (N * (𝓕 (⇑f) 0).re) := by ring
    _ ≤ V * (latticeDet (basisEquiv b) * (f 0).re) := mul_le_mul_of_nonneg_left h hV
    _ = V * (f 0).re * latticeDet (basisEquiv b) := by ring

end Packing4

end MathlibExt.Analysis.Fourier.CohnElkiesLP
