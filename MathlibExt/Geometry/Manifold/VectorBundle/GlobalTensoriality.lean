/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Topology.Algebra.Module.TransferInstance
import Mathlib.Topology.VectorBundle.FiniteDimensional

/-!
# Operators on global sections that are linear over functions act fiberwise

Let `V` and `W` be real vector bundles over a Hausdorff `C^∞` manifold `M` with a
finite-dimensional model, and let `n ≤ ∞`. Global `C^n` sections of `V` form a module over the
ring of `C^n` functions on `M`, under pointwise multiplication
(`ContMDiffSection.instModuleContMDiffMap`). This file considers a map
`Φ : Cₛ^n⟮I; F, V⟯ →ₗ[C^n⟮I, M; 𝓘(ℝ), ℝ⟯] Cₛ^n⟮I; F', W⟯` that is linear over that ring, and
shows:

* `Φ s x` only depends on the germ of `s` at `x` (`ContMDiffSection.map_apply_eq_of_eventuallyEq`);
* when `V` is moreover a `C^n` vector bundle with finite-dimensional model fiber, `Φ s x` only
  depends on the value `s x`
  (`ContMDiffSection.map_apply_eq_zero_of_apply_eq_zero`,
  `ContMDiffSection.map_apply_eq_of_apply_eq`);
* in that case `Φ` is given by a family of continuous linear maps `V x →L[ℝ] W x`, uniquely
  determined by `Φ` (`ContMDiffSection.exists_unique_continuousLinearMap_map_apply`).

Conversely, a family of linear maps `L x : V x →ₗ[ℝ] W x` that sends `C^n` sections to `C^n`
sections defines such an operator (`ContMDiffSection.fiberwiseLinearMap`).

The instances, `fiberwiseLinearMap` and the locality statement need no smoothness of `V` or `W`;
the pointwise statements need `V` to be a `C^n` vector bundle. The smoothness of the resulting
family of fiberwise maps, as a bundle map, is not proved here. Mathlib's `TensorialAt` treats
operators on all sections that are tensorial at one point; the operators here are only defined on
global `C^n` sections, so the locality and pointwise arguments are redone with bump functions.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Lemma 10.29 (the construction of the fiberwise maps, not their smoothness).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Bundle Filter Module Set

open scoped Topology Bundle Manifold ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W]
  {n : ℕ∞}

namespace ContMDiffSection

/-! ### Sections as a module over functions -/

/-- The product of a `C^n` function `f` on `M` and a global `C^n` section `s`: the global `C^n`
section `x ↦ f x • s x`. -/
instance instSMulContMDiffMap : SMul C^n⟮I, M; 𝓘(ℝ), ℝ⟯ Cₛ^n⟮I; F, V⟯ where
  smul f s := ⟨fun x ↦ f x • s x, f.contMDiff.smul_section s.contMDiff⟩

@[simp]
theorem coe_smul_contMDiffMap (f : C^n⟮I, M; 𝓘(ℝ), ℝ⟯) (s : Cₛ^n⟮I; F, V⟯) :
    ⇑(f • s) = fun x ↦ f x • s x :=
  rfl

/-- The global `C^n` sections of a real vector bundle form a module over the ring of `C^n`
functions on the base, under pointwise multiplication. -/
instance instModuleContMDiffMap : Module C^n⟮I, M; 𝓘(ℝ), ℝ⟯ Cₛ^n⟮I; F, V⟯ where
  one_smul s := ext fun x ↦ by simp
  mul_smul f g s := ext fun x ↦ by simp [mul_smul]
  smul_zero f := ext fun x ↦ by simp
  smul_add f s t := ext fun x ↦ by simp
  add_smul f g s := ext fun x ↦ by simp [add_smul]
  zero_smul s := ext fun x ↦ by simp

/-- Multiplying sections by real numbers is compatible with multiplying them by functions. -/
instance instIsScalarTowerContMDiffMap : IsScalarTower ℝ C^n⟮I, M; 𝓘(ℝ), ℝ⟯ Cₛ^n⟮I; F, V⟯ where
  smul_assoc r f s := ext fun x ↦ by simp [mul_smul]

/-- Let `L x` be a linear map from `V x` to `W x` for every `x`, such that `x ↦ L x (s x)` is a
global `C^n` section of `W` whenever `s` is a global `C^n` section of `V`. The resulting map from
global `C^n` sections of `V` to global `C^n` sections of `W` is linear over the ring of `C^n`
functions on `M`. -/
def fiberwiseLinearMap (L : ∀ x, V x →ₗ[ℝ] W x)
    (hL : ∀ s : Cₛ^n⟮I; F, V⟯, CMDiff n (T% (fun x ↦ L x (s x)))) :
    Cₛ^n⟮I; F, V⟯ →ₗ[C^n⟮I, M; 𝓘(ℝ), ℝ⟯] Cₛ^n⟮I; F', W⟯ where
  toFun s := ⟨fun x ↦ L x (s x), hL s⟩
  map_add' s t := ext fun x ↦ by simp
  map_smul' f s := ext fun x ↦ by simp

@[simp]
theorem fiberwiseLinearMap_apply (L : ∀ x, V x →ₗ[ℝ] W x)
    (hL : ∀ s : Cₛ^n⟮I; F, V⟯, CMDiff n (T% (fun x ↦ L x (s x)))) (s : Cₛ^n⟮I; F, V⟯) (x : M) :
    fiberwiseLinearMap (F' := F') L hL s x = L x (s x) :=
  rfl

/-! ### Bump functions and sections through a vector -/

variable [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ M]

omit [FiberBundle F V] [VectorBundle ℝ F V] [FiberBundle F' W] [VectorBundle ℝ F' W] in
/-- Every neighborhood of a point contains the support of a smooth function equal to `1` near
that point. -/
private theorem exists_bump {x : M} {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ ψ : M → ℝ, CMDiff ∞ ψ ∧ tsupport ψ ⊆ U ∧ ψ =ᶠ[𝓝 x] 1 := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 hU
  exact ⟨f, f.contMDiff, hf, f.eventuallyEq_one⟩

omit [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiberBundle F' W]
  [VectorBundle ℝ F' W] in
/-- A `C^∞` function times a section that is `C^n` on an open set containing the support of the
function is a global `C^n` section. -/
private def cutOff {U : Set M} (hU : IsOpen U) {ψ : M → ℝ} (hψ : CMDiff ∞ ψ)
    (hψU : tsupport ψ ⊆ U) (σ : (x : M) → V x) (hσ : CMDiff[U] n (T% σ)) : Cₛ^n⟮I; F, V⟯ :=
  ⟨ψ • σ, (hψ.of_le (by exact_mod_cast le_top)).contMDiffOn.smul_section_of_tsupport hU hψU hσ⟩

variable [ContMDiffVectorBundle n F V I]

omit [FiberBundle F' W] [VectorBundle ℝ F' W] in
/-- Every vector `v` of the fiber over `x` is the value at `x` of a global `C^n` section. -/
private theorem exists_section_apply_eq {x : M} (v : V x) : ∃ s : Cₛ^n⟮I; F, V⟯, s x = v := by
  obtain ⟨U, hU, hext⟩ := FiberBundle.exists_contMDiffOn_extend I F (k := n) v
  obtain ⟨U', hU'U, hU', hxU'⟩ := mem_nhds_iff.1 hU
  obtain ⟨ψ, hψ, hψU, hψ1⟩ := exists_bump (I := I) (hU'.mem_nhds hxU')
  refine ⟨cutOff hU' hψ hψU _ (hext.mono hU'U), ?_⟩
  change ψ x • FiberBundle.extend F v x = v
  rw [hψ1.self_of_nhds, Pi.one_apply, one_smul]
  simp

/-! ### Locality and pointwise dependence -/

variable (Φ : Cₛ^n⟮I; F, V⟯ →ₗ[C^n⟮I, M; 𝓘(ℝ), ℝ⟯] Cₛ^n⟮I; F', W⟯)

omit [ContMDiffVectorBundle n F V I] in
/-- Let `V` and `W` be real vector bundles over a Hausdorff `C^∞` manifold `M` with a
finite-dimensional model, and `n ≤ ∞`. Let `Φ` be a map from global `C^n` sections of `V` to
global `C^n` sections of `W` that is linear over the ring of `C^n` functions on `M`. If two
sections `s` and `s'` agree on a neighborhood of `x`, then `Φ s x = Φ s' x`. -/
theorem map_apply_eq_of_eventuallyEq {s s' : Cₛ^n⟮I; F, V⟯} {x : M}
    (h : ∀ᶠ y in 𝓝 x, s y = s' y) : Φ s x = Φ s' x := by
  obtain ⟨ψ, hψ, hψU, hψ1⟩ := exists_bump (I := I) h
  let ψ' : C^n⟮I, M; 𝓘(ℝ), ℝ⟯ := ⟨ψ, hψ.of_le (by exact_mod_cast le_top)⟩
  -- `ψ • (s - s')` vanishes identically.
  have h0 : ψ' • (s - s') = 0 := ext fun y ↦ by
    change ψ y • (s y - s' y) = 0
    by_cases hy : y ∈ tsupport ψ
    · rw [sub_eq_zero.2 (hψU hy), smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  have hx : Φ (s - s') x = 0 := by
    have h1 := congrArg (fun t : Cₛ^n⟮I; F', W⟯ ↦ t x) (Φ.map_smul ψ' (s - s'))
    simp only [h0, map_zero, coe_smul_contMDiffMap] at h1
    simpa [ψ', hψ1.self_of_nhds] using h1.symm
  have h2 := congrArg (fun t : Cₛ^n⟮I; F', W⟯ ↦ t x) (Φ.map_sub s s')
  simp only [coe_sub, Pi.sub_apply, hx] at h2
  exact (sub_eq_zero.1 h2.symm)

variable [FiniteDimensional ℝ F]

/-- Let `V` and `W` be real vector bundles over a Hausdorff `C^∞` manifold `M` with a
finite-dimensional model, where `V` is `C^n` with `n ≤ ∞` and has a finite-dimensional model
fiber. Let `Φ` be a map from global `C^n` sections of `V` to global `C^n` sections of `W` that is
linear over the ring of `C^n` functions on `M`. If a section `s` vanishes at `x`, then so does
`Φ s`. -/
theorem map_apply_eq_zero_of_apply_eq_zero {s : Cₛ^n⟮I; F, V⟯} {x : M} (hs : s x = 0) :
    Φ s x = 0 := by
  classical
  let e := trivializationAt F V x
  have hxe : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let b := Module.finBasis ℝ F
  -- Coefficients of `s` in the frame given by `e` and `b`, and a bump function near `x`.
  let c : Fin (finrank ℝ F) → M → ℝ := fun i y ↦ b.repr (e ⟨y, s y⟩).2 i
  have hc (i : Fin (finrank ℝ F)) : CMDiff[e.baseSet] n (c i) := by
    intro y hy
    have hrepr : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) n (fun w : F ↦ b.repr w i) :=
      (LinearMap.toContinuousLinearMap (b.coord i)).contMDiff
    exact hrepr.contMDiffAt.comp_contMDiffWithinAt y
      ((e.contMDiffWithinAt_section_iff _ hy).1 (s.contMDiff y).contMDiffWithinAt)
  obtain ⟨ψ, hψ, hψU, hψ1⟩ := exists_bump (I := I) (e.open_baseSet.mem_nhds hxe)
  have hψn : CMDiff n ψ := hψ.of_le (by exact_mod_cast le_top)
  -- Global frame sections and global coefficient functions, cut off by `ψ`.
  let σ : Fin (finrank ℝ F) → Cₛ^n⟮I; F, V⟯ := fun i ↦
    cutOff e.open_baseSet hψ hψU _ (e.contMDiffOn_localFrame_baseSet (n := n) b i)
  let g : Fin (finrank ℝ F) → C^n⟮I, M; 𝓘(ℝ), ℝ⟯ := fun i ↦ ⟨ψ * c i, fun y ↦ by
    by_cases hy : y ∈ e.baseSet
    · exact hψn.contMDiffAt.mul ((hc i).contMDiffAt (e.open_baseSet.mem_nhds hy))
    · have hy' : y ∉ tsupport ψ := fun h ↦ hy (hψU h)
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy'] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]⟩
  -- Near `x`, `s` is the combination of the `σ i` with coefficients `g i`.
  have hloc : ∀ᶠ y in 𝓝 x, s y = (∑ i, g i • σ i) y := by
    filter_upwards [hψ1, e.open_baseSet.mem_nhds hxe] with y hy1 hy
    have hsum := congrFun (map_sum (coeAddHom I F n V) (fun i ↦ g i • σ i) Finset.univ) y
    simp only [coeAddHom_apply] at hsum
    rw [hsum, Finset.sum_apply]
    simp only [coe_smul_contMDiffMap]
    change s y = ∑ i, (ψ y * c i y) • (ψ y • e.localFrame b i y)
    simp only [hy1, Pi.one_apply, one_mul, one_smul, e.localFrame_apply_of_mem_baseSet b hy]
    have hrepr : ∀ i, c i y = (e.basisAt b hy).repr (s y) i := fun i ↦ by
      simp [c, Trivialization.basisAt, Basis.map_repr, Trivialization.linearEquivAt_apply]
    simp only [hrepr]
    exact ((e.basisAt b hy).sum_repr (s y)).symm
  rw [map_apply_eq_of_eventuallyEq Φ hloc, map_sum]
  have hev := congrFun (map_sum (coeAddHom I F' n W) (fun i ↦ Φ (g i • σ i)) Finset.univ) x
  simp only [coeAddHom_apply, Finset.sum_apply] at hev
  rw [hev]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Φ.map_smul, coe_smul_contMDiffMap]
  change (ψ x * b.repr (e ⟨x, s x⟩).2 i) • _ = 0
  have he0 : (e ⟨x, s x⟩).2 = 0 := by
    rw [hs, ← e.linearEquivAt_apply (R := ℝ) x hxe, map_zero]
  simp [he0]

/-- Let `V` and `W` be real vector bundles over a Hausdorff `C^∞` manifold `M` with a
finite-dimensional model, where `V` is `C^n` with `n ≤ ∞` and has a finite-dimensional model
fiber. Let `Φ` be a map from global `C^n` sections of `V` to global `C^n` sections of `W` that is
linear over the ring of `C^n` functions on `M`. If two sections `s` and `s'` take the same value
at `x`, then `Φ s x = Φ s' x`. -/
theorem map_apply_eq_of_apply_eq {s s' : Cₛ^n⟮I; F, V⟯} {x : M} (h : s x = s' x) :
    Φ s x = Φ s' x := by
  have hx := map_apply_eq_zero_of_apply_eq_zero Φ (s := s - s') (x := x) (by simp [h])
  have h2 := congrArg (fun t : Cₛ^n⟮I; F', W⟯ ↦ t x) (Φ.map_sub s s')
  simp only [coe_sub, Pi.sub_apply, hx] at h2
  exact (sub_eq_zero.1 h2.symm)

/-! ### The fiberwise maps -/

/-- Let `V` and `W` be real vector bundles over a Hausdorff `C^∞` manifold `M` with a
finite-dimensional model, where `V` is `C^n` with `n ≤ ∞` and has a finite-dimensional model
fiber. Let `Φ` be a map from global `C^n` sections of `V` to global `C^n` sections of `W` that is
linear over the ring of `C^n` functions on `M`. Then there is a unique family of continuous linear
maps `L x : V x →L[ℝ] W x` such that `Φ s x = L x (s x)` for every section `s` and every
point `x`. -/
theorem exists_unique_continuousLinearMap_map_apply :
    ∃! L : ∀ x, V x →L[ℝ] W x, ∀ s x, Φ s x = L x (s x) := by
  classical
  choose sec hsec using fun (x : M) (v : V x) ↦ exists_section_apply_eq (I := I) (F := F) (n := n) v
  have hpt (x : M) (s : Cₛ^n⟮I; F, V⟯) : Φ (sec x (s x)) x = Φ s x :=
    map_apply_eq_of_apply_eq Φ (hsec x (s x))
  let Lₗ : ∀ x, V x →ₗ[ℝ] W x := fun x ↦
    { toFun := fun v ↦ Φ (sec x v) x
      map_add' := fun v w ↦ by
        have h1 : Φ (sec x (v + w)) x = Φ (sec x v + sec x w) x :=
          map_apply_eq_of_apply_eq Φ (by simp [hsec])
        rw [h1, Φ.map_add]
        rfl
      map_smul' := fun r v ↦ by
        let f : C^n⟮I, M; 𝓘(ℝ), ℝ⟯ := ⟨fun _ ↦ r, contMDiff_const⟩
        have h1 : Φ (sec x (r • v)) x = Φ (f • sec x v) x :=
          map_apply_eq_of_apply_eq Φ (by
            rw [hsec]
            change r • v = r • sec x v x
            rw [hsec])
        rw [h1, Φ.map_smul]
        rfl }
  have (x : M) : T2Space (V x) := FiberBundle.t2Space F V x
  have (x : M) : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  have (x : M) : IsTopologicalAddGroup (V x) :=
    (VectorBundle.continuousLinearEquivAt ℝ F V x).toContinuousAddEquiv.isTopologicalAddGroup
  have (x : M) : ContinuousSMul ℝ (V x) :=
    (VectorBundle.continuousLinearEquivAt ℝ F V x).continuousSMul
  have (x : M) : IsTopologicalAddGroup (W x) :=
    (VectorBundle.continuousLinearEquivAt ℝ F' W x).toContinuousAddEquiv.isTopologicalAddGroup
  have (x : M) : ContinuousSMul ℝ (W x) :=
    (VectorBundle.continuousLinearEquivAt ℝ F' W x).continuousSMul
  refine ⟨fun x ↦ LinearMap.toContinuousLinearMap (Lₗ x), fun s x ↦ (hpt x s).symm, ?_⟩
  intro L' hL'
  ext x v
  change L' x v = Φ (sec x v) x
  rw [hL' (sec x v) x, hsec]

end ContMDiffSection
