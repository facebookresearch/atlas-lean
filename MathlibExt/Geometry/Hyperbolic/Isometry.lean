/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Hyperbolic.Hyperboloid
public import MathlibExt.Geometry.Hyperbolic.LorentzMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# The isometry group of hyperbolic space

Hyperbolic `n`-space is modelled on the hyperboloid `Hyperboloid n`, the upper sheet
`lorentzForm x x = -1, x.1 > 0` of Lorentzian space `ℝ × ℝⁿ` (time coordinate first, signature
`(−, +, …, +)`), with the distance `arcosh (-lorentzForm x y)`. We prove that its isometries are
exactly the restrictions of positive Lorentz transformations:

* a self-map of the hyperboloid is an isometry iff it preserves Lorentz products;
* every positive Lorentz map preserves the hyperboloid and restricts to an isometry of it;
* every isometry of the hyperboloid (not assumed surjective) is the restriction of exactly one
  positive Lorentz map; in particular it is bijective;
* restriction is a group isomorphism `positiveLorentzGroup n ≃* (Hyperboloid n ≃ᵢ Hyperboloid n)`.

The positive Lorentz group acts transitively on the hyperboloid: for `x ≠ y` the Lorentz
reflection in the space-like vector `x - y` is positive and exchanges `x` and `y`. Consequently
every future-pointing time-like vector `v` is mapped by a positive Lorentz transformation to
`(timeNorm v, 0)`.

## Main declarations

* `MathlibExt.Hyperbolic.Hyperboloid.isometry_iff_lorentzForm`.
* `Hyperboloid.span_range_coe`: the hyperboloid spans `ℝ × ℝⁿ`.
* `Hyperboloid.restrict`, `Hyperboloid.isometry_restrict`: restriction of a positive Lorentz map.
* `Hyperboloid.existsUnique_positiveLorentzMap_extension`, `Hyperboloid.extendIsometry`,
  `Hyperboloid.bijective_of_isometry`; `IsLorentzMap.eq_of_eqOn_hyperboloid`: Lorentz maps agreeing
  on the hyperboloid are equal.
* `Hyperboloid.positiveLorentzGroupEquiv`:
  `positiveLorentzGroup n ≃* (Hyperboloid n ≃ᵢ Hyperboloid n)`.
* `Hyperboloid.exists_mem_positiveLorentzGroup_apply_eq`,
  `Hyperboloid.exists_isometryEquiv_apply_eq`: transitivity;
  `exists_mem_positiveLorentzGroup_apply_eq_timeNorm`.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Sections 3.1 and 3.2.
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public section

noncomputable section

open Module Real

namespace MathlibExt.Hyperbolic

variable {n : ℕ}

namespace Hyperboloid

/-! ### Isometries preserve Lorentz products -/

/-- A self-map of the hyperboloid is an isometry iff it preserves the Lorentz products of points. -/
theorem isometry_iff_lorentzForm (f : Hyperboloid n → Hyperboloid n) :
    Isometry f ↔
      ∀ x y, lorentzForm (f x : Minkowski n) (f y) = lorentzForm (x : Minkowski n) y := by
  constructor
  · intro hf x y
    have hc := congrArg Real.cosh (hf.dist_eq x y)
    rw [cosh_dist, cosh_dist] at hc
    linarith
  · intro hf
    exact Isometry.of_dist_eq fun x y => by rw [dist_eq, dist_eq, hf]

/-! ### The hyperboloid spans Lorentzian space -/

private theorem standardBasis_zero : standardBasis n 0 = ((1, 0) : Minkowski n) := by
  apply (coordEquiv n).injective
  rw [standardBasis, Basis.map_apply, LinearEquiv.apply_symm_apply, Pi.basisFun_apply]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [coordEquiv]

private theorem standardBasis_succ (j : Fin n) :
    standardBasis n j.succ = ((0, EuclideanSpace.single j 1) : Minkowski n) := by
  apply (coordEquiv n).injective
  rw [standardBasis, Basis.map_apply, LinearEquiv.apply_symm_apply, Pi.basisFun_apply]
  funext i
  refine Fin.cases ?_ (fun k => ?_) i <;>
    simp [coordEquiv, Pi.single_apply, PiLp.single_apply, Fin.succ_inj]

/-- The points of the hyperboloid span Lorentzian space `ℝ × ℝⁿ`. -/
theorem span_range_coe :
    Submodule.span ℝ (Set.range ((↑) : Hyperboloid n → Minkowski n)) = ⊤ := by
  set W := Submodule.span ℝ (Set.range ((↑) : Hyperboloid n → Minkowski n))
  have hmem : ∀ x : Hyperboloid n, (x : Minkowski n) ∈ W := fun x =>
    Submodule.subset_span ⟨x, rfl⟩
  apply top_unique
  rw [← (standardBasis n).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [standardBasis_zero, ← coe_origin]
    exact hmem _
  · rw [standardBasis_succ]
    have he : ((0, EuclideanSpace.single j 1) : Minkowski n) =
        (ofSpace (EuclideanSpace.single j (1 : ℝ)) : Minkowski n) -
          √(1 + ‖EuclideanSpace.single j (1 : ℝ)‖ ^ 2) • (origin n : Minkowski n) := by
      rw [coe_ofSpace, coe_origin]
      ext <;> simp
    rw [he]
    exact W.sub_mem (hmem _) (W.smul_mem _ (hmem _))

/-- Two linear maps that agree on the hyperboloid are equal. -/
theorem linearMap_ext {L K : Minkowski n →ₗ[ℝ] Minkowski n}
    (h : ∀ x : Hyperboloid n, L x = K x) : L = K :=
  LinearMap.ext_on_range span_range_coe h

/-- Two Lorentz maps that agree on the hyperboloid are equal. -/
theorem _root_.MathlibExt.Hyperbolic.IsLorentzMap.eq_of_eqOn_hyperboloid
    {f g : Minkowski n → Minkowski n} (hf : IsLorentzMap f)
    (hg : IsLorentzMap g) (h : ∀ x : Hyperboloid n, f x = g x) : f = g := by
  obtain ⟨L, rfl⟩ := hf.exists_linearMap
  obtain ⟨K, rfl⟩ := hg.exists_linearMap
  rw [linearMap_ext h]

/-! ### Restriction of positive Lorentz maps -/

/-- The restriction to the hyperboloid of a positive Lorentz map. -/
def restrict {f : Minkowski n → Minkowski n} (hf : IsPositiveLorentzMap f) (x : Hyperboloid n) :
    Hyperboloid n :=
  ⟨f x, by rw [hf.1]; exact lorentzForm_self_eq_neg_one x, (hf.2 _ (isFutureTimelike x)).2⟩

@[simp]
theorem coe_restrict {f : Minkowski n → Minkowski n} (hf : IsPositiveLorentzMap f)
    (x : Hyperboloid n) : (restrict hf x : Minkowski n) = f x := rfl

/-- The restriction of a positive Lorentz map to the hyperboloid is an isometry. -/
theorem isometry_restrict {f : Minkowski n → Minkowski n} (hf : IsPositiveLorentzMap f) :
    Isometry (restrict hf) :=
  (isometry_iff_lorentzForm _).mpr fun x y => hf.1 x y

/-- A positive Lorentz map sends a vector to a future-pointing time-like vector exactly when the
vector itself is future-pointing time-like. -/
theorem _root_.MathlibExt.Hyperbolic.IsPositiveLorentzMap.isFutureTimelike_iff
    {f : Minkowski n → Minkowski n}
    (hf : IsPositiveLorentzMap f) (v : Minkowski n) :
    IsFutureTimelike (f v) ↔ IsFutureTimelike v := by
  refine ⟨fun hv => ?_, hf.2 v⟩
  have ht : IsTimelike v := by rw [IsTimelike, ← hf.1]; exact hv.1
  refine (isFutureTimelike (origin n)).isFutureTimelike_of_lorentzForm_neg ht ?_
  rw [← hf.1]
  exact (hf.2 _ (isFutureTimelike (origin n))).lorentzForm_neg hv

/-- The restriction of a positive Lorentz map to the hyperboloid is bijective. -/
theorem bijective_restrict {f : Minkowski n → Minkowski n} (hf : IsPositiveLorentzMap f) :
    Function.Bijective (restrict hf) := by
  have hbij := hf.1.bijective
  refine ⟨fun x y hxy => ext (hbij.1 (congrArg Subtype.val hxy)), fun y => ?_⟩
  obtain ⟨v, hv⟩ := hbij.2 y
  have hs : lorentzForm v v = -1 := by rw [← hf.1, hv]; exact lorentzForm_self_eq_neg_one y
  have hfut : IsFutureTimelike v := (hf.isFutureTimelike_iff v).mp (hv ▸ isFutureTimelike y)
  exact ⟨⟨v, hs, hfut.2⟩, ext hv⟩

/-- The restriction of a positive Lorentz map as an isometric bijection of the hyperboloid. -/
def restrictIsometryEquiv {f : Minkowski n → Minkowski n} (hf : IsPositiveLorentzMap f) :
    Hyperboloid n ≃ᵢ Hyperboloid n where
  toEquiv := Equiv.ofBijective (restrict hf) (bijective_restrict hf)
  isometry_toFun := isometry_restrict hf

@[simp]
theorem coe_restrictIsometryEquiv_apply {f : Minkowski n → Minkowski n}
    (hf : IsPositiveLorentzMap f) (x : Hyperboloid n) :
    (restrictIsometryEquiv hf x : Minkowski n) = f x := rfl

/-! ### Extension of isometries -/

/-- The linear automorphism of `ℝ × ℝⁿ` adding `∑ cᵢ xᵢ` to the time coordinate. -/
private def timeShear (c : Fin n → ℝ) : Minkowski n ≃ₗ[ℝ] Minkowski n where
  toFun x := (x.1 + ∑ i, c i * x.2 i, x.2)
  invFun x := (x.1 - ∑ i, c i * x.2 i, x.2)
  left_inv x := Prod.ext (by simp) rfl
  right_inv x := Prod.ext (by simp) rfl
  map_add' x y := Prod.ext (by simp [mul_add, Finset.sum_add_distrib]; ring) rfl
  map_smul' t x := Prod.ext (by simp [mul_add, Finset.mul_sum, mul_left_comm]) rfl

/-- The points `origin, ofSpace e₀, …, ofSpace eₙ₋₁` of the hyperboloid. -/
private def basisPoint (n : ℕ) : Fin (n + 1) → Hyperboloid n :=
  Fin.cons (origin n) (fun j => ofSpace (EuclideanSpace.single j 1))

/-- A basis of `ℝ × ℝⁿ` consisting of points of the hyperboloid. -/
private def hyperboloidBasis (n : ℕ) : Basis (Fin (n + 1)) ℝ (Minkowski n) :=
  (standardBasis n).map
    (timeShear (fun j => (ofSpace (EuclideanSpace.single j (1 : ℝ)) : Minkowski n).1))

private theorem hyperboloidBasis_apply (i : Fin (n + 1)) :
    hyperboloidBasis n i = basisPoint n i := by
  rw [hyperboloidBasis, Basis.map_apply]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [standardBasis_zero]
    change timeShear _ ((1, 0) : Minkowski n) = (origin n : Minkowski n)
    rw [coe_origin]
    exact Prod.ext (by simp [timeShear]) rfl
  · rw [standardBasis_succ]
    change timeShear _ ((0, EuclideanSpace.single j 1) : Minkowski n) =
      (ofSpace (EuclideanSpace.single j (1 : ℝ)) : Minkowski n)
    exact Prod.ext (by simp [timeShear, PiLp.single_apply]) rfl

/-- The linear map of `ℝ × ℝⁿ` interpolating a self-map of the hyperboloid on `basisPoint`. -/
private def extension (f : Hyperboloid n → Hyperboloid n) : Minkowski n →ₗ[ℝ] Minkowski n :=
  (hyperboloidBasis n).constr ℝ (fun i => (f (basisPoint n i) : Minkowski n))

private theorem extension_basis (f : Hyperboloid n → Hyperboloid n) (i : Fin (n + 1)) :
    extension f (hyperboloidBasis n i) = f (basisPoint n i) := by
  simp [extension]

private theorem isLorentzMap_extension {f : Hyperboloid n → Hyperboloid n} (hf : Isometry f) :
    IsLorentzMap (extension f) := by
  refine (isLorentzMap_linearMap_iff (hyperboloidBasis n) _).mpr fun i j => ?_
  rw [extension_basis, extension_basis, hyperboloidBasis_apply, hyperboloidBasis_apply]
  exact (isometry_iff_lorentzForm f).mp hf _ _

private theorem extension_apply {f : Hyperboloid n → Hyperboloid n} (hf : Isometry f)
    (x : Hyperboloid n) : extension f x = f x := by
  have hL := isLorentzMap_extension hf
  have hsurj : Function.Surjective (extension f) :=
    LinearMap.surjective_of_injective hL.injective_of_linearMap
  have hp := (isometry_iff_lorentzForm f).mp hf
  refine eq_of_forall_lorentzForm_eq fun y => ?_
  obtain ⟨z, rfl⟩ := hsurj y
  have he : (lorentzForm (f x : Minkowski n)).comp (extension f) = lorentzForm (x : Minkowski n) :=
    (hyperboloidBasis n).ext fun i => by
      rw [LinearMap.comp_apply, extension_basis, hyperboloidBasis_apply]
      exact hp x _
  exact (hL x z).trans (LinearMap.congr_fun he z).symm

private theorem isPositiveLorentzMap_extension {f : Hyperboloid n → Hyperboloid n}
    (hf : Isometry f) : IsPositiveLorentzMap (extension f) := by
  have hL := isLorentzMap_extension hf
  refine ⟨hL, fun v hv => ?_⟩
  have ht : IsTimelike (extension f v) := by rw [IsTimelike, hL]; exact hv.1
  refine (isFutureTimelike (f (origin n))).isFutureTimelike_of_lorentzForm_neg ht ?_
  rw [← extension_apply hf, hL]
  exact (isFutureTimelike (origin n)).lorentzForm_neg hv

/-- **Isometries of the hyperboloid extend uniquely.** Every isometry `f` of the hyperboloid (not
assumed surjective) is the restriction of exactly one positive Lorentz map of `ℝ × ℝⁿ`. -/
theorem existsUnique_positiveLorentzMap_extension {f : Hyperboloid n → Hyperboloid n}
    (hf : Isometry f) :
    ∃! F : Minkowski n → Minkowski n,
      IsPositiveLorentzMap F ∧ ∀ x : Hyperboloid n, F x = f x := by
  refine ⟨extension f, ⟨isPositiveLorentzMap_extension hf, extension_apply hf⟩, ?_⟩
  rintro F ⟨hF, hFf⟩
  exact IsLorentzMap.eq_of_eqOn_hyperboloid hF.1 (isLorentzMap_extension hf)
    fun x => by rw [hFf, extension_apply hf]

/-- The positive Lorentz transformation extending an isometry of the hyperboloid. -/
def extendIsometry {f : Hyperboloid n → Hyperboloid n} (hf : Isometry f) :
    Minkowski n ≃ₗ[ℝ] Minkowski n :=
  (existsUnique_positiveLorentzMap_extension hf).exists.choose_spec.1.1.toLinearEquiv

theorem isPositiveLorentzMap_extendIsometry {f : Hyperboloid n → Hyperboloid n}
    (hf : Isometry f) : IsPositiveLorentzMap (extendIsometry hf) := by
  rw [extendIsometry, IsLorentzMap.coe_toLinearEquiv]
  exact (existsUnique_positiveLorentzMap_extension hf).exists.choose_spec.1

@[simp]
theorem extendIsometry_apply {f : Hyperboloid n → Hyperboloid n} (hf : Isometry f)
    (x : Hyperboloid n) : extendIsometry hf x = f x := by
  rw [extendIsometry, IsLorentzMap.coe_toLinearEquiv]
  exact (existsUnique_positiveLorentzMap_extension hf).exists.choose_spec.2 x

/-- Every isometry of the hyperboloid into itself is bijective. -/
theorem bijective_of_isometry {f : Hyperboloid n → Hyperboloid n}
    (hf : Isometry f) : Function.Bijective f := by
  have he : restrict (isPositiveLorentzMap_extendIsometry hf) = f :=
    funext fun x => ext (extendIsometry_apply hf x)
  rw [← he]
  exact bijective_restrict _

/-! ### The isometry group -/

/-- **The isometry group of hyperbolic space is the positive Lorentz group.** Restriction to the
hyperboloid is a group isomorphism from the positive Lorentz group `PO(1, n)` onto the group of
isometric bijections of the hyperboloid model of hyperbolic `n`-space. -/
def positiveLorentzGroupEquiv (n : ℕ) :
    positiveLorentzGroup n ≃* (Hyperboloid n ≃ᵢ Hyperboloid n) where
  toFun g := restrictIsometryEquiv g.2
  invFun f := ⟨extendIsometry f.isometry, isPositiveLorentzMap_extendIsometry f.isometry⟩
  left_inv g := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    have he := IsLorentzMap.eq_of_eqOn_hyperboloid
      (isPositiveLorentzMap_extendIsometry (restrictIsometryEquiv g.2).isometry).1 g.2.1
      fun x => extendIsometry_apply (restrictIsometryEquiv g.2).isometry x
    exact congrFun he v
  right_inv f := IsometryEquiv.ext fun x => ext (extendIsometry_apply f.isometry x)
  map_mul' f g := IsometryEquiv.ext fun x => ext rfl

/-- The isometry of the hyperboloid corresponding to `g` acts as `g` on points. -/
@[simp]
theorem coe_positiveLorentzGroupEquiv_apply (g : positiveLorentzGroup n) (x : Hyperboloid n) :
    (positiveLorentzGroupEquiv n g x : Minkowski n) = (g : Minkowski n ≃ₗ[ℝ] Minkowski n) x :=
  rfl

/-- The positive Lorentz transformation corresponding to an isometry `f` agrees with `f` on the
hyperboloid. -/
@[simp]
theorem positiveLorentzGroupEquiv_symm_apply_coe (f : Hyperboloid n ≃ᵢ Hyperboloid n)
    (x : Hyperboloid n) :
    ((positiveLorentzGroupEquiv n).symm f : Minkowski n ≃ₗ[ℝ] Minkowski n) x = f x :=
  extendIsometry_apply f.isometry x

/-! ### Transitivity -/

private theorem isSpacelike_sub {x y : Hyperboloid n} (hxy : x ≠ y) :
    IsSpacelike ((x : Minkowski n) - (y : Minkowski n)) := by
  have hlt := lt_of_le_of_ne (lorentzForm_le_neg_one x y)
    fun h => hxy ((lorentzForm_eq_neg_one_iff x y).mp h)
  rw [IsSpacelike]
  simp only [map_sub, LinearMap.sub_apply, lorentzForm_self_eq_neg_one,
    lorentzForm_comm (y : Minkowski n) x]
  linarith

private theorem lorentzReflection_sub_apply_aux {X Y : Minkowski n} (hX : lorentzForm X X = -1)
    (hY : lorentzForm Y Y = -1) (hq : lorentzForm (X - Y) (X - Y) ≠ 0) :
    lorentzReflection hq X = Y := by
  have h2 : 2 * lorentzForm X (X - Y) = lorentzForm (X - Y) (X - Y) := by
    simp only [map_sub, LinearMap.sub_apply, hX, hY, lorentzForm_comm Y X]
    ring
  rw [lorentzReflection_apply, h2, div_self hq, one_smul]
  abel

private theorem lorentzReflection_sub_apply {x y : Hyperboloid n} (hxy : x ≠ y) :
    lorentzReflection (isSpacelike_sub hxy).ne' x = y :=
  lorentzReflection_sub_apply_aux (lorentzForm_self_eq_neg_one x) (lorentzForm_self_eq_neg_one y)
    (isSpacelike_sub hxy).ne'

private theorem isPositiveLorentzMap_lorentzReflection_sub {x y : Hyperboloid n} (hxy : x ≠ y) :
    IsPositiveLorentzMap (lorentzReflection (isSpacelike_sub hxy).ne') := by
  have hR := isLorentzMap_lorentzReflection (isSpacelike_sub hxy).ne'
  refine (isPositiveLorentzMap_iff hR).mpr ?_
  have hO : IsTimelike (lorentzReflection (isSpacelike_sub hxy).ne' (1, 0)) := by
    rw [IsTimelike, hR]
    simp [lorentzForm_apply]
  have hf : IsFutureTimelike (lorentzReflection (isSpacelike_sub hxy).ne' (1, 0)) := by
    refine (isFutureTimelike y).isFutureTimelike_of_lorentzForm_neg hO ?_
    have he := (congrArg (fun t => lorentzForm t
      (lorentzReflection (isSpacelike_sub hxy).ne' (1, 0)))
        (lorentzReflection_sub_apply hxy)).symm.trans (hR (x : Minkowski n) (1, 0))
    rw [he]
    exact (isFutureTimelike x).lorentzForm_neg (by rw [isFutureTimelike_iff]; simp)
  exact hf.2

/-- **Transitivity.** For any two points `x, y` of the hyperboloid there is an element of the
positive Lorentz group mapping `x` to `y`; for `x ≠ y`, the Lorentz reflection in the space-like
vector `x - y` does. -/
theorem exists_mem_positiveLorentzGroup_apply_eq (x y : Hyperboloid n) :
    ∃ g ∈ positiveLorentzGroup n, g (x : Minkowski n) = y := by
  by_cases hxy : x = y
  · exact ⟨1, (positiveLorentzGroup n).one_mem, by rw [hxy]; rfl⟩
  · exact ⟨_, isPositiveLorentzMap_lorentzReflection_sub hxy, lorentzReflection_sub_apply hxy⟩

/-- **Hyperbolic space is homogeneous**: its isometry group acts transitively. -/
theorem exists_isometryEquiv_apply_eq (x y : Hyperboloid n) :
    ∃ f : Hyperboloid n ≃ᵢ Hyperboloid n, f x = y := by
  obtain ⟨g, hg, hgx⟩ := exists_mem_positiveLorentzGroup_apply_eq x y
  exact ⟨positiveLorentzGroupEquiv n ⟨g, hg⟩, ext hgx⟩

end Hyperboloid

/-- Every future-pointing time-like vector `v` is mapped by an element of the positive Lorentz group
to the vector `(timeNorm v, 0)` of the time axis. -/
theorem exists_mem_positiveLorentzGroup_apply_eq_timeNorm {v : Minkowski n}
    (hv : IsFutureTimelike v) :
    ∃ g ∈ positiveLorentzGroup n, g v = (timeNorm v, 0) := by
  have hpos := hv.1.timeNorm_pos
  have hsq := hv.1.timeNorm_sq
  let p : Hyperboloid n := ⟨(timeNorm v)⁻¹ • v, by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp
    linarith, (hv.smul (inv_pos.mpr hpos)).2⟩
  obtain ⟨g, hg, hgp⟩ :=
    Hyperboloid.exists_mem_positiveLorentzGroup_apply_eq p (Hyperboloid.origin n)
  refine ⟨g, hg, ?_⟩
  have hv' : v = timeNorm v • (p : Minkowski n) := by
    change v = timeNorm v • ((timeNorm v)⁻¹ • v)
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  calc g v = g (timeNorm v • (p : Minkowski n)) := congrArg g hv'
    _ = timeNorm v • g p := map_smul _ _ _
    _ = (timeNorm v, 0) := by
        rw [hgp, Hyperboloid.coe_origin]
        ext <;> simp

end MathlibExt.Hyperbolic
