/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The isodiametric inequality in Euclidean space

No subset of `ℝⁿ` has larger volume than a ball of the same diameter: for every set
`s ⊆ EuclideanSpace ℝ (Fin n)`,
```
volume s ≤ (ω_n / 2 ^ n) * ediam s ^ n,
```
where `ω_n = volume (ball 0 1)` is the volume of the unit ball. No measurability, compactness or
convexity of `s` is assumed (the left-hand side is the outer Lebesgue measure).

The proof follows the classical argument by Steiner symmetrisation in the coordinate
directions. As a proof device we use, for a coordinate `i`, the set obtained from `K` by
replacing its intersection with each line parallel to the `i`-th axis, read as a subset `F` of
`ℝ`, by the half-difference set `(F - F) / 2`. When these fibres are closed intervals, as for a
compact convex `K`, this is Steiner symmetrisation: `[a, b]` becomes the centred interval of the
same length, so by Fubini the volume is unchanged (for other sets it may differ, e.g.
`[0, 1] ∪ [2, 3]` becomes `[-3/2, 3/2]`). The construction never increases distances and keeps
compact convex sets compact and convex. After it has been applied along all `n` axes the set is
symmetric under `x ↦ -x`, so if its points are pairwise at distance at most `D` it lies in the
closed ball of radius `D / 2` about the origin. A set whose points are pairwise at distance at
most a finite `D` is first replaced by its closed convex hull, which is then bounded, hence
compact, convex and satisfies the same distance bound. In `isodiametric_inequality` a set of
infinite diameter is handled separately: in positive dimension the right-hand side is `⊤`, and in
dimension `0` the unit ball is the whole space.

## Main declarations

* `MathlibExt.EuclideanSpace.volume_le_of_dist_le`: a set whose points are pairwise at distance at
  most `D` has volume at most `ENNReal.ofReal ((D / 2) ^ n) * ω_n`; for `D ≥ 0` this is the volume
  of a closed ball of radius `D / 2`, and for `D < 0` the set is empty.
* `MathlibExt.EuclideanSpace.isodiametric_inequality`: the same bound in terms of the extended
  diameter, `volume s ≤ ω_n / 2 ^ n * ediam s ^ n`, valid in every dimension including `0`.
* `MathlibExt.InnerProductSpace.isodiametric_inequality`: the same inequality in any
  finite-dimensional real inner product space, with the volume of its own unit ball.

## References

* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised
  edition, Section 2.2 (isodiametric inequality, proved by Steiner symmetrisation).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric
open scoped ENNReal Pointwise

namespace MathlibExt.EuclideanSpace

variable {d : ℕ}

/-! ### Coordinate reflections -/

/-- Change the sign of the `i`-th coordinate. -/
private def axisReflect (i : Fin d) (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => if j = i then -v j else v j)

/-- Change the sign of all coordinates but the `i`-th. -/
private def complementReflect (i : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => if j = i then v j else -v j)

private theorem norm_signFlip (v : EuclideanSpace ℝ (Fin d)) (s : Fin d → Prop)
    [DecidablePred s] :
    ‖(WithLp.toLp 2 (fun j => if s j then -v j else v j) : EuclideanSpace ℝ (Fin d))‖ = ‖v‖ := by
  have h : ‖(WithLp.toLp 2 (fun j => if s j then -v j else v j) : EuclideanSpace ℝ (Fin d))‖ ^ 2
      = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : s j <;> simp [hj]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private theorem norm_complementReflect (i : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    ‖complementReflect i v‖ = ‖v‖ := by
  have heq : complementReflect i v =
      (WithLp.toLp 2 (fun j => if j ≠ i then -v j else v j) : EuclideanSpace ℝ (Fin d)) := by
    ext j
    by_cases hj : j = i <;> simp [complementReflect, hj]
  rw [heq, norm_signFlip v (fun j => j ≠ i)]

/-! ### Symmetrisation along one axis -/

/-- Half-difference symmetrisation along the `i`-th coordinate axis: the points `p` such that, for
some `a, b ∈ K` with equal coordinates off the `i`-th one, `pᵢ = (aᵢ - bᵢ) / 2` and `pⱼ = aⱼ` for
`j ≠ i`. Each line parallel to the axis meets it in `(F - F) / 2`, where `F` is the fibre of `K`
on that line; this is Steiner symmetrisation when the fibres are closed intervals. -/
private def halfDiffSymm (i : Fin d) (K : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {p | ∃ a ∈ K, ∃ b ∈ K, (∀ j, j ≠ i → a j = b j) ∧
    p = WithLp.toLp 2 (fun j => if j = i then (a j - b j) / 2 else a j)}

/-- Half-difference symmetrisation along an axis does not increase distances: if all points of
`K` are pairwise at distance at most `D`, so are all points of `halfDiffSymm i K`. -/
private theorem dist_le_of_mem_halfDiffSymm (i : Fin d) {K : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hK : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) {p q : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ halfDiffSymm i K) (hq : q ∈ halfDiffSymm i K) : dist p q ≤ D := by
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := hp
  obtain ⟨c, hc, e, he, hce, rfl⟩ := hq
  have heq : (WithLp.toLp 2 (fun j => if j = i then (a j - b j) / 2 else a j) :
        EuclideanSpace ℝ (Fin d)) -
      WithLp.toLp 2 (fun j => if j = i then (c j - e j) / 2 else c j) =
        (1 / 2 : ℝ) • ((a - c) + complementReflect i (e - b)) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [complementReflect]; ring
    · simp [complementReflect, hj, hab j hj, hce j hj]; ring
  rw [dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h1 := norm_add_le (a - c) (complementReflect i (e - b))
  rw [norm_complementReflect] at h1
  have h2 := hK a ha c hc
  have h3 := hK e he b hb
  rw [dist_eq_norm] at h2 h3
  linarith

private theorem axisReflect_mem_halfDiffSymm (i : Fin d) (K : Set (EuclideanSpace ℝ (Fin d)))
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ halfDiffSymm i K) :
    axisReflect i p ∈ halfDiffSymm i K := by
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := hp
  refine ⟨b, hb, a, ha, fun j hj => (hab j hj).symm, ?_⟩
  ext j
  by_cases hj : j = i
  · subst hj; simp [axisReflect]; ring
  · simp [axisReflect, hj, hab j hj]

private theorem axisReflect_mem_halfDiffSymm_of_forall (i j : Fin d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : ∀ q ∈ K, axisReflect j q ∈ K)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ halfDiffSymm i K) :
    axisReflect j p ∈ halfDiffSymm i K := by
  by_cases hji : j = i
  · subst hji; exact axisReflect_mem_halfDiffSymm j K hp
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := hp
  refine ⟨axisReflect j a, hK a ha, axisReflect j b, hK b hb, fun k hk => ?_, ?_⟩
  · by_cases hkj : k = j
    · subst hkj; simp [axisReflect, hab k hk]
    · simp [axisReflect, hkj, hab k hk]
  · ext k
    by_cases hki : k = i
    · subst hki
      have : k ≠ j := fun h => hji h.symm
      simp [axisReflect, this]
    · by_cases hkj : k = j
      · subst hkj; simp [axisReflect, hki]
      · simp [axisReflect, hki, hkj]

/-- The linear map `(a, b) ↦ p` parametrising `halfDiffSymm i K`. -/
private def halfDiffSymmMap (i : Fin d)
    (ab : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => if j = i then (ab.1 j - ab.2 j) / 2 else ab.1 j)

private theorem halfDiffSymm_eq_image (i : Fin d) (K : Set (EuclideanSpace ℝ (Fin d))) :
    halfDiffSymm i K = halfDiffSymmMap i ''
      {ab : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        ab.1 ∈ K ∧ ab.2 ∈ K ∧ ∀ j, j ≠ i → ab.1 j = ab.2 j} := by
  ext p
  constructor
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    exact ⟨(a, b), ⟨ha, hb, hab⟩, rfl⟩
  · rintro ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
    exact ⟨a, ha, b, hb, hab, rfl⟩

private theorem continuous_halfDiffSymmMap (i : Fin d) : Continuous (halfDiffSymmMap i) := by
  unfold halfDiffSymmMap
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  by_cases hj : j = i
  · simp only [hj, ite_true]; fun_prop
  · simp only [hj, ite_false]; fun_prop

private theorem isLinearMap_halfDiffSymmMap (i : Fin d) : IsLinearMap ℝ (halfDiffSymmMap i) := by
  constructor
  · intro x y
    ext j
    by_cases hj : j = i
    · simp [halfDiffSymmMap, hj]; ring
    · simp [halfDiffSymmMap, hj]
  · intro c x
    ext j
    by_cases hj : j = i
    · simp [halfDiffSymmMap, hj]; ring
    · simp [halfDiffSymmMap, hj]

private theorem isClosed_sameLine (i : Fin d) :
    IsClosed {ab : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      ∀ j, j ≠ i → ab.1 j = ab.2 j} := by
  have : {ab : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      ∀ j, j ≠ i → ab.1 j = ab.2 j} =
      ⋂ j, ⋂ (_ : j ≠ i), {ab : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        ab.1 j = ab.2 j} := by
    ext ab; simp
  rw [this]
  exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)

/-- Half-difference symmetrisation along an axis maps compact sets to compact sets. -/
private theorem isCompact_halfDiffSymm (i : Fin d) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) : IsCompact (halfDiffSymm i K) := by
  rw [halfDiffSymm_eq_image]
  apply IsCompact.image _ (continuous_halfDiffSymmMap i)
  have hset : {ab : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      ab.1 ∈ K ∧ ab.2 ∈ K ∧ ∀ j, j ≠ i → ab.1 j = ab.2 j} =
      (K ×ˢ K) ∩ {ab | ∀ j, j ≠ i → ab.1 j = ab.2 j} := by
    ext ab; simp [and_assoc]
  rw [hset]
  exact (hK.prod hK).inter_right (isClosed_sameLine i)

/-- Half-difference symmetrisation along an axis maps convex sets to convex sets. -/
private theorem convex_halfDiffSymm (i : Fin d) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Convex ℝ K) : Convex ℝ (halfDiffSymm i K) := by
  rw [halfDiffSymm_eq_image]
  apply Convex.is_linear_image _ (isLinearMap_halfDiffSymmMap i)
  intro x hx y hy s t hs ht hst
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  refine ⟨hK hx1 hy1 hs ht hst, hK hx2 hy2 hs ht hst, fun j hj => ?_⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, hx3 j hj, hy3 j hj]

/-! ### Fibres and volume -/

/-- The fibre of `K` along the `i`-th axis above the remaining coordinates `y`. -/
private def axisFiber {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) (i : Fin (n + 1))
    (y : Fin n → ℝ) : Set ℝ :=
  {x | (WithLp.toLp 2 (i.insertNth x y) : EuclideanSpace ℝ (Fin (n + 1))) ∈ K}

private theorem agree_off_iff {n : ℕ} (i : Fin (n + 1)) (a b : Fin (n + 1) → ℝ) :
    (∀ j, j ≠ i → a j = b j) ↔ i.removeNth a = i.removeNth b := by
  constructor
  · intro h
    funext k
    exact h _ (Fin.succAbove_ne i k)
  · intro h j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact congrFun h k

private theorem axisFiber_halfDiffSymm {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (i : Fin (n + 1)) (y : Fin n → ℝ) :
    axisFiber (halfDiffSymm i K) i y = (1 / 2 : ℝ) • (axisFiber K i y - axisFiber K i y) := by
  ext x
  constructor
  · rintro ⟨a, ha, b, hb, hab, heq⟩
    have hx : x = (a i - b i) / 2 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v i) heq
      simpa using this
    have hy : y = i.removeNth (WithLp.ofLp a) := by
      funext k
      have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v (i.succAbove k)) heq
      simpa [Fin.succAbove_ne i k, Fin.removeNth] using this
    have hyb : y = i.removeNth (WithLp.ofLp b) := by
      rw [hy]
      exact (agree_off_iff i (WithLp.ofLp a) (WithLp.ofLp b)).mp hab
    refine ⟨a i - b i, ⟨a i, ?_, b i, ?_, rfl⟩, ?_⟩
    · change (WithLp.toLp 2 (i.insertNth (a i) y) : EuclideanSpace ℝ (Fin (n + 1))) ∈ K
      rw [hy, Fin.insertNth_self_removeNth]; exact ha
    · change (WithLp.toLp 2 (i.insertNth (b i) y) : EuclideanSpace ℝ (Fin (n + 1))) ∈ K
      rw [hyb, Fin.insertNth_self_removeNth]; exact hb
    · change (1 / 2 : ℝ) * (a i - b i) = x
      rw [hx]; ring
  · rintro ⟨z, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    refine ⟨WithLp.toLp 2 (i.insertNth u y), hu, WithLp.toLp 2 (i.insertNth v y), hv,
      fun j hj => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simp
    · ext j
      by_cases hj : j = i
      · subst hj; simp [smul_eq_mul]; ring
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [hj]

private theorem toLp_insertNth_self {n : ℕ} (i : Fin (n + 1))
    (p : EuclideanSpace ℝ (Fin (n + 1))) :
    WithLp.toLp 2 (i.insertNth (p i) (fun j => p (i.succAbove j))) = p := by
  apply WithLp.ofLp_injective 2
  change i.insertNth (p i) (fun j => p (i.succAbove j)) = WithLp.ofLp p
  exact Fin.insertNth_eq_iff.mpr ⟨rfl, rfl⟩

private theorem isCompact_axisFiber {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hK : IsCompact K) (i : Fin (n + 1)) (y : Fin n → ℝ) : IsCompact (axisFiber K i y) := by
  let slice : Set (EuclideanSpace ℝ (Fin (n + 1))) := {p | ∀ j : Fin n, p (i.succAbove j) = y j}
  have hslice : IsClosed slice := by
    have heq : slice = ⋂ j : Fin n, {p : EuclideanSpace ℝ (Fin (n + 1)) |
        p (i.succAbove j) = y j} := by
      ext p; simp [slice]
    rw [heq]
    exact isClosed_iInter (fun j => isClosed_eq (by fun_prop) continuous_const)
  have hfiber :
      axisFiber K i y = (fun p : EuclideanSpace ℝ (Fin (n + 1)) => p i) '' (K ∩ slice) := by
    ext x
    constructor
    · intro hx
      refine ⟨WithLp.toLp 2 (i.insertNth x y), ⟨hx, ?_⟩, ?_⟩
      · intro j
        simpa only [slice, WithLp.ofLp_toLp] using
          (Fin.insertNth_apply_succAbove (α := fun _ : Fin (n + 1) => ℝ) i x y j)
      · simpa only [WithLp.ofLp_toLp] using
          (Fin.insertNth_apply_same (α := fun _ : Fin (n + 1) => ℝ) i x y)
    · rintro ⟨p, ⟨hp, hy⟩, rfl⟩
      have hy' : y = fun j => p (i.succAbove j) := by
        ext j; exact (hy j).symm
      change (WithLp.toLp 2 (i.insertNth (p i) y) : EuclideanSpace ℝ (Fin (n + 1))) ∈ K
      rw [hy', toLp_insertNth_self]
      exact hp
  rw [hfiber]
  exact (hK.inter_right hslice).image (by fun_prop)

private theorem convex_axisFiber {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hK : Convex ℝ K) (i : Fin (n + 1)) (y : Fin n → ℝ) : Convex ℝ (axisFiber K i y) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  have h := hK hx₁ hx₂ ha hb hab
  have heq : a • (WithLp.toLp 2 (i.insertNth x₁ y) : EuclideanSpace ℝ (Fin (n + 1))) +
      b • WithLp.toLp 2 (i.insertNth x₂ y) = WithLp.toLp 2 (i.insertNth (a * x₁ + b * x₂) y) := by
    apply WithLp.ofLp_injective 2
    apply funext
    refine (Fin.forall_iff_succAbove i).mpr ⟨?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.insertNth_apply_same]
    · intro j
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.insertNth_apply_succAbove]
      linear_combination y j * hab
  change (WithLp.toLp 2 (i.insertNth (a * x₁ + b * x₂) y) : EuclideanSpace ℝ (Fin (n + 1))) ∈ K
  rwa [heq] at h

/-- A compact convex subset of `ℝ` has the same length as its half-difference set. -/
private theorem volume_half_sub_self {A : Set ℝ} (hA : IsCompact A) (hA' : Convex ℝ A) :
    volume ((1 / 2 : ℝ) • (A - A)) = volume A := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  have horder : sInf A ≤ sSup A := csInf_le hA.bddBelow (hA.sSup_mem hne)
  have hAeq : A = Set.Icc (sInf A) (sSup A) :=
    Set.Subset.antisymm (fun x hx => ⟨csInf_le hA.bddBelow hx, le_csSup hA.bddAbove hx⟩)
      (hA'.ordConnected.out (hA.sInf_mem hne) (hA.sSup_mem hne))
  have hhalf : (1 / 2 : ℝ) • (Set.Icc (sInf A) (sSup A) - Set.Icc (sInf A) (sSup A)) =
      Set.Icc ((sInf A - sSup A) / 2) ((sSup A - sInf A) / 2) := by
    rw [Set.Icc_sub_Icc horder horder]
    change (fun x : ℝ => (1 / 2 : ℝ) * x) '' Set.Icc (sInf A - sSup A) (sSup A - sInf A) = _
    rw [Set.image_mul_left_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith)]
    congr 1 <;> ring
  rw [hAeq, hhalf, Real.volume_Icc, Real.volume_Icc]
  congr 1
  ring

/-- Separating the `i`-th coordinate from the others, as a measurable equivalence. -/
private def axisCoordinates {n : ℕ} (i : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × (Fin n → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)

private theorem measurePreserving_axisCoordinates {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (axisCoordinates i) volume volume :=
  (PiLp.volume_preserving_ofLp (Fin (n + 1))).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)

private theorem axisCoordinates_apply {n : ℕ} (i : Fin (n + 1))
    (p : EuclideanSpace ℝ (Fin (n + 1))) :
    axisCoordinates i p = (p i, fun j => p (i.succAbove j)) := by
  rw [axisCoordinates, MeasurableEquiv.trans_apply, MeasurableEquiv.toLp_symm_apply,
    MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
  rfl

private theorem preimage_axisCoordinates_image {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (i : Fin (n + 1)) (y : Fin n → ℝ) :
    (fun x : ℝ => (x, y)) ⁻¹' (axisCoordinates i '' K) = axisFiber K i y := by
  ext x
  constructor
  · rintro ⟨p, hp, hcoord⟩
    rw [axisCoordinates_apply] at hcoord
    have h1 : p i = x := congrArg Prod.fst hcoord
    have h2 : (fun j => p (i.succAbove j)) = y := congrArg Prod.snd hcoord
    change (WithLp.toLp 2 (i.insertNth x y) : EuclideanSpace ℝ (Fin (n + 1))) ∈ K
    rw [← h1, ← h2, toLp_insertNth_self]
    exact hp
  · intro hx
    refine ⟨WithLp.toLp 2 (i.insertNth x y), hx, ?_⟩
    rw [axisCoordinates_apply]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

/-- Fubini along the `i`-th axis: the volume of a measurable set is the integral of the lengths of
its fibres. -/
private theorem volume_eq_lintegral_axisFiber {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hK : MeasurableSet K) (i : Fin (n + 1)) :
    volume K = ∫⁻ y : Fin n → ℝ, volume (axisFiber K i y) := by
  have himage : MeasurableSet (axisCoordinates i '' K) :=
    (axisCoordinates i).measurableSet_image.mpr hK
  have hmap := Measure.map_apply (μ := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))))
    (axisCoordinates i).measurable himage
  have hpre : axisCoordinates i ⁻¹' (axisCoordinates i '' K) = K :=
    (axisCoordinates i).toEquiv.preimage_image K
  rw [(measurePreserving_axisCoordinates i).map_eq, hpre] at hmap
  rw [← hmap]
  change ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
    (axisCoordinates i '' K) = _
  rw [Measure.prod_apply_symm himage]
  exact lintegral_congr fun y => by rw [preimage_axisCoordinates_image]

private theorem volume_halfDiffSymm_succ {n : ℕ} (i : Fin (n + 1))
    {K : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hK : IsCompact K) (hK' : Convex ℝ K) :
    volume (halfDiffSymm i K) = volume K := by
  rw [volume_eq_lintegral_axisFiber (isCompact_halfDiffSymm i hK).isClosed.measurableSet i,
    volume_eq_lintegral_axisFiber hK.isClosed.measurableSet i]
  refine lintegral_congr fun y => ?_
  rw [axisFiber_halfDiffSymm]
  exact volume_half_sub_self (isCompact_axisFiber hK i y) (convex_axisFiber hK' i y)

/-- Half-difference symmetrisation along an axis preserves the volume of a compact convex
set. -/
private theorem volume_halfDiffSymm (i : Fin d) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hK' : Convex ℝ K) : volume (halfDiffSymm i K) = volume K := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n => exact volume_halfDiffSymm_succ i hK hK'

/-! ### Symmetrisation along every axis -/

/-- Iterated half-difference symmetrisation along the axes of a list, the head of the list
being applied last. -/
private def halfDiffSymmList (l : List (Fin d)) (K : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  l.foldr halfDiffSymm K

/-- Half-difference symmetrisation along every coordinate axis, the last coordinate first and
the coordinate `0` last. -/
private def halfDiffSymmAll (K : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  (List.finRange d).foldr halfDiffSymm K

private theorem halfDiffSymmAll_eq (K : Set (EuclideanSpace ℝ (Fin d))) :
    halfDiffSymmAll K = halfDiffSymmList (List.finRange d) K := rfl

private theorem dist_le_of_mem_halfDiffSymmList (l : List (Fin d))
    {K : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ} (hK : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) :
    ∀ x ∈ halfDiffSymmList l K, ∀ y ∈ halfDiffSymmList l K, dist x y ≤ D := by
  induction l with
  | nil => exact hK
  | cons i l ih => exact fun x hx y hy => dist_le_of_mem_halfDiffSymm i ih hx hy

private theorem isCompact_halfDiffSymmList (l : List (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) : IsCompact (halfDiffSymmList l K) := by
  induction l with
  | nil => exact hK
  | cons i l ih => exact isCompact_halfDiffSymm i ih

private theorem convex_halfDiffSymmList (l : List (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Convex ℝ K) : Convex ℝ (halfDiffSymmList l K) := by
  induction l with
  | nil => exact hK
  | cons i l ih => exact convex_halfDiffSymm i ih

private theorem axisReflect_mem_halfDiffSymmList (l : List (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    ∀ j ∈ l, ∀ p ∈ halfDiffSymmList l K, axisReflect j p ∈ halfDiffSymmList l K := by
  induction l with
  | nil => intro j hj; simp at hj
  | cons i l ih =>
    intro j hj p hp
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact axisReflect_mem_halfDiffSymm j _ hp
    · exact axisReflect_mem_halfDiffSymm_of_forall i j (fun q hq => ih j hj' q hq) hp

private theorem volume_halfDiffSymmList (l : List (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hK' : Convex ℝ K) : volume (halfDiffSymmList l K) = volume K := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change volume (halfDiffSymm i (halfDiffSymmList l K)) = volume K
    rw [volume_halfDiffSymm i (isCompact_halfDiffSymmList l hK) (convex_halfDiffSymmList l hK'), ih]

/-- Change the sign of the coordinates indexed by `s`. -/
private def reflectSet (s : Finset (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => if j ∈ s then -v j else v j)

private theorem reflectSet_mem {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : ∀ j, ∀ p ∈ S, axisReflect j p ∈ S) (s : Finset (Fin d)) :
    ∀ p ∈ S, reflectSet s p ∈ S := by
  induction s using Finset.induction_on with
  | empty =>
    intro p hp
    have : reflectSet (∅ : Finset (Fin d)) p = p := by ext j; simp [reflectSet]
    rwa [this]
  | insert j s hjs ih =>
    intro p hp
    have heq : reflectSet (insert j s) p = axisReflect j (reflectSet s p) := by
      ext k
      by_cases hkj : k = j
      · subst hkj; simp [reflectSet, axisReflect, hjs]
      · simp [reflectSet, axisReflect, hkj]
    rw [heq]
    exact hS j _ (ih p hp)

/-- Half-difference symmetrisation of any set along all axes gives a centrally symmetric set. -/
private theorem neg_mem_halfDiffSymmAll (K : Set (EuclideanSpace ℝ (Fin d)))
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ halfDiffSymmAll K) : -p ∈ halfDiffSymmAll K := by
  rw [halfDiffSymmAll_eq] at hp ⊢
  have h := reflectSet_mem (fun j q hq => axisReflect_mem_halfDiffSymmList (List.finRange d) K j
    (List.mem_finRange j) q hq) Finset.univ p hp
  have heq : reflectSet Finset.univ p = -p := by ext j; simp [reflectSet]
  rwa [heq] at h

/-- Half-difference symmetrisation along all axes does not increase distances. -/
private theorem dist_le_of_mem_halfDiffSymmAll {K : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hK : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) :
    ∀ x ∈ halfDiffSymmAll K, ∀ y ∈ halfDiffSymmAll K, dist x y ≤ D :=
  dist_le_of_mem_halfDiffSymmList _ hK

/-- Half-difference symmetrisation along all axes preserves the volume of a compact convex
set. -/
private theorem volume_halfDiffSymmAll {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hK' : Convex ℝ K) : volume (halfDiffSymmAll K) = volume K :=
  volume_halfDiffSymmList _ hK hK'

/-! ### The isodiametric inequality -/

/-- A centrally symmetric version of the bound: the full symmetrisation of a set whose points are
pairwise at distance at most `D` lies in the closed ball of radius `D / 2`. -/
private theorem volume_halfDiffSymmAll_le {K : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hD : 0 ≤ D) (hK : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) :
    volume (halfDiffSymmAll K) ≤
      ENNReal.ofReal ((D / 2) ^ d) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hsub : halfDiffSymmAll K ⊆ closedBall 0 (D / 2) := by
    intro x hx
    have h := dist_le_of_mem_halfDiffSymmAll hK x hx (-x) (neg_mem_halfDiffSymmAll K hx)
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ x, norm_smul, Real.norm_two] at h
    rw [mem_closedBall, dist_zero_right]
    linarith
  calc volume (halfDiffSymmAll K)
      ≤ volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) (D / 2)) := measure_mono hsub
    _ = _ := by
        rw [Measure.addHaar_closedBall volume _ (by linarith), finrank_euclideanSpace_fin]

private theorem closedConvexHull_subset_closedBall {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {D : ℝ} (hs : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D)
    {c : EuclideanSpace ℝ (Fin n)} (hc : c ∈ s) : closedConvexHull ℝ s ⊆ closedBall c D :=
  closedConvexHull_min (fun x hx => hs x hx c hc) (convex_closedBall c D) isClosed_closedBall

private theorem dist_le_of_mem_closedConvexHull {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    {D : ℝ} (hs : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) :
    ∀ x ∈ closedConvexHull ℝ s, ∀ y ∈ closedConvexHull ℝ s, dist x y ≤ D := by
  intro x hx y hy
  have hsub : s ⊆ closedBall x D := by
    intro z hz
    have h := closedConvexHull_subset_closedBall hs hz hx
    simpa only [mem_closedBall, dist_comm] using h
  have hhull := closedConvexHull_min hsub (convex_closedBall x D) isClosed_closedBall
  simpa only [mem_closedBall, dist_comm] using hhull hy

private theorem isCompact_closedConvexHull_of_dist_le {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {D : ℝ} (hs : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) :
    IsCompact (closedConvexHull ℝ s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · have hsub : closedConvexHull ℝ (∅ : Set (EuclideanSpace ℝ (Fin n))) ⊆ ∅ :=
      closedConvexHull_min (by simp) convex_empty isClosed_empty
    rw [Set.subset_empty_iff.mp hsub]
    exact isCompact_empty
  · exact (isCompact_closedBall c D).of_isClosed_subset isClosed_closedConvexHull
      (closedConvexHull_subset_closedBall hs hc)

/-- **Isodiametric inequality for a distance bound.** If all points of a set `s ⊆ ℝᵈ` are
pairwise at distance at most `D`, then the (outer) volume of `s` is at most
`ENNReal.ofReal ((D / 2) ^ d)` times the volume of the unit ball. If `D < 0`, then `s` is empty
(each of its points is at distance `0` from itself), so the bound holds trivially; for `D ≥ 0` it
is the volume of a closed ball of radius `D / 2`. -/
theorem volume_le_of_dist_le (s : Set (EuclideanSpace ℝ (Fin d))) {D : ℝ}
    (hs : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) :
    volume s ≤ ENNReal.ofReal ((D / 2) ^ d) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  have hD : 0 ≤ D := by simpa using hs x hx x hx
  calc volume s ≤ volume (closedConvexHull ℝ s) := measure_mono subset_closedConvexHull
    _ = volume (halfDiffSymmAll (closedConvexHull ℝ s)) :=
        (volume_halfDiffSymmAll (isCompact_closedConvexHull_of_dist_le hs)
          convex_closedConvexHull).symm
    _ ≤ _ := volume_halfDiffSymmAll_le hD (dist_le_of_mem_closedConvexHull hs)

private theorem ball_zero_one_eq_univ_of_fin_zero :
    ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ := by
  ext p
  have hp : p = 0 := by
    ext i
    exact Fin.elim0 i
  subst p
  simp

/-- **Isodiametric inequality.** For every set `s ⊆ ℝᵈ`, with no measurability or boundedness
assumption, the (outer) volume of `s` is at most `ω_d / 2 ^ d · (diam s) ^ d`, where `ω_d` is the
volume of the unit ball and `diam s` is the extended diameter of `s`. In words, a ball has the
largest volume among sets of a given diameter. In dimension `0` both sides equal `1` for a
nonempty set. -/
theorem isodiametric_inequality (s : Set (EuclideanSpace ℝ (Fin d))) :
    volume s ≤
      volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / 2 ^ d * ediam s ^ d := by
  cases d with
  | zero =>
    rw [pow_zero, pow_zero, div_one, mul_one, ball_zero_one_eq_univ_of_fin_zero]
    exact measure_mono (Set.subset_univ s)
  | succ n =>
    by_cases hinf : ediam s = ⊤
    · have hcoef : volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) / 2 ^ (n + 1) ≠ 0 :=
        (ENNReal.div_pos (measure_ball_pos volume _ one_pos).ne' (by finiteness)).ne'
      simp [hinf, hcoef]
    · set D := (ediam s).toReal
      have hD : 0 ≤ D := ENNReal.toReal_nonneg
      have hs : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D := by
        intro x hx y hy
        have h := ENNReal.toReal_mono hinf (edist_le_ediam_of_mem hx hy)
        simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using h
      have h := volume_le_of_dist_le s hs
      have hformula : ENNReal.ofReal ((D / 2) ^ (n + 1)) *
          volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) =
          volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) / 2 ^ (n + 1) *
            ENNReal.ofReal (D ^ (n + 1)) := by
        rw [div_pow, ENNReal.ofReal_div_of_pos (by positivity),
          ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
        simp only [div_eq_mul_inv]
        ring
      rw [hformula] at h
      rw [← ENNReal.ofReal_toReal hinf, ← ENNReal.ofReal_pow hD]
      exact h

end MathlibExt.EuclideanSpace

namespace MathlibExt.InnerProductSpace

/-- **Isodiametric inequality in an inner product space.** Let `V` be a real inner product space
of finite dimension `n`, with its Borel σ-algebra and Lebesgue measure `volume`. For every set
`s ⊆ V`, the (outer) volume of `s` is at most `ω / 2 ^ n · (diam s) ^ n`, where `ω` is the volume
of the unit ball of `V` and `diam s` is the extended diameter of `s`. -/
theorem isodiametric_inequality {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (s : Set V) :
    volume s ≤ volume (ball (0 : V) 1) / 2 ^ Module.finrank ℝ V * ediam s ^ Module.finrank ℝ V := by
  set b := stdOrthonormalBasis ℝ V
  have hmp := b.measurePreserving_repr
  have hemb : MeasurableEmbedding b.repr := b.repr.toHomeomorph.measurableEmbedding
  have h1 : volume s = volume (b.repr '' s) := by
    rw [← hmp.measure_preimage_emb hemb, b.repr.injective.preimage_image]
  have h2 : volume (ball (0 : V) 1) =
      volume (ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) 1) := by
    rw [← hmp.measure_preimage_emb hemb, b.repr.preimage_ball, map_zero]
  rw [h1, h2, ← b.repr.isometry.ediam_image s]
  exact EuclideanSpace.isodiametric_inequality _

end MathlibExt.InnerProductSpace
