/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.WarsawCircle.Model
import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Paths cannot cross the oscillating seam

In the real pullback of the circle coordinate, clip a path to a bounded sine graph
and its limiting interval. A crossing would join the two path components of the
ordinary closed sine curve. Thus an angular lift starting in $(0,1]$ remains there,
including when the original path runs along the vertical interval.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §1.3, Exercise 7, printed p. 79.
-/

public noncomputable section

open Set Real Function Topology ContinuousMap
open scoped unitInterval
namespace WarsawCircle

private lemma separated {A : Type*} [TopologicalSpace A] [PathConnectedSpace A]
    (r : C(A, ℝ × ℝ)) (hr : range r ⊆ TopologistsSineCurve.T) {i j : A}
    (hi : r i ∈ TopologistsSineCurve.S) (hj : r j ∈ TopologistsSineCurve.Z) : False := by
  have hs : IsPathConnected TopologistsSineCurve.S :=
    (convex_Ioi (𝕜 := ℝ) 0).isPathConnected (nonempty_Ioi) |>.image' (by
      exact continuousOn_id.prodMk (continuous_sin.comp_continuousOn
        (continuousOn_inv₀.mono fun x hx => hx.ne')))
  have hz : IsPathConnected TopologistsSineCurve.Z :=
    ((convex_Icc (-1 : ℝ) 1).isPathConnected (nonempty_Icc.mpr (by norm_num))).image
      (continuous_const.prodMk continuous_id)
  have u := hs.union (isPathConnected_range r.continuous) ⟨r i, hi, mem_range_self i⟩
  have v := u.union hz ⟨r j, Or.inr (mem_range_self j), hj⟩
  apply TopologistsSineCurve.not_isPathConnected_T
  convert v using 1; exact le_antisymm (union_subset (subset_trans subset_union_left
    subset_union_left) subset_union_right) (union_subset (union_subset subset_union_left hr)
    subset_union_right)

private lemma barrier {A : Type*} [TopologicalSpace A] [PathConnectedSpace A]
    (a y : C(A, ℝ)) (hy : ∀ j, y j ∈ Icc (-1) 1)
    (wave : ∀ j, 0 < a j → a j ≤ cutoff → y j = sin (a j)⁻¹) (i j : A) :
    0 < a i → 0 < a j := by
  intro hi; by_contra! hj
  let v (s : A) := if a s ≤ cutoff then y s else sin cutoff⁻¹
  have cv : Continuous v := y.continuous.if_le continuous_const a.continuous continuous_const
    fun s hs => (wave s (hs ▸ cutoff_pos) hs.le).trans (by rw [hs])
  let r : C(A, ℝ × ℝ) := ⟨fun s => (min (max (a s) 0) cutoff, v s),
    ((a.continuous.max continuous_const).min continuous_const).prodMk cv⟩
  have pos {s : A} (h : 0 < a s) : r s ∈ TopologistsSineCurve.S := by
    refine ⟨min (a s) cutoff, lt_min h cutoff_pos, ?_⟩
    apply Prod.ext
    · change _ = min (max (a s) 0) cutoff; rw [max_eq_left h.le]
    · change sin (min (a s) cutoff)⁻¹ = v s
      by_cases hc : a s ≤ cutoff
      · simp [v, hc, (wave s h hc).symm]
      · simp [v, hc, min_eq_right (le_of_not_ge hc)]
  have neg {s : A} (h : a s ≤ 0) : r s ∈ TopologistsSineCurve.Z := by
    refine ⟨y s, hy s, ?_⟩; apply Prod.ext
    · change 0 = min (max (a s) 0) cutoff; rw [max_eq_right h, min_eq_left cutoff_pos.le]
    · change _ = v s; simp [v, h.trans cutoff_pos.le]
  exact separated r (by rintro _ ⟨s, rfl⟩; rcases lt_or_ge 0 (a s) with h | h
                        · exact Or.inl (pos h)
                        · exact Or.inr (neg h)) (pos hi) (neg hj)

private abbrev turnCover := AddCircle.isCoveringMap_coe (1 : ℝ)
private def cutParam : Space ≃ Parameter := (Equiv.ofBijective param ⟨param_injective,
  param_surjective⟩).symm
private lemma cut_spec (w : Space) : param (cutParam w) = w :=
  (Equiv.ofBijective param ⟨param_injective, param_surjective⟩).apply_symm_apply w
private lemma cut_param (t : Parameter) : cutParam (param t) = t :=
  (Equiv.ofBijective param ⟨param_injective, param_surjective⟩).symm_apply_apply t

private lemma cut_continuous {A : Type*} [TopologicalSpace A] [PathConnectedSpace A]
    (f : C(A, Space)) (a : C(A, ℝ)) (i : A) (hi : a i ∈ Ioc 0 1)
    (lift : ∀ j, (a j : UnitAddCircle) = projection (f j)) : Continuous (cutParam ∘ f) := by
  let y : C(A, ℝ) := ⟨fun j => (f j).val.2, (continuous_subtype_val.comp f.continuous).snd⟩
  have raw_mem (j : A) : ((a j : UnitAddCircle), y j) ∈ range raw := by rw [lift]; exact (f j).2
  have hy (j : A) : y j ∈ Icc (-1) 1 := by
    obtain ⟨t, e⟩ := raw_mem j
    rw [← show level t = y j from congrArg Prod.snd e]; exact level_mem t
  have wave (x : ℝ) (j : A) (hx : 0 < x) (hc : x ≤ cutoff) (eq : (x : UnitAddCircle) = a j) :
      y j = sin x⁻¹ := (height_of_angle ⟨hx, hc.trans_lt cutoff_lt_one⟩
        (by rw [eq]; exact raw_mem j)).trans (height_eq hc)
  have pos (j : A) : 0 < a j := barrier a y hy (fun k hk hc => wave _ k hk hc rfl) i j hi.1
  let b : C(A, ℝ) := ⟨fun j => a j - 1, a.continuous.sub continuous_const⟩
  have wb (k : A) (hp : 0 < b k) (hc : b k ≤ cutoff) : y k = sin (b k)⁻¹ := by
    apply wave _ k hp hc; change ((a k - 1 : ℝ) : UnitAddCircle) = a k
    rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
  have cap (j : A) : a j ≤ 1 := by
    by_contra! hh; have bad := barrier b y hy wb j i (sub_pos.mpr hh)
    exact (not_lt_of_ge hi.2) (sub_pos.mp bad)
  have angle_eq (j : A) : angle (cutParam (f j)) = a j := by
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := (1 : ℝ)) (a := 0)
      (by simpa using angle_mem (cutParam (f j))) (by simpa using And.intro (pos j) (cap j))).mp
    exact (congrArg projection (cut_spec (f j))).trans (lift j).symm
  have level_eq (j : A) : level (cutParam (f j)) = y j :=
    congrArg (fun w : Space => w.val.2) (cut_spec (f j))
  apply continuous_induced_rng.mpr
  have h (j : A) : (cutParam (f j)).val = a j + y j - height (a j) := by
    rw [← parameter_formula (cutParam (f j)), angle_eq, level_eq]
  exact (a.continuous.add y.continuous |>.sub (continuous_iff_continuousAt.mpr fun j =>
    (continuousAt_height (pos j)).comp a.continuous.continuousAt)).congr (fun j => (h j).symm)

/-- **Paths in the Warsaw circle lift uniquely to its half-open parametrizing interval.**
The continuous bijection from $(0,3]$ traverses the oscillating arc, the horizontal
return, and then the vertical segment. Every path between two of its values has exactly
one continuous path between the specified parameters that projects to it, even though
the parametrization need not have continuous inverse on the full space.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 7, p. 79, for the failure of lifting on the quasi-circle with trivial
fundamental group. Unique lifting of paths through this parametrization is derived here. -/
theorem unique_path {t u : Parameter} (p : Path (param t) (param u)) :
    ∃! q : Path t u, q.map param.continuous = p := by
  let : ContractibleSpace I := (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).contractibleSpace
    ⟨0, by norm_num⟩
  let f := p.toContinuousMap
  let ang := projection.comp f
  have e : ang 0 = (angle t : UnitAddCircle) := congrArg projection p.source
  let a := turnCover.liftPath ang (angle t) e
  have ha := turnCover.liftPath_zero ang (angle t) e
  have c := cut_continuous f a 0 (ha ▸ angle_mem t) (fun j =>
    congrFun (turnCover.liftPath_lifts ang (angle t) e) j)
  let q : Path t u := ⟨⟨cutParam ∘ f, c⟩, (congrArg cutParam p.source).trans (cut_param t),
    (congrArg cutParam p.target).trans (cut_param u)⟩
  refine ⟨q, Path.ext (funext fun j => cut_spec (f j)), ?_⟩
  intro q' eq; apply Path.ext; funext j; apply param_injective
  exact (DFunLike.congr_fun eq j).trans (cut_spec (f j)).symm

/-- **The Warsaw circle is simply connected.**
In the quasi-circle comprising the oscillating sine graph, its limiting interval and
the return arc, any two points can be joined, and any two paths with the same endpoints
are homotopic keeping the endpoints fixed. In particular all its based loops contract.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 7, printed p. 79, for the trivial fundamental group of the quasi-circle. -/
theorem simplyConnected : SimplyConnectedSpace Space := by
  let : ContractibleSpace Parameter := (convex_Ioc (𝕜 := ℝ) (0 : ℝ) 3).contractibleSpace
    ⟨1, by norm_num⟩
  refine simply_connected_iff_paths_homotopic'.mpr ⟨param_surjective.pathConnectedSpace
    param.continuous, ?_⟩
  intro x y p q; obtain ⟨t, rfl⟩ := param_surjective x; obtain ⟨u, rfl⟩ := param_surjective y
  obtain ⟨p', ep, _⟩ := unique_path p; obtain ⟨q', eq, _⟩ := unique_path q
  rw [← ep, ← eq]; exact (SimplyConnectedSpace.paths_homotopic p' q').map param

end WarsawCircle
