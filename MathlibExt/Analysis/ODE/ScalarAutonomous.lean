/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.Basic
public import MathlibExt.Dynamics.EquilibriumStability

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import MathlibExt.Analysis.ODE.RectangularInvariant

/-!
# Scalar autonomous equations: monotone convergence and stability from sign conditions

Let `F : ℝ → ℝ` be locally Lipschitz. A solution of the autonomous equation `x' = F(x)` on
`[0, ∞)` is an integral curve `IsIntegralCurveOn x (fun _ => F) (Ici 0)`: at every `t ≥ 0` it has
the derivative `F (x t)` within `[0, ∞)`, so the derivative at `0` is one-sided. This file
proves that such a solution moves monotonically to the zero of `F` towards which `F` pushes it,
that none starts above a zero `a` near which `F y ≥ c (y - a)²`, and the stability notions of
`MathlibExt.Dynamics.EquilibriumStability` that follow from the sign of `F` around a zero, for the
solution relation `fun x => IsIntegralCurveOn x (fun _ => F) (Ici 0)`.

## Main results

* `eqOn_Ici_of_isIntegralCurveOn`: forward uniqueness, for a locally Lipschitz field on a normed
  space.
* `exists_forall_hasDerivAt_mem_Icc`: if `F` is Lipschitz on `[lo, hi]`, `F lo ≥ 0` and
  `F hi ≤ 0`, then from every point of `[lo, hi]` a solution on `[a, ∞)` exists that stays in
  `[lo, hi]`.
* `apply_eq_zero_of_tendsto`: the limit of a convergent solution is a zero of `F`.
* `tendsto_of_forall_mem_Ico_pos`, `tendsto_of_forall_mem_Ioc_neg`: a solution that starts below
  (above) a zero `a` of `F`, with `F > 0` (`F < 0`) from its starting point to `a`, is monotone
  (antitone), stays between its starting point and `a`, and tends to `a`.
* `isLyapunovStable_of_pos_of_neg`: if `F > 0` on `(b, a)`, `F a = 0` and `F < 0` on `(a, c)`,
  then `a` is Lyapunov stable and attracts every solution that starts in `(b, c)`.
* `isLyapunovStable_of_pos_of_subset_Iic`: the one-sided form, for solutions starting at or
  below `a`.
* `not_isLyapunovStable_of_neg`: if `F b = F a = 0` with `b < a` and `F < 0` on `(b, a)`, then
  `a` is not Lyapunov stable.
* `apply_zero_le_of_mul_sq_le`: if `F y ≥ c (y - a)²` above `a`, with `c > 0`, then no solution
  on `[0, ∞)` starts above `a`.
-/

@[expose] public section

open Set Filter Topology
open scoped NNReal

namespace MathlibExt.Analysis.ODE

open MathlibExt.Dynamics.EquilibriumStability

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Forward uniqueness** for an autonomous equation `x' = F(x)` whose field `F` is locally
Lipschitz: two solutions on `[a, ∞)` that agree at `a` agree on `[a, ∞)`. -/
theorem eqOn_Ici_of_isIntegralCurveOn {F : E → E} (hF : LocallyLipschitz F) {a : ℝ}
    {x y : ℝ → E} (hx : IsIntegralCurveOn x (fun _ => F) (Ici a))
    (hy : IsIntegralCurveOn y (fun _ => F) (Ici a)) (ha : x a = y a) : EqOn x y (Ici a) := by
  intro t ht
  have hxc : ContinuousOn x (Icc a t) := hx.continuousOn.mono Icc_subset_Ici_self
  have hyc : ContinuousOn y (Icc a t) := hy.continuousOn.mono Icc_subset_Ici_self
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc.image_of_continuousOn hxc).union (isCompact_Icc.image_of_continuousOn hyc))
    hF.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F)
    (s := fun _ => x '' Icc a t ∪ y '' Icc a t) (fun _ _ => hK) hxc
    (fun r hr => (hx r hr.1).mono (Ici_subset_Ici.2 hr.1))
    (fun r hr => Or.inl ⟨r, Ico_subset_Icc_self hr, rfl⟩) hyc
    (fun r hr => (hy r hr.1).mono (Ici_subset_Ici.2 hr.1))
    (fun r hr => Or.inr ⟨r, Ico_subset_Icc_self hr, rfl⟩) ha ⟨ht, le_rfl⟩

end Uniqueness

variable {F : ℝ → ℝ} {x : ℝ → ℝ}

/-- **Solutions trapped in an interval.** If `F : ℝ → ℝ` is Lipschitz on `[lo, hi]` (with
`lo ≤ hi`), `F lo ≥ 0` and `F hi ≤ 0`, then for every `x₀ ∈ [lo, hi]` and every `a` there is
`x : ℝ → ℝ` with `x a = x₀` that stays in `[lo, hi]` on `[a, ∞)` and has the two-sided derivative
`F (x t)` at every `t ≥ a`. Nothing is assumed about `F` outside `[lo, hi]`. -/
theorem exists_forall_hasDerivAt_mem_Icc {lo hi : ℝ} {K : ℝ≥0} (hlohi : lo ≤ hi)
    (hF : LipschitzOnWith K F (Icc lo hi)) (hlo : 0 ≤ F lo) (hhi : F hi ≤ 0) (a : ℝ) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc lo hi) :
    ∃ x : ℝ → ℝ, x a = x₀ ∧ (∀ t ∈ Ici a, x t ∈ Icc lo hi) ∧
      ∀ t ∈ Ici a, HasDerivAt x (F (x t)) t := by
  have hlip : LipschitzOnWith K (fun (y : Unit → ℝ) (_ : Unit) => F (y ()))
      (Icc (fun _ => lo) (fun _ => hi)) := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    refine (dist_pi_le_iff (mul_nonneg K.2 dist_nonneg)).2 fun _ => ?_
    exact (hF.dist_le_mul _ ⟨hy.1 (), hy.2 ()⟩ _ ⟨hz.1 (), hz.2 ()⟩).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist y z ()) K.2)
  obtain ⟨y, hya, hybox, hy⟩ := exists_forward_solution_in_Icc (fun _ => hlohi) hlip
    (fun y _ i => ⟨fun h => by rw [show y () = lo from h]; exact hlo,
      fun h => by rw [show y () = hi from h]; exact hhi⟩) a (x₀ := fun _ => x₀)
    ⟨fun _ => hx₀.1, fun _ => hx₀.2⟩
  exact ⟨fun t => y t (), congrFun hya (), fun t ht => ⟨(hybox t ht).1 (), (hybox t ht).2 ()⟩,
    fun t ht => hasDerivAt_pi.1 (hy t ht) ()⟩

/-- **The limit of a solution is an equilibrium.** If `x` solves `x' = F(x)` on `[0, ∞)`, `x t`
tends to `L` as `t → ∞`, and `F` is continuous at `L`, then `F L = 0`. -/
theorem apply_eq_zero_of_tendsto {L : ℝ} (hx : IsIntegralCurveOn x (fun _ => F) (Ici 0))
    (hF : ContinuousAt F L) (hL : Tendsto x atTop (𝓝 L)) : F L = 0 := by
  have hmvt : ∀ n : ℕ, ∃ c ∈ Ioo (n : ℝ) (n + 1), F (x c) = x (n + 1) - x n := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope x (fun t => F (x t)) (lt_add_one (n : ℝ))
      (hx.continuousOn.mono fun t ht => hn.trans ht.1)
      (fun t ht => (hx t (hn.trans ht.1.le)).hasDerivAt (Ici_mem_nhds (hn.trans_lt ht.1)))
    refine ⟨c, hc, ?_⟩
    rw [h, add_sub_cancel_left, div_one]
  choose c hc hcF using hmvt
  have hc_top : Tendsto c atTop atTop :=
    tendsto_atTop_mono (fun n => (hc n).1.le) tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n => F (x (c n))) atTop (𝓝 (F L)) :=
    hF.tendsto.comp (hL.comp hc_top)
  have h2 : Tendsto (fun n : ℕ => x (n + 1) - x n) atTop (𝓝 (L - L)) :=
    (hL.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).sub
      (hL.comp tendsto_natCast_atTop_atTop)
  rw [sub_self] at h2
  exact tendsto_nhds_unique h1 (h2.congr fun n => (hcF n).symm)

/-- A solution of `x' = F(x)` on `[0, ∞)` with `F (x 0) > 0` never returns below `x 0`: each time
it is at `x 0` it moves up. -/
private lemma apply_zero_le_of_pos (hx : IsIntegralCurveOn x (fun _ => F) (Ici 0))
    (h : 0 < F (x 0)) : ∀ t ∈ Ici (0 : ℝ), x 0 ≤ x t := by
  intro t ht
  have key := image_le_of_deriv_right_lt_deriv_boundary' (f := fun r => -x r)
    (f' := fun r => -F (x r)) (a := 0) (b := t) (B := fun _ => -x 0) (B' := fun _ => 0)
    (hx.continuousOn.mono Icc_subset_Ici_self).neg
    (fun r hr => ((hx r hr.1).mono (Ici_subset_Ici.2 hr.1)).neg) le_rfl continuousOn_const
    (fun r _ => hasDerivWithinAt_const r _ _)
    (fun r _ hr => by
      have hxr : x r = x 0 := neg_injective hr
      simp only [hxr]
      linarith)
    ⟨ht, le_rfl⟩
  simpa using key

/-- **Monotone convergence from below.** Let `F` be locally Lipschitz and `x` a solution of
`x' = F(x)` on `[0, ∞)`. If `F a = 0`, `x 0 ≤ a` and `F > 0` on `[x 0, a)`, then `x` is monotone
on `[0, ∞)`, stays in `[x 0, a]` there, and tends to `a`. -/
theorem tendsto_of_forall_mem_Ico_pos (hF : LocallyLipschitz F)
    (hx : IsIntegralCurveOn x (fun _ => F) (Ici 0)) {a : ℝ} (hxa : x 0 ≤ a) (hFa : F a = 0)
    (hpos : ∀ y ∈ Ico (x 0) a, 0 < F y) :
    MonotoneOn x (Ici 0) ∧ (∀ t ∈ Ici (0 : ℝ), x t ∈ Icc (x 0) a) ∧
      Tendsto x atTop (𝓝 a) := by
  have hconst (t₀ : ℝ) : IsIntegralCurveOn (fun _ => a) (fun _ => F) (Ici t₀) := fun t _ => by
    simpa only [hFa] using hasDerivWithinAt_const t (Ici t₀) a
  -- a solution that reaches the zero `a` stays there
  have hstay : ∀ t₀ ∈ Ici (0 : ℝ), x t₀ = a → ∀ t ∈ Ici t₀, x t = a := fun t₀ ht₀ h t ht =>
    eqOn_Ici_of_isIntegralCurveOn hF (hx.mono (Ici_subset_Ici.2 ht₀)) (hconst t₀) h ht
  have hle : ∀ t ∈ Ici (0 : ℝ), x t ≤ a := by
    intro t ht
    by_contra! hlt
    obtain ⟨t₀, ht₀, hxt₀⟩ := intermediate_value_Icc ht
      (hx.continuousOn.mono Icc_subset_Ici_self) ⟨hxa, hlt.le⟩
    exact hlt.ne' (hstay t₀ ht₀.1 hxt₀ t ht₀.2)
  have hge : ∀ t ∈ Ici (0 : ℝ), x 0 ≤ x t := by
    rcases hxa.eq_or_lt with h | h
    · intro t ht
      rw [hstay 0 le_rfl h t ht, h]
    · exact apply_zero_le_of_pos hx (hpos _ ⟨le_rfl, h⟩)
  have hmem : ∀ t ∈ Ici (0 : ℝ), x t ∈ Icc (x 0) a := fun t ht => ⟨hge t ht, hle t ht⟩
  have hFnonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ F (x t) := fun t ht => by
    rcases (hle t ht).eq_or_lt with h | h
    · rw [h, hFa]
    · exact (hpos _ ⟨hge t ht, h⟩).le
  have hmono : MonotoneOn x (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => F (x t)) (convex_Ici 0)
      hx.continuousOn (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ici] at ht ⊢
      exact (hx t (le_of_lt ht)).mono Ioi_subset_Ici_self
    · rw [interior_Ici] at ht
      exact hFnonneg t (le_of_lt ht)
  -- the monotone extension `t ↦ x (max t 0)` converges to its supremum
  have hg : Monotone fun t => x (max t 0) := fun t₁ t₂ h =>
    hmono (le_max_right _ _) (le_max_right _ _) (max_le_max h le_rfl)
  have hgb : BddAbove (range fun t => x (max t 0)) :=
    ⟨a, by rintro _ ⟨t, rfl⟩; exact hle _ (le_max_right _ _)⟩
  have hgx : (fun t => x (max t 0)) =ᶠ[atTop] x :=
    eventually_atTop.2 ⟨0, fun t ht => by simp only [max_eq_left ht]⟩
  have hlim : Tendsto x atTop (𝓝 (⨆ t, x (max t 0))) := (tendsto_atTop_ciSup hg hgb).congr' hgx
  have hL0 : F (⨆ t, x (max t 0)) = 0 :=
    apply_eq_zero_of_tendsto hx hF.continuous.continuousAt hlim
  have hLa : (⨆ t, x (max t 0)) ≤ a := ciSup_le fun t => hle _ (le_max_right _ _)
  have hxL : x 0 ≤ ⨆ t, x (max t 0) := by
    have := le_ciSup hgb 0
    simpa only [max_self] using this
  have hLeq : (⨆ t, x (max t 0)) = a := by
    by_contra hne
    exact (hpos _ ⟨hxL, lt_of_le_of_ne hLa hne⟩).ne' hL0
  exact ⟨hmono, hmem, hLeq ▸ hlim⟩

/-- **Monotone convergence from above.** Let `F` be locally Lipschitz and `x` a solution of
`x' = F(x)` on `[0, ∞)`. If `F a = 0`, `a ≤ x 0` and `F < 0` on `(a, x 0]`, then `x` is antitone
on `[0, ∞)`, stays in `[a, x 0]` there, and tends to `a`. -/
theorem tendsto_of_forall_mem_Ioc_neg (hF : LocallyLipschitz F)
    (hx : IsIntegralCurveOn x (fun _ => F) (Ici 0)) {a : ℝ} (hax : a ≤ x 0) (hFa : F a = 0)
    (hneg : ∀ y ∈ Ioc a (x 0), F y < 0) :
    AntitoneOn x (Ici 0) ∧ (∀ t ∈ Ici (0 : ℝ), x t ∈ Icc a (x 0)) ∧
      Tendsto x atTop (𝓝 a) := by
  have hG : LocallyLipschitz fun y => -F (-y) :=
    LipschitzWith.id.neg.locallyLipschitz.comp (hF.comp LipschitzWith.id.neg.locallyLipschitz)
  have hnx : IsIntegralCurveOn (fun t => -x t) (fun _ y => -F (-y)) (Ici 0) := fun t ht => by
    have h := (hx t ht).neg
    simp only [neg_neg]
    exact h
  obtain ⟨hm, hb, ht⟩ := tendsto_of_forall_mem_Ico_pos hG hnx (a := -a) (neg_le_neg hax)
    (by simp only [neg_neg, hFa, neg_zero])
    (fun y hy => neg_pos.2 (hneg (-y) ⟨lt_neg_of_lt_neg hy.2, neg_le.1 hy.1⟩))
  refine ⟨fun r hr t ht hrt => neg_le_neg_iff.1 (hm hr ht hrt), fun t ht => ?_, ?_⟩
  · exact ⟨neg_le_neg_iff.1 (hb t ht).2, neg_le_neg_iff.1 (hb t ht).1⟩
  · simpa only [neg_neg] using ht.neg

/-- **Finite-time blow-up above a zero.** Let `c > 0` and `F y ≥ c (y - a)²` for every `y > a`.
Then every solution of `x' = F(x)` on `[0, ∞)` starts at or below `a`. (The proof: for one
starting above `a`, `t ↦ (x t - a)⁻¹ + c t` would be positive and nonincreasing on
`[0, 2 / (c (x 0 - a))]`, which its values at the two ends rule out.) -/
theorem apply_zero_le_of_mul_sq_le {a c : ℝ} (hc : 0 < c)
    (hF : ∀ y, a < y → c * (y - a) ^ 2 ≤ F y) (hx : IsIntegralCurveOn x (fun _ => F) (Ici 0)) :
    x 0 ≤ a := by
  by_contra! h0
  have hd : 0 < x 0 - a := sub_pos.2 h0
  have hge := apply_zero_le_of_pos hx (lt_of_lt_of_le (by positivity) (hF _ h0))
  have hpos : ∀ t ∈ Ici (0 : ℝ), 0 < x t - a := fun t ht => by linarith [hge t ht]
  set T : ℝ := 2 / (c * (x 0 - a)) with hT
  have hT0 : 0 < T := by positivity
  have hanti : AntitoneOn (fun t => (x t - a)⁻¹ + c * t) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t => -F (x t) / (x t - a) ^ 2 + c * 1) (convex_Icc 0 T) ?_ (fun t ht => ?_)
      (fun t ht => ?_)
    · exact ((hx.continuousOn.mono Icc_subset_Ici_self).sub continuousOn_const |>.inv₀
        fun t ht => (hpos t ht.1).ne').add (continuousOn_const.mul continuousOn_id)
    · rw [interior_Icc] at ht ⊢
      have hxt : HasDerivAt x (F (x t)) t := (hx t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)
      exact (((hxt.sub_const a).inv (hpos t ht.1.le).ne').add
        ((hasDerivAt_id t).const_mul c)).hasDerivWithinAt
    · rw [interior_Icc] at ht
      have h1 := hpos t ht.1.le
      have h2 : c ≤ F (x t) / (x t - a) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        exact hF _ (sub_pos.1 h1)
      rw [neg_div, mul_one]
      linarith
  have key := hanti ⟨le_rfl, hT0.le⟩ ⟨hT0.le, le_rfl⟩ hT0.le
  simp only [mul_zero, add_zero] at key
  have hcT : c * T = 2 / (x 0 - a) := by
    rw [hT]
    field_simp
  have hinv : 0 < (x T - a)⁻¹ := inv_pos.2 (hpos T hT0.le)
  have h3 : (x 0 - a)⁻¹ - 2 / (x 0 - a) = -(x 0 - a)⁻¹ := by
    field_simp
    ring
  have h4 : 0 < (x 0 - a)⁻¹ := inv_pos.2 hd
  linarith

/-- Lyapunov stability from a trajectory bound: if every solution that starts in `D` within `r`
of `a` stays at least as close to `a` as it started, then `a` is Lyapunov stable for the
solutions starting in `D`. -/
private lemma isLyapunovStable_of_abs_le {Sol : (ℝ → ℝ) → Prop} {a r : ℝ} {D : Set ℝ}
    (hr : 0 < r)
    (h : ∀ p, Sol p → p 0 ∈ D → |p 0 - a| < r → ∀ t, 0 ≤ t → |p t - a| ≤ |p 0 - a|) :
    IsLyapunovStable Sol a D := fun ε hε =>
  ⟨min ε r, lt_min hε hr, fun p hp hpD hp0 t ht =>
    (h p hp hpD (hp0.trans_le (min_le_right _ _)) t ht).trans_lt
      (hp0.trans_le (min_le_left _ _))⟩

/-- A solution that starts in `(b, a]`, where `F > 0` on `(b, a)` and `F a = 0`, stays at least
as close to `a` as it started and tends to `a`. -/
private lemma abs_sub_le_and_tendsto_of_pos (hF : LocallyLipschitz F)
    (hx : IsIntegralCurveOn x (fun _ => F) (Ici 0)) {a b : ℝ} (hFa : F a = 0)
    (hpos : ∀ y ∈ Ioo b a, 0 < F y) (hx0 : x 0 ∈ Ioc b a) :
    (∀ t, 0 ≤ t → |x t - a| ≤ |x 0 - a|) ∧ Tendsto x atTop (𝓝 a) := by
  obtain ⟨-, hb, hlim⟩ := tendsto_of_forall_mem_Ico_pos hF hx hx0.2 hFa
    (fun y hy => hpos y ⟨hx0.1.trans_le hy.1, hy.2⟩)
  refine ⟨fun t ht => ?_, hlim⟩
  have := hb t ht
  rw [abs_of_nonpos (by linarith [this.2]), abs_of_nonpos (by linarith [hx0.2])]
  linarith [this.1]

/-- A solution that starts in `[a, c)`, where `F < 0` on `(a, c)` and `F a = 0`, stays at least
as close to `a` as it started and tends to `a`. -/
private lemma abs_sub_le_and_tendsto_of_neg (hF : LocallyLipschitz F)
    (hx : IsIntegralCurveOn x (fun _ => F) (Ici 0)) {a c : ℝ} (hFa : F a = 0)
    (hneg : ∀ y ∈ Ioo a c, F y < 0) (hx0 : x 0 ∈ Ico a c) :
    (∀ t, 0 ≤ t → |x t - a| ≤ |x 0 - a|) ∧ Tendsto x atTop (𝓝 a) := by
  obtain ⟨-, hb, hlim⟩ := tendsto_of_forall_mem_Ioc_neg hF hx hx0.1 hFa
    (fun y hy => hneg y ⟨hy.1, hy.2.trans_lt hx0.2⟩)
  refine ⟨fun t ht => ?_, hlim⟩
  have := hb t ht
  rw [abs_of_nonneg (by linarith [this.1]), abs_of_nonneg (by linarith [hx0.1])]
  linarith [this.2]

/-- **Stability from the sign of `F` on both sides of a zero.** Let `F` be locally Lipschitz,
`b < a < c`, `F a = 0`, `F > 0` on `(b, a)` and `F < 0` on `(a, c)`. For the solutions of
`x' = F(x)` on `[0, ∞)`, `a` is Lyapunov stable for the solutions starting in any set `D`, and
attracts every solution starting in `D ∩ (b, c)`. -/
theorem isLyapunovStable_of_pos_of_neg (hF : LocallyLipschitz F) {a b c : ℝ} (hba : b < a)
    (hac : a < c) (hFa : F a = 0) (hpos : ∀ y ∈ Ioo b a, 0 < F y)
    (hneg : ∀ y ∈ Ioo a c, F y < 0) (D : Set ℝ) :
    IsLyapunovStable (fun x => IsIntegralCurveOn x (fun _ => F) (Ici 0)) a D ∧
      IsGloballyAttracting (fun x => IsIntegralCurveOn x (fun _ => F) (Ici 0)) a
        (D ∩ Ioo b c) := by
  have key : ∀ x : ℝ → ℝ, IsIntegralCurveOn x (fun _ => F) (Ici 0) → x 0 ∈ Ioo b c →
      (∀ t, 0 ≤ t → |x t - a| ≤ |x 0 - a|) ∧ Tendsto x atTop (𝓝 a) := by
    intro x hx hx0
    rcases le_total (x 0) a with h | h
    · exact abs_sub_le_and_tendsto_of_pos hF hx hFa hpos ⟨hx0.1, h⟩
    · exact abs_sub_le_and_tendsto_of_neg hF hx hFa hneg ⟨h, hx0.2⟩
  refine ⟨isLyapunovStable_of_abs_le (r := min (a - b) (c - a))
    (lt_min (sub_pos.2 hba) (sub_pos.2 hac)) fun p hp _ hp0 => (key p hp ?_).1,
    fun p hp hp0 => (key p hp hp0.2).2⟩
  rw [abs_sub_lt_iff] at hp0
  constructor <;> linarith [min_le_left (a - b) (c - a), min_le_right (a - b) (c - a)]

/-- **Stability from the sign of `F` below a zero.** Let `F` be locally Lipschitz, `b < a`,
`F a = 0` and `F > 0` on `(b, a)`. For the solutions of `x' = F(x)` on `[0, ∞)`, `a` is Lyapunov
stable for the solutions starting in any set `D ⊆ (-∞, a]`, and attracts every solution starting
in `D ∩ (b, ∞)`. -/
theorem isLyapunovStable_of_pos_of_subset_Iic (hF : LocallyLipschitz F) {a b : ℝ} (hba : b < a)
    (hFa : F a = 0) (hpos : ∀ y ∈ Ioo b a, 0 < F y) {D : Set ℝ} (hD : D ⊆ Iic a) :
    IsLyapunovStable (fun x => IsIntegralCurveOn x (fun _ => F) (Ici 0)) a D ∧
      IsGloballyAttracting (fun x => IsIntegralCurveOn x (fun _ => F) (Ici 0)) a
        (D ∩ Ioi b) := by
  refine ⟨isLyapunovStable_of_abs_le (r := a - b) (sub_pos.2 hba) fun p hp hpD hp0 =>
    (abs_sub_le_and_tendsto_of_pos hF hp hFa hpos ⟨?_, hD hpD⟩).1,
    fun p hp hp0 => (abs_sub_le_and_tendsto_of_pos hF hp hFa hpos ⟨hp0.2, hD hp0.1⟩).2⟩
  rw [abs_sub_lt_iff] at hp0
  linarith [hp0.2]

/-- **Instability from the sign of `F` below a zero.** Let `F` be locally Lipschitz, `b < a`,
`F b = F a = 0` and `F < 0` on `(b, a)`. For the solutions of `x' = F(x)` on `[0, ∞)`, `a` is not
Lyapunov stable for the solutions starting in any set `D ⊇ (b, a)`: solutions starting in `(b, a)`
exist (`exists_forall_hasDerivAt_mem_Icc`) and tend to `b` (`tendsto_of_forall_mem_Ioc_neg`). -/
theorem not_isLyapunovStable_of_neg (hF : LocallyLipschitz F) {a b : ℝ} (hba : b < a)
    (hFa : F a = 0) (hFb : F b = 0) (hneg : ∀ y ∈ Ioo b a, F y < 0) {D : Set ℝ}
    (hD : Ioo b a ⊆ D) :
    ¬ IsLyapunovStable (fun x => IsIntegralCurveOn x (fun _ => F) (Ici 0)) a D := by
  intro hst
  obtain ⟨δ, hδ, h⟩ := hst ((a - b) / 2) (by linarith)
  set y₀ := max (a - δ / 2) ((a + b) / 2) with hy₀_def
  have hy₀ : y₀ ∈ Ioo b a :=
    ⟨lt_max_of_lt_right (by linarith), max_lt (by linarith) (by linarith)⟩
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
    (hF.locallyLipschitzOn (s := Icc b a))
  obtain ⟨x, hx0, -, hx⟩ := exists_forall_hasDerivAt_mem_Icc hba.le hK hFb.ge hFa.le 0
    (Ioo_subset_Icc_self hy₀)
  have hxi : IsIntegralCurveOn x (fun _ => F) (Ici 0) := fun t ht => (hx t ht).hasDerivWithinAt
  obtain ⟨-, -, hlim⟩ := tendsto_of_forall_mem_Ioc_neg hF hxi (a := b)
    (by rw [hx0]; exact hy₀.1.le) hFb (fun y hy => hneg y ⟨hy.1, hy.2.trans_lt (hx0 ▸ hy₀.2)⟩)
  have hclose : |x 0 - a| < δ := by
    rw [hx0, abs_sub_lt_iff]
    constructor <;> linarith [le_max_left (a - δ / 2) ((a + b) / 2), hy₀.2]
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hlim ((a - b) / 2) (by linarith)
  have h1 := h x hxi (hD (hx0 ▸ hy₀)) hclose (max T 0) (le_max_right _ _)
  have h2 := hT (max T 0) (le_max_left _ _)
  rw [Real.dist_eq] at h2
  linarith [(abs_lt.1 h1).1, (abs_lt.1 h2).2]

end MathlibExt.Analysis.ODE
