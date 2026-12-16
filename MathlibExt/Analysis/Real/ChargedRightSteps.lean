/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Endpoint comparison from rightward steps with point charges

Keep enough of the budget in reserve to pay for any finite set of future departure
points. At the supremum of the reachable times, each such reserve was already available
at every earlier reachable time. The left limit argument therefore needs no regularity
of the charges and no convergence theorem for their sums.
-/

public section

namespace MathlibExt.Analysis.Real

open Set Filter Topology

/-- Let `f` map a real interval `[a,b]` into a pseudometric space. Suppose the distance
from `f a` minus `φ` is lower semicontinuous from the left at every point of `(a,b]`.
At each `t ∈ [a,b)` and for each `ε > 0`, suppose some `u ∈ (t,b]` has displacement at
most `φ u - φ t + fee t + ε * (u - t)`. If the sum of the charges over every finite
subset of `[a,b)` is at most `B`, the endpoint displacement is at most `φ b - φ a + B`.
The steps need not be arbitrarily short and the charges need not be nonnegative. -/
theorem dist_le_of_charged_right_steps {X : Type*} [PseudoMetricSpace X]
    {a b B : ℝ} (hab : a ≤ b) (f : ℝ → X) (φ fee : ℝ → ℝ)
    (hleft : ∀ t ∈ Ioc a b, LowerSemicontinuousWithinAt
      (fun s => dist (f a) (f s) - φ s) (Icc a t) t)
    (hstep : ∀ t ∈ Ico a b, ∀ ε : ℝ, 0 < ε → ∃ u ∈ Ioc t b,
      dist (f t) (f u) ≤ φ u - φ t + fee t + ε * (u - t))
    (hbudget : ∀ s : Finset ℝ, (↑s : Set ℝ) ⊆ Ico a b → ∑ t ∈ s, fee t ≤ B) :
    dist (f a) (f b) ≤ φ b - φ a + B := by
  let D (t : ℝ) := dist (f a) (f t) - φ t
  have estimate (ε : ℝ) (hε : 0 < ε) : D b ≤ D a + B + ε * (b - a) := by
    let S := {t : ℝ | t ∈ Icc a b ∧ ∀ s : Finset ℝ, (↑s : Set ℝ) ⊆ Ico t b →
      D t + ∑ x ∈ s, fee x ≤ D a + B + ε * (t - a)}
    have ha : a ∈ S := by
      refine ⟨⟨le_rfl, hab⟩, fun s hs => ?_⟩
      simpa using add_le_add_right (hbudget s hs) (D a)
    have hb : b ∈ upperBounds S := fun _ ht => ht.1.2
    let c := sSup S
    have top : ∀ t ∈ S, t ≤ c := fun _ ht => le_csSup ⟨_, hb⟩ ht
    have hac : a ≤ c := top a ha
    have hcb : c ≤ b := csSup_le ⟨_, ha⟩ hb
    have hc : c ∈ S := by
      rcases hac.eq_or_lt with h | h
      · exact h ▸ ha
      refine ⟨⟨hac, hcb⟩, ?_⟩
      intro s hs
      apply le_of_not_gt
      intro hbad
      let M := D a + B + ε * (c - a) - ∑ x ∈ s, fee x
      have hM : M < D c := by unfold M; linarith
      have lower : ∀ᶠ t in 𝓝[Icc a c] c, M < D t := hleft c ⟨h, hcb⟩ M hM
      have sub : S ⊆ Icc a c := fun t ht => ⟨ht.1.1, top t ht⟩
      have ne : (𝓝[S] c).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
        (csSup_mem_closure ⟨_, ha⟩ ⟨_, hb⟩)
      have inside : ∀ᶠ t in 𝓝[S] c, t ∈ S := self_mem_nhdsWithin
      obtain ⟨t, ht, hgt⟩ := (inside.and (lower.filter_mono (nhdsWithin_mono c sub))).exists
      have reserve := ht.2 s (fun x hx => ⟨(top t ht).trans (hs hx).1, (hs hx).2⟩)
      have slope := mul_le_mul_of_nonneg_left (sub_le_sub_right (top t ht) a) hε.le
      unfold M at hgt
      linarith
    have last : c = b := by
      apply hcb.eq_or_lt.resolve_right
      intro hlt
      obtain ⟨u, hu, hmove⟩ := hstep c ⟨hac, hlt⟩ ε hε
      apply hu.1.not_ge
      apply top u
      refine ⟨⟨hac.trans hu.1.le, hu.2⟩, ?_⟩
      intro s hs
      have fresh : c ∉ s := fun hcs => hu.1.not_ge (hs hcs).1
      have sub : (↑(insert c s) : Set ℝ) ⊆ Ico c b := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨le_rfl, hlt⟩
        exact ⟨hu.1.le.trans (hs hx).1, (hs hx).2⟩
      have pay := hc.2 (insert c s) sub
      rw [Finset.sum_insert fresh] at pay
      unfold D at pay ⊢
      linarith [dist_triangle (f a) (f c) (f u)]
    have endpt : b ∈ S := last ▸ hc
    simpa using endpt.2 ∅ (by simp)
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := δ / (b - a + 1)
  have hd : 0 < b - a + 1 := by linarith
  have hp : 0 < ε := div_pos hδ hd
  have almost := estimate ε hp
  have scale : ε * (b - a + 1) = δ := div_mul_cancel₀ _ hd.ne'
  unfold D at almost
  rw [dist_self] at almost
  linarith

end MathlibExt.Analysis.Real
