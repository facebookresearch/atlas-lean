/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MethodOfEqualShares
public import MathlibExt.GameTheory.SocialChoice.ParticipatoryBudgeting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Equal Shares provides extended justified representation

Unit-cost approval committees, with any tie-breaking. The terminal outcome
already provides EJR relative to the target size; adding members preserves it.

Source: Peters and Skowron, <https://arxiv.org/abs/1911.11747v3>, Theorem 8.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.ApprovalCommittee

open scoped BigOperators

variable {V C : Type*} [Fintype V] [DecidableEq C]

/-- Extended justified representation relative to the target size `k`.
A group with enough voters to claim the commonly approved set `T` must have
at least one member with at least `|T|` approved representatives in `W`.
The definition allows short outcomes, without replacing `k` by `|W|`.

Source: Peters and Skowron, <https://arxiv.org/abs/1911.11747v3>, Theorem 8. -/
def ProvidesEJR (A : V → Finset C) (k : ℕ) (W : Finset C) : Prop :=
  ∀ (T : Finset C) (S : Finset V), S.Nonempty →
    (∀ i ∈ S, T ⊆ A i) → T.card * Fintype.card V ≤ k * S.card →
    ∃ i ∈ S, T.card ≤ (A i ∩ W).card

/-- In the unit-cost instance the cohesive-set formulation agrees with the
usual characterization by the number of candidates in the common ballot.

Derived here using the unit-cost bridge of the participatory budgeting API.

Source: Peters, Pierczyński and Skowron, <https://arxiv.org/abs/2008.13276v2>, §3.1.
-/
theorem providesEJR_iff_common [Fintype C] (A : V → Finset C) {k : ℕ} (hk : 0 < k)
    (W : Finset C) : ProvidesEJR A k W ↔
      ∀ (ℓ : ℕ) (S : Finset V), S.Nonempty → ℓ * Fintype.card V ≤ k * S.card →
        ℓ ≤ (S.inf A).card → ∃ i ∈ S, ℓ ≤ (A i ∩ W).card := by
  let I : ParticipatoryBudgeting.PBInstance V C := ⟨fun _ => 1, k, A, fun _ => one_pos,
    by exact_mod_cast hk⟩
  have h := I.unitCost_committeeElection (k := k) (fun _ => rfl) rfl
  rw [← h.2.2.1 W]
  unfold ProvidesEJR ParticipatoryBudgeting.PBInstance.SatisfiesApprovalEJR
  exact ⟨fun hE T S hTS => hE T S ((h.2.1 S T).mp hTS).1
    ((h.2.1 S T).mp hTS).2.1 ((h.2.1 S T).mp hTS).2.2,
    fun hE T S hS ha hq => hE T S ((h.2.1 S T).mpr ⟨hS, ha, hq⟩)⟩

/-- EJR is preserved under enlarging the selected set, with the target size
and voter groups unchanged.

Source: Peters and Skowron, <https://arxiv.org/abs/1911.11747v3>, §2.2, footnote 8. -/
theorem ProvidesEJR.mono {A : V → Finset C} {k : ℕ} {W W' : Finset C}
    (h : ProvidesEJR A k W) (hsub : W ⊆ W') : ProvidesEJR A k W' := by
  intro T S hS hA hq
  obtain ⟨i, hi, hrep⟩ := h T S hS hA hq
  exact ⟨i, hi, hrep.trans (Finset.card_le_card (Finset.inter_subset_inter_left hsub))⟩

private theorem capped_sum_ge {A : V → Finset C} {S : Finset V} {b : V → ℝ}
    {d : C} {r : ℝ} (hb : ∀ i, 0 ≤ b i) (hr : 0 ≤ r)
    (ha : ∀ i ∈ S, d ∈ A i) (hbr : ∀ i ∈ S, r ≤ b i) (hq : 1 ≤ (S.card : ℝ) * r) :
    1 ≤ ∑ i, if d ∈ A i then min (b i) r else 0 := by
  classical
  let f : V → ℝ := fun i => if d ∈ A i then min (b i) r else 0
  have hs : ∑ i ∈ S, f i = (S.card : ℝ) * r := by
    calc
      _ = ∑ _i ∈ S, r := Finset.sum_congr rfl fun i hi => by
        simp only [f, ha i hi, ite_true, min_eq_right (hbr i hi)]
      _ = _ := by simp
  calc
    1 ≤ ∑ i ∈ S, f i := by rw [hs]; exact hq
    _ ≤ ∑ i, f i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro i _ _
      dsimp [f]
      split_ifs
      · exact le_min (hb i) hr
      · exact le_rfl)

private theorem budget_floor {m ℓ : ℕ} {p r : ℝ} (h : m < ℓ) (hr : 0 ≤ r)
    (hp : (ℓ : ℝ) * r = p) : r ≤ p - (m : ℝ) * r := by
  have hcast : (m : ℝ) + 1 ≤ ℓ := by exact_mod_cast h
  nlinarith only [mul_le_mul_of_nonneg_right hcast hr, hp]

/-- If a group that can raise a unit at cap `r` shares an unselected
candidate and still has fewer than `ℓ` representatives per voter, each
member has lost at most `r` per approved selected candidate. Here `ℓ r`
is the initial balance. The claim is on every reachable prefix, not an
assumption that the global cap stays small after a group is represented.

Derived here by induction: the shared alternative remains unselected at
all prefixes and can still meet the capped funding condition at each one.

Source: Peters and Skowron, <https://arxiv.org/abs/1911.11747v3>, proof of Theorem 8. -/
theorem IsMESRun.group_balance_lower {A : V → Finset C} {k ℓ : ℕ} {S : Finset V} {d : C}
    {r : ℝ} (hr : 0 ≤ r) (hp : (ℓ : ℝ) * r = (k : ℝ) / Fintype.card V)
    (hq : 1 ≤ (S.card : ℝ) * r) (ha : ∀ i ∈ S, d ∈ A i)
    {W : Finset C} {b : V → ℝ} (h : IsMESRun A k W b) (hd : d ∉ W)
    (hshort : ∀ i ∈ S, (A i ∩ W).card < ℓ) :
    ∀ i ∈ S, (k : ℝ) / Fintype.card V - ((A i ∩ W).card : ℝ) * r ≤ b i := by
  induction h with
  | initial => simp
  | @step U x c ρ hrun hstep ih =>
    have hsub : U ⊆ insert c U := Finset.subset_insert _ _
    have hshort' (i : V) (hi : i ∈ S) : (A i ∩ U).card < ℓ :=
      (Finset.card_le_card (Finset.inter_subset_inter_left hsub)).trans_lt (hshort i hi)
    have hx := ih (fun hh => hd (hsub hh)) hshort'
    have hxr (i : V) (hi : i ∈ S) : r ≤ x i :=
      (budget_floor (hshort' i hi) hr hp).trans (hx i hi)
    have hρ := hstep.price_le_of_capped_sum_ge hrun.balance_nonneg
      (fun hh => hd (hsub hh)) hr (capped_sum_ge hrun.balance_nonneg hr ha hxr hq)
    intro i hi
    change _ ≤ x i - (if c ∈ A i then min (x i) ρ else 0)
    by_cases hci : c ∈ A i
    · have heq : A i ∩ insert c U = insert c (A i ∩ U) := by
        ext j
        by_cases hj : j = c
        · subst j
          simp [hci]
        · simp [hj]
      rw [heq, Finset.card_insert_of_notMem (fun hc => hstep.1 (Finset.mem_inter.mp hc).2),
        Nat.cast_add, Nat.cast_one, ite_eq_left hci]
      have hpay : min (x i) ρ ≤ r := (min_le_right _ _).trans hρ
      linarith only [hx i hi, hpay]
    · have heq : A i ∩ insert c U = A i ∩ U := by
        ext j
        by_cases hj : j = c
        · subst j
          simp [hci]
        · simp [hj]
      rw [heq, ite_eq_right hci, sub_zero]
      exact hx i hi

/-- Every terminal, not-yet-completed Equal Shares outcome provides full
EJR in the approval committee model, including the equality case in the
cohesiveness quota and every choice among tied affordable candidates.

Source: Peters and Skowron, <https://arxiv.org/abs/1911.11747v3>, Theorem 8. -/
theorem IsMESOutput.providesEJR [Nonempty V] {A : V → Finset C} {k : ℕ} {W : Finset C}
    (h : IsMESOutput A k W) : ProvidesEJR A k W := by
  classical
  obtain ⟨b, hrun, hstop⟩ := h
  intro T S hS hA hq
  by_contra! hshort
  obtain ⟨i, hi⟩ := hS
  have hns : ¬ T ⊆ W := by
    intro ht
    exact (hshort i hi).not_ge (Finset.card_le_card (Finset.subset_inter (hA i hi) ht))
  obtain ⟨d, hdT, hdW⟩ := Finset.not_subset.mp hns
  have hT : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr ⟨d, hdT⟩
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  let r : ℝ := ((k : ℝ) / Fintype.card V) / T.card
  have hr : 0 ≤ r := by positivity
  have hp : (T.card : ℝ) * r = (k : ℝ) / Fintype.card V := by
    dsimp only [r]
    exact mul_div_cancel₀ _ hT.ne'
  have hq' : 1 ≤ (S.card : ℝ) * r := by
    have hc : (T.card : ℝ) * (Fintype.card V : ℝ) ≤ (k : ℝ) * S.card := by exact_mod_cast hq
    dsimp only [r]
    rw [div_div, ← mul_div_assoc, le_div_iff₀ (mul_pos hn hT), one_mul]
    nlinarith only [hc]
  have hdA (j : V) (hj : j ∈ S) := hA j hj hdT
  have hb := hrun.group_balance_lower hr hp hq' hdA hdW hshort
  have hf (j : V) (hj : j ∈ S) : r ≤ b j := (budget_floor (hshort j hj) hr hp).trans (hb j hj)
  have ha := (exists_mesPrice_le A b hrun.balance_nonneg d hr
    (capped_sum_ge hrun.balance_nonneg hr hdA hf hq')).1
  exact hstop d hdW ha

end MathlibExt.GameTheory.SocialChoice.ApprovalCommittee
