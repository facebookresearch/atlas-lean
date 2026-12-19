/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Auditing breakaway risk beyond the observed nested pools -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RiskPoolBreakawayPattern
open Finset

/-- **Per-member variance in a pool that splits independent losses equally.**
The inputs are individual loss variances in a population with common mean loss.
For a nonempty pool, summing independent variances and dividing by squared size
gives the variance borne by each member. A lower charge benefits every member at
the unchanged mean. Zero at the empty set is only an accounting convention.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares separate
and joint value. The equal-sharing risk criterion is specified here. -/
def risk (v : ℕ → ℝ) (S : Finset ℕ) := (∑ i ∈ S, v i) / (S.card : ℝ) ^ 2

/-- **Three neighboring readings price the best breakaway not already measured.**
Suppose the individual variances are positive and strictly increasing through the
finite roster. Read the per-member risk in each initial segment. Write $P_j$ for
$j^2$ times its reading and set $P_0=0$. Consecutive differences recover each
individual variance. For any size $k+1$ strictly below the roster size, exclude the
observed initial segment itself. The smallest risk over *all other* coalitions of
that size is $[P_k+P_{k+2}-P_{k+1}]/(k+1)^2$. It is attained by the first $k$
members together with member $k+1$, using zero-based indices. Thus an unmeasured
coalition of that size strictly prefers to break away exactly when this price lies
below the grand-pool reading. Equality does not count as strict preference.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns coalition
and separate resources. The audit from nested risk readings is obtained here. -/
theorem audit (n : ℕ) (v : ℕ → ℝ) (pos : ∀ i < n, 0 < v i)
    (order : StrictMonoOn v (Set.Iio n)) :
    let R := fun j => risk v (range j); let P := fun j : ℕ => (j : ℝ) ^ 2 * R j
    (∀ j<n, 0<P (j + 1) - P j ∧ v j=P (j + 1) - P j) ∧ ∀ k, k + 1<n →
      let pools := fun S : Finset ℕ => S ⊆ range n ∧ S.card=k + 1 ∧ S≠range (k + 1)
      let T := insert (k + 1) (range k); let V := (P k + P (k + 2) - P (k + 1)) / ((k : ℝ) + 1) ^ 2
      pools T ∧ risk v T=V ∧ IsLeast {x : ℝ | ∃ S, pools S ∧ risk v S=x} V ∧
        ((∃ S, pools S ∧ risk v S<R n) ↔ V<R n) := by
  classical
  intro R P
  have total j : P j=∑ i ∈ range j, v i := by
    by_cases z : j=0
    · subst j; simp [P, R, risk]
    · have nn : (j : ℝ)≠0 := by exact_mod_cast z
      dsimp [P, R, risk]; rw [card_range]; field_simp [nn]
  have inc j : P (j + 1) - P j=v j := by rw [total, total, sum_range_succ]; ring
  have cheapest (S : Finset ℕ) : S ⊆ range n → P S.card≤∑ i ∈ S, v i := by
    induction S using Finset.induction_on_max with
    | empty => simp [total]
    | insert a S maximal ih =>
      intro sub; have na : a ∉ S := fun h => (maximal _ h).false
      have cap := mem_range.mp (sub (mem_insert_self ..))
      have le := card_le_card (show S ⊆ range a from fun i h => mem_range.mpr (maximal i h))
      rw [card_range] at le; have val := order.monotoneOn (le.trans_lt cap) cap le
      have h := ih ((subset_insert ..).trans sub); rw [card_insert_of_notMem na, sum_insert na]
      linarith only [inc S.card, val, h]
  refine ⟨fun i hi => ⟨(inc i).symm ▸ pos i hi, (inc i).symm⟩, ?_⟩
  intro k kn pools T V
  have fresh : k + 1 ∉ range k := by simp
  have good : pools T := by
    refine ⟨insert_subset (mem_range.mpr kn) (range_mono (by omega)), ?_, ?_⟩
    · rw [card_insert_of_notMem fresh, card_range]
    · intro e; have h : k + 1 ∈ range (k + 1) := e ▸ mem_insert_self ..; simp at h
  have exactRisk : risk v T=V := by
    dsimp only [risk]; rw [good.2.1, Nat.cast_add_one]; dsimp [T, V]; rw [sum_insert fresh,← total]
    have z := inc (k + 1); congr 1; linarith only [z]
  have bound S (ok : pools S) : V≤risk v S := by
    obtain ⟨sub, size, notPrefix⟩ := ok; have bad : ¬S ⊆ range (k + 1) := by
      intro small; exact notPrefix (eq_of_subset_of_card_le small (by simp [size]))
    obtain ⟨i, mem, far⟩ := not_subset.mp bad; have cap := mem_range.mp (sub mem)
    have rank : k + 1 ≤ i := le_of_not_gt (by simpa only [mem_range] using far)
    have val := order.monotoneOn kn cap rank
    have pr := cheapest (S.erase i) ((erase_subset ..).trans sub)
    rw [card_erase_of_mem mem, size, Nat.add_sub_cancel] at pr
    have all := sum_erase_add S v mem; have z := inc (k + 1)
    dsimp [V, risk]; rw [size, Nat.cast_add_one]; apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    linarith only [pr, val, all, z]
  refine ⟨good, exactRisk,⟨⟨T, good, exactRisk⟩, fun y ⟨S, h, e⟩ => e ▸ bound S h⟩, ?_, ?_⟩
  · rintro ⟨S, h, lt⟩; exact (bound S h).trans_lt lt
  · intro lt; exact ⟨T, good, exactRisk.trans_lt lt⟩

end MathlibExt.GameTheory.RiskPoolBreakawayPattern
