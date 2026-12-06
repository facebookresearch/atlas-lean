/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.MeteredParkingFunctions
import all MathlibExt.Combinatorics.Enumerative.OneMeteredParkingFunctions
import all MathlibExt.Combinatorics.Enumerative.OneMeteredLuckyLaces

/-!
# A lace characterization of one-metered parking

A car fails precisely when it tries to continue a lace from the last spot. Appending a car
therefore preserves successful parking exactly when the last spot stays out of all lace tails.
-/

namespace MetaMathlibExt

open meteredParkingCount_one_binet
  (lastSpot nextSpot meteredOutcome_one_append nextSpot_eq_none_iff)

-- Appending a preference either starts a new lace, or creates exactly one new tail entry.
private theorem tailCriterion_step (cs : List (List ℕ)) (z a : ℕ) :
    (∀ c ∈ laceStep cs a, z ∉ c.tail) ↔
      (∀ c ∈ cs, z ∉ c.tail) ∧ ¬ (cs.getLast?.bind laceTarget = some a ∧ a = z) := by
  rcases cs.eq_nil_or_concat with rfl | ⟨bs, c, rfl⟩
  · simp [laceStep]
  · have step : laceStep (bs ++ [c]) a =
        if laceTarget c = some a then bs ++ [c ++ [a]] else (bs ++ [c]) ++ [[a]] := by
      rcases c with _ | ⟨p, _ | ⟨q, qs⟩⟩ <;> simp [laceStep, laceTarget, eq_comm]
    rw [List.concat_eq_append, step]
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.bind_some]
    split_ifs with hc
    · have hne : c ≠ [] := fun e => by simp [e, laceTarget] at hc
      cases c with
      | nil => contradiction
      | cons v vs =>
        simp only [List.forall_mem_append, List.forall_mem_singleton]
        simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_singleton,
          not_or, hc, true_and]
        constructor
        · rintro ⟨hb, hz, hza⟩
          exact ⟨⟨hb, hz⟩, Ne.symm hza⟩
        · rintro ⟨⟨hb, hz⟩, haz⟩
          exact ⟨hb, hz, Ne.symm haz⟩
    · simp only [List.forall_mem_append, List.forall_mem_singleton, List.tail_cons,
        List.not_mem_nil, not_false_eq_true, and_true, hc, false_and]

private theorem noFailure_iff_lastSpot_not_in_tails (n : ℕ) (l : List ℕ)
    (hl : ∀ a ∈ l, a < n) :
    (∀ o ∈ meteredOutcome 1 n l, o ≠ none) ↔ ∀ c ∈ laceDecomposition l, n - 1 ∉ c.tail := by
  induction l using List.reverseRecOn with
  | nil => simp [meteredOutcome, laceDecomposition]
  | append_singleton l a ih =>
    have ha := hl a (by simp)
    have hprev : ∀ b ∈ l, b < n := fun b hb => hl b (by simp [hb])
    have htarget : lastSpot n l = some a ↔
        (laceDecomposition l).getLast?.bind laceTarget = some a := by
      rw [(luckyFlags_eq_laceFlags l hprev).2.2]
      simp [ha]
    have htop : a + 1 = n ↔ a = n - 1 := by omega
    have hstep : laceDecomposition (l ++ [a]) = laceStep (laceDecomposition l) a := by
      simp [laceDecomposition, List.foldl_append]
    rw [hstep, tailCriterion_step, meteredOutcome_one_append]
    simp only [List.forall_mem_append, List.forall_mem_singleton, ih hprev, ne_eq,
      nextSpot_eq_none_iff ha, htarget, htop]

-- The list criterion only needs bounded preferences; retain both source hypotheses.
set_option linter.unusedVariables false in
/-- **One-metered parking functions and laces.** Let $0 < m \le n$ and
$f : \{0, \dots, m-1\} \to \{0, \dots, n-1\}$. Then $f$ is a $1$-metered parking function if and
only if, in the lace decomposition of $(f(0), \dots, f(m-1))$, the last spot $n - 1$ occurs in
no lace other than as its first entry.

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, Theorem 1 (`integers-2025-A73-thm-1`). -/
public theorem isMeteredParkingFunction_one_iff_lace {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (f : Fin m → Fin n) :
    IsMeteredParkingFunction 1 f ↔
      ∀ c ∈ laceDecomposition (List.ofFn fun i => (f i : ℕ)), n - 1 ∉ c.tail := by
  exact noFailure_iff_lastSpot_not_in_tails n _ (by simp [List.mem_ofFn])

end MetaMathlibExt
