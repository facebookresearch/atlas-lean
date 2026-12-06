/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.ComputationalBiology.TranspositionWanted
public import CSLibExt.Computability.Decidability.RAMMachines

/-!
# Sorting by adjacent block transpositions: the refined odd-cycle bound

For a permutation of `1, …, n`, keep the two sentinels `0` and `n + 1` fixed. A move may
exchange **any** two adjacent nonempty blocks between the sentinels. If `D = n + 1 - c` for
`c` the number of odd alternating cycles, each full group of 16 units of deficit costs at most
11 moves; the remainder costs at most three quarters of its size, rounded down.

The approximation guarantee compares the number of moves actually returned to the optimum,
not this upper bound to the odd-cycle lower bound. For `321` the latter bounds are 3 and 2.

Source: L. A. G. Silva, L. A. B. Kowada, N. R. Rocco and M. E. M. T. Walter,
*A new 1.375-approximation algorithm for Sorting By Transpositions*, arXiv:2001.11570v9,
Theorems 36, 38 and 39 and Corollary 37; published in Algorithms for Molecular Biology
17 (2022), article 1, <https://doi.org/10.1186/s13015-022-00205-z>.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.TranspositionWanted

open MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions

/-- **Odd-cycle move budget.** For deficit `d`, charge eleven moves for each full group of
sixteen, and three quarters of the remainder rounded down. -/
def oddCycleBudget (d : ℕ) : ℕ :=
  11 * (d / 16) + (3 * (d % 16)) / 4

/-- **Saving over the three-quarters budget.** The saving is exactly one move per full group
of sixteen units of deficit. -/
private theorem oddCycleBudget_add_quotient (d : ℕ) : oddCycleBudget d + d / 16 = 3 * d / 4 := by
  unfold oddCycleBudget
  omega

/-- The odd-cycle move budget is nondecreasing, including across a multiple of sixteen. -/
private theorem oddCycleBudget_monotone : Monotone oddCycleBudget := by
  intro a b hab
  unfold oddCycleBudget
  by_cases hq : a / 16 = b / 16
  · omega
  · have hlt : a / 16 < b / 16 := by omega
    have hr : 3 * (a % 16) / 4 ≤ 11 := by omega
    omega

/-- An even deficit `d ≤ n + 1` costs at most the budget at `n` for even `n`, and at
`n + 1` for odd `n`. -/
private theorem oddCycleBudget_le_size_budget {d n : ℕ} (he : Even d) (hd : d ≤ n + 1) :
    oddCycleBudget d ≤ oddCycleBudget (n + n % 2) := by
  obtain ⟨k, hk⟩ := he
  apply oddCycleBudget_monotone
  omega

/-- **Refined odd-cycle sorting bound.** A framed permutation of `1, …, n` can be sorted
within the odd-cycle budget at `n + 1` minus its number of odd alternating cycles.

Source: Silva, Kowada, Rocco and Walter, arXiv:2001.11570v9, Theorem 36. -/
theorem_wanted feasible_oddCycleBudget (n : ℕ) {p : List ℕ} (hlen : p.length = n + 2)
    (hp : WellFormed (p, 0)) :
    SortingByTranspositionsFeasible (p, oddCycleBudget (n + 1 - oddCycles n p))

/-- **Even-size diameter bound.** Every framed permutation of `2k` interior elements can be
sorted within the odd-cycle budget at `2k`: the even deficit cannot reach `2k + 1`.

Source: Silva, Kowada, Rocco and Walter, arXiv:2001.11570v9, Corollary 37. -/
theorem_wanted feasible_oddCycleBudget_even_size (k : ℕ) {p : List ℕ}
    (hlen : p.length = 2 * k + 2) (hp : WellFormed (p, 0)) :
    SortingByTranspositionsFeasible (p, oddCycleBudget (2 * k))

/-- **Odd-size diameter bound.** Every framed permutation of `2k + 1` interior elements can
be sorted within the odd-cycle budget at `2k + 2`. The odd-cycle count can be zero. This is the
bound that Theorem 36 gives for odd size; the source's Corollary 37 states the budget at
`2k + 1`, which follows from Theorem 36 only when there is at least one odd cycle.

Source: Silva, Kowada, Rocco and Walter, arXiv:2001.11570v9, Theorem 36 and Corollary 37. -/
theorem_wanted feasible_oddCycleBudget_odd_size (k : ℕ) {p : List ℕ}
    (hlen : p.length = (2 * k + 1) + 2) (hp : WellFormed (p, 0)) :
    SortingByTranspositionsFeasible (p, oddCycleBudget (2 * k + 2))

private theorem cycleOf_card_of_pair {n a b : ℕ} {p : List ℕ}
    (ha : a ∈ Finset.Icc 1 (n + 1)) (hb : b ∈ Finset.Icc 1 (n + 1)) (hne : a ≠ b)
    (hab : cycleSucc p a = b) (hba : cycleSucc p b = a) : (cycleOf n p a).card = 2 := by
  classical
  have orbit (t : ℕ) : (cycleSucc p)^[t] a = a ∨ (cycleSucc p)^[t] a = b := by
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih =>
      simp only [Function.iterate_succ_apply']
      rcases ih with h | h
      · exact Or.inr ((congrArg (cycleSucc p) h).trans hab)
      · exact Or.inl ((congrArg (cycleSucc p) h).trans hba)
  have hset : cycleOf n p a = {a, b} := by
    ext j
    simp only [cycleOf, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, t, rfl⟩
      exact orbit t
    · rintro (rfl | rfl)
      · exact ⟨ha, 0, rfl⟩
      · exact ⟨hb, 1, hab⟩
  simp [hset, hne]

/-- **The reverse permutation on three elements has no odd cycle.** On its four black edges
the successor interchanges `1` with `3` and `2` with `4`. -/
private theorem oddCycles_reverse_three : oddCycles 3 [0, 3, 2, 1, 4] = 0 := by
  classical
  unfold oddCycles
  by_contra hn
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨hi, _, hodd⟩ := Finset.mem_filter.mp hi
  have hl := (Finset.mem_Icc.mp hi).1
  have hu := (Finset.mem_Icc.mp hi).2
  have hc : (cycleOf 3 [0, 3, 2, 1, 4] i).card = 2 := by
    have cases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases cases with rfl | rfl | rfl | rfl
    · exact cycleOf_card_of_pair (b := 3) hi (Finset.mem_Icc.mpr (by decide)) (by decide) rfl rfl
    · exact cycleOf_card_of_pair (b := 4) hi (Finset.mem_Icc.mpr (by decide)) (by decide) rfl rfl
    · exact cycleOf_card_of_pair (b := 1) hi (Finset.mem_Icc.mpr (by decide)) (by decide) rfl rfl
    · exact cycleOf_card_of_pair (b := 2) hi (Finset.mem_Icc.mpr (by decide)) (by decide) rfl rfl
  obtain ⟨k, hk⟩ := hodd
  omega

-- The upper/lower ratio is 3/2 on this input, strictly greater than 11/8.
example :
    let d := 4 - oddCycles 3 [0, 3, 2, 1, 4]
    11 * (d / 2) < 8 * oddCycleBudget d := by
  rw [oddCycles_reverse_three]
  decide

-- Cross the first full group, then charge a nonzero remainder after it.
example : oddCycleBudget 14 = 10 ∧ oddCycleBudget 16 = 11 ∧ oddCycleBudget 20 = 14 := by
  decide

-- Two legal moves suffice on the original framed list.
example : SortingByTranspositionsFeasible ([0, 3, 2, 1, 4], 2) := by
  refine ⟨[(1, 2, 3), (1, 3, 4)], by decide, ?_, rfl⟩
  intro o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl <;> decide

open Cslib.Decidability in
/-- **Bounded-time 11/8 approximation by adjacent block transpositions.** In the unit-cost
RAM formulation there are a fixed program and a positive constant `C` such that, on size `n` and
the original framed permutation, the program halts within `C * (n + 1)^6` instruction steps.
Its accumulator gives the number of moves; consecutive triples of registers, starting at register
zero, give their cuts. These moves are legal, sort the input and number at most `11/8` times
the minimum feasible length.

This counts RAM instructions, not bit operations, and specifies the program's input and
output rather than its internal preprocessing. Source: Silva, Kowada, Rocco and Walter,
arXiv:2001.11570, Theorems 38 and 39. -/
theorem_wanted exists_ram_eleven_eighths_sorter :
    ∃ (prog : List RAMInstr) (C : ℕ), 0 < C ∧ ∀ (n : ℕ) (p : List ℕ),
      p.length = n + 2 → WellFormed (p, 0) →
      let s := ramExecN prog (C * (n + 1) ^ 6) (ramInit (n :: p))
      let ops : List (ℕ × ℕ × ℕ) := (List.range s.acc).map fun i =>
        (s.regs (3 * i), s.regs (3 * i + 1), s.regs (3 * i + 2))
      prog.length ≤ s.pc ∧
        (∀ o ∈ ops, 0 < o.1 ∧ o.1 < o.2.1 ∧ o.2.1 < o.2.2 ∧ o.2.2 ≤ p.length - 1) ∧
        ops.foldl (fun l o => transposition l o.1 o.2.1 o.2.2) p = List.range p.length ∧
        ∀ k : ℕ, SortingByTranspositionsFeasible (p, k) → 8 * ops.length ≤ 11 * k

end WantedExt.Biology.ComputationalBiology.TranspositionWanted
