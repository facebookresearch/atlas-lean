/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.KnapsackProfitDP
public import CSLibExt.Algorithms.Lean.Approximation.KnapsackScaling
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Size

@[expose] public section

/-!
# Tests for the profit-indexed knapsack dynamic program

The tests run the word-RAM implementation `ProfitDP.solve` on small instances and check the
returned witness, not only the value: the instance `(3, 5), (2, 3), (2, 3)` at capacities `4` and
`3`, unattainable profits between reachable ones, identical items at different indices, a
zero-weight item at capacity zero, a zero-profit item, and the empty input. They check the
recurrence `minWeight` cell by cell and the agreement with the capacity-indexed `Knapsack.solve`.

Runtime tests evaluate the arrays of an actual run: the computed table row by row, the result of
the scan of the last row, the state of the reconstruction at every row, and the cost of emitting
the output. Instruction counts are compared with the bound of `solve_time_le`, which does not
depend on the capacity, whereas the actual counts do. The operand bounds of
`solveCore_run_bounds` are instantiated on an item whose value is much larger than its weight,
its profit and the capacity, and on an item with weight and value `0`, where the run uses more
words in total than `wordBound`, so the bound covers separately indexed arrays but not a flat
address space.
-/

namespace CSLibExtTest.Algorithms.Lean.DynamicProgramming.KnapsackProfitDP

open Cslib.Algorithms.Lean.TimeM
open Cslib.Algorithms.Lean.TimeM.Knapsack
open Cslib.Algorithms.Lean.TimeM.Knapsack.ProfitDP (minWeight minWeight_sound solve_time_le
  solve_value_eq_knapsack_solve solveCore solveCore_correct solveCore_run_bounds RunWithin
  wordBound itemValue profitTotal loadItems buildTable scan reconFrom recon zeros sumArr)

/-! ### Witnesses -/

/-- The instance `(3, 5), (2, 3), (2, 3)` as (weight, value) pairs. -/
def three : List Item := [⟨3, 5⟩, ⟨2, 3⟩, ⟨2, 3⟩]

/-- At capacity `4` the optimum `6` takes the two light items, indices `1` and `2`. -/
example : (ProfitDP.solve three 4).ret.chosen.image Fin.val = ({1, 2} : Finset ℕ) := by
  decide +kernel

example : (ProfitDP.solve three 4).ret.value = 6 := by decide +kernel

/-- The capacity-indexed program reports the same optimum. -/
example : (Knapsack.solve three 4).ret.value = 6 := by decide +kernel

example : (ProfitDP.solve three 4).ret.value = (Knapsack.solve three 4).ret.value :=
  solve_value_eq_knapsack_solve three 4

/-- At capacity `3` the heavy item alone is better than one light item. -/
example : (ProfitDP.solve three 3).ret.chosen.image Fin.val = ({0} : Finset ℕ) := by
  decide +kernel

/-- **A witness, not only a value.** The returned set is feasible and the reported value is its
true value. -/
example : Feasible three 4 (ProfitDP.solve three 4).ret.chosen :=
  (ProfitDP.solve_correct three 4).1

example : totalWeight three (ProfitDP.solve three 4).ret.chosen = 4 := by decide +kernel

example : (ProfitDP.solve three 4).ret.value =
    totalValue three (ProfitDP.solve three 4).ret.chosen :=
  (ProfitDP.solve_correct three 4).2.1

/-- No feasible set of `three` at capacity `4` has value more than `6`. -/
example (T : Finset (Fin three.length)) (hT : Feasible three 4 T) : totalValue three T ≤ 6 :=
  (ProfitDP.solve_correct three 4).2.2 T hT

/-- The reported value never exceeds the optimum `optVal` of `KnapsackScaling`. -/
theorem solve_value_le_optVal (items : List Item) (W : Nat) :
    (ProfitDP.solve items W).ret.value ≤
      optVal (fun i => (items.get i).weight) (fun i => (items.get i).value) W := by
  obtain ⟨h1, h2, -⟩ := ProfitDP.solve_correct items W
  rw [h2]
  exact le_optVal _ _ W h1

/-! ### Reachable and unreachable profits -/

/-- Last row of `three`: profit `5` is reached only by item `0`, of weight `3`, and profit `6`
only by items `1` and `2`, of weight `4`; the full profit `11` needs all three items. -/
example : minWeight (itemValue three) three 3 5 = some 3 := by decide +kernel

example : minWeight (itemValue three) three 3 6 = some 4 := by decide +kernel

example : minWeight (itemValue three) three 3 11 = some 7 := by decide +kernel

/-- Items with values `2` and `5`: profits `0, 2, 5, 7` are reachable, profit `3` between them
is not. -/
def gap : List Item := [⟨1, 2⟩, ⟨4, 5⟩]

example : minWeight (itemValue gap) gap 2 0 = some 0 := by decide +kernel
example : minWeight (itemValue gap) gap 2 2 = some 1 := by decide +kernel
example : minWeight (itemValue gap) gap 2 3 = none := by decide +kernel
example : minWeight (itemValue gap) gap 2 5 = some 4 := by decide +kernel
example : minWeight (itemValue gap) gap 2 7 = some 5 := by decide +kernel

/-- Profit `6` is unreachable too, so with capacity `4` the best reachable profit is `5`. -/
example : (ProfitDP.solve gap 4).ret.chosen.image Fin.val = ({1} : Finset ℕ) := by
  decide +kernel

/-- An unreachable profit is unreachable in every row, by `minWeight_sound`. -/
example (k : Nat) (hk : k ≤ gap.length) : ∀ w, minWeight (itemValue gap) gap k 3 ≠ some w := by
  intro w hw
  obtain ⟨S, -, hS, -⟩ := minWeight_sound (itemValue gap) gap k hk 3 w hw
  revert S
  decide +kernel

/-- Items `(1, 2)` and `(1, 3)`. -/
def twoItems : List Item := [⟨1, 2⟩, ⟨1, 3⟩]

/-- **Unreachable profits between reachable ones.** The last row of the profit table for
`twoItems`: profits `0, 2, 3, 5` are reachable with minimum weights `0, 1, 1, 2`; profits `1` and
`4` are not. -/
theorem lastRow_unreachable_between_reachable :
    (List.range 6).map (minWeight (itemValue twoItems) twoItems 2) =
      [some 0, none, some 1, some 1, none, some 2] := by
  decide +kernel

/-- At capacity `5` both items are taken, for value `5`. -/
theorem solve_takes_both_when_both_fit :
    (ProfitDP.solve twoItems 5).ret.chosen.image Fin.val = ({0, 1} : Finset ℕ) ∧
      (ProfitDP.solve twoItems 5).ret.value = 5 := by
  decide +kernel

/-! ### Identical items, zero weights and zero profits -/

/-- Two items `(2, 3)` at different positions. -/
def twoCopies : List Item := [⟨2, 3⟩, ⟨2, 3⟩]

/-- **Identical items are distinct positions.** With capacity `2` only one copy fits: the answer
is `3`, one index. -/
theorem solve_one_copy_when_one_fits :
    (ProfitDP.solve twoCopies 2).ret.value = 3 ∧
      (ProfitDP.solve twoCopies 2).ret.chosen.card = 1 := by
  decide +kernel

/-- Two items `(3, 5)`: at capacity `6` both are taken. -/
def twins : List Item := [⟨3, 5⟩, ⟨3, 5⟩]

example : (ProfitDP.solve twins 6).ret.chosen.image Fin.val = ({0, 1} : Finset ℕ) := by
  decide +kernel
example : (ProfitDP.solve twins 6).ret.value = 10 := by decide +kernel

/-- At capacity `3` only one copy fits; on the tie the later copy is skipped. -/
example : (ProfitDP.solve twins 3).ret.chosen.image Fin.val = ({0} : Finset ℕ) := by
  decide +kernel

/-- An item is never used twice: profit `10` needs both copies, profit `15` is unreachable. -/
example : minWeight (itemValue twins) twins 2 10 = some 6 := by decide +kernel
example : minWeight (itemValue twins) twins 2 15 = none := by decide +kernel

/-- Capacity zero with a zero-weight item: only that item can be taken. -/
def zeroWeight : List Item := [⟨0, 4⟩, ⟨1, 7⟩]

example : (ProfitDP.solve zeroWeight 0).ret.chosen.image Fin.val = ({0} : Finset ℕ) := by
  decide +kernel
example : (ProfitDP.solve zeroWeight 0).ret.value = 4 := by decide +kernel

/-- The empty input returns the empty set with value `0`. -/
example : (ProfitDP.solve [] 5).ret.value = 0 := by decide +kernel

/-- A zero-profit item is skipped, since taking it never lowers the weight. -/
example : (ProfitDP.solve [⟨1, 0⟩, ⟨1, 3⟩] 2).ret.chosen.image Fin.val = ({1} : Finset ℕ) := by
  decide +kernel

/-! ### The arrays of a run -/

/-- The table that `buildTable` computes for `three` with the values as profits (`P = 11`), row
by row: row `j` lists the least weight of a selection of the first `j` items for each profit
`0, …, 11`. -/
theorem buildTable_three :
    (buildTable #[3, 2, 2] #[5, 3, 3] 11 3).ret =
      #[#[some 0, none, none, none, none, none, none, none, none, none, none, none],
        #[some 0, none, none, none, none, some 3, none, none, none, none, none, none],
        #[some 0, none, none, some 2, none, some 3, none, none, some 5, none, none, none],
        #[some 0, none, none, some 2, none, some 3, some 4, none, some 5, none, none, some 7]] := by
  decide +kernel

/-- The scan of the last row at capacity `4` returns profit `6`. -/
theorem scan_three :
    (scan ((buildTable #[3, 2, 2] #[5, 3, 3] 11 3).ret[3]?.getD #[]) 4 11).ret = 6 := by
  decide +kernel

/-- The state of the reconstruction from row `3` at profit `6`, at rows `3, 2, 1, 0`: the profit
index, the witness vector and the running value. Row `3` selects item `2`, row `2` selects
item `1`, and rows `1` and `0` keep the state. -/
theorem reconFrom_three :
    (List.range 4).reverse.map (fun j => reconFrom #[5, 3, 3] #[5, 3, 3]
        (buildTable #[3, 2, 2] #[5, 3, 3] 11 3).ret j 3 6 (zeros 3).ret 0) =
      [(6, #[false, false, false], 0), (3, #[false, false, true], 3),
        (0, #[false, true, true], 6), (0, #[false, true, true], 6)] := by
  decide +kernel

/-- The reconstruction ends with the witness vector of items `1` and `2` and value `6`. -/
theorem recon_three :
    (recon #[5, 3, 3] #[5, 3, 3] (buildTable #[3, 2, 2] #[5, 3, 3] 11 3).ret 3 6
      (zeros 3).ret 0).ret = (#[false, true, true], 6) := by
  decide +kernel

/-! ### Instruction counts -/

/-- The loading pass costs five instructions per item. -/
example : (loadItems #[] #[] three).time = 15 := by decide +kernel

/-- At capacity `4` the run takes `453` instructions, within the bound
`14 · 4 · 12 + 28 · 3 + 6 = 762` of `solve_time_le`. -/
example : (ProfitDP.solve three 4).time = 453 := by decide +kernel

example : (ProfitDP.solve three 4).time ≤ 762 := by
  have h := solve_time_le three 4
  have hP : profitTotal (itemValue three) three.length = 11 := by decide +kernel
  rw [hP] at h
  exact h

/-- At capacity `2 ^ 20` the run takes `459` instructions (all three items are reconstructed and
emitted), and at capacity `0` it takes `441`: the actual count depends on the capacity, and the
bound `762` does not. -/
example : (ProfitDP.solve three (2 ^ 20)).time = 459 := by decide +kernel

example : (ProfitDP.solve three 0).time = 441 := by decide +kernel

example : (ProfitDP.solve three (2 ^ 20)).time ≤ 762 := by
  have h := solve_time_le three (2 ^ 20)
  have hP : profitTotal (itemValue three) three.length = 11 := by decide +kernel
  rw [hP] at h
  exact h

/-- The capacity-indexed table costs $n(W + 1) + n$, which grows with the capacity. -/
example : (Knapsack.solve three (2 ^ 20)).time = 3 * (2 ^ 20 + 1) + 3 := by
  rw [Knapsack.solve_time]
  rfl

/-- **Emitting the output is charged.** Emitting the selected indices of a witness vector of
length `100` costs two instructions per position and one more per selected index: `300` when all
`100` are selected, `200` when none is. -/
example : (ProfitDP.emit (m := 100) (Array.replicate 100 true) 100 le_rfl).time = 300 := by
  decide +kernel

example : (ProfitDP.emit (m := 100) (Array.replicate 100 false) 100 le_rfl).time = 200 := by
  decide +kernel

example : (ProfitDP.emit (m := 100) (Array.replicate 100 true) 100 le_rfl).ret.1.card = 100 := by
  decide +kernel

/-! ### Profit arrays and operand bounds -/

/-- With profits `1, 2, 2` instead of the values `5, 3, 3`, `solveCore` maximizes the profit:
both light items (profit `4`), whose true value `6` is reported. -/
example : (solveCore three #[3, 2, 2] #[1, 2, 2] #[5, 3, 3] 4 rfl).ret.chosen.image Fin.val =
    ({1, 2} : Finset ℕ) := by
  decide +kernel

example : (solveCore three #[3, 2, 2] #[1, 2, 2] #[5, 3, 3] 4 rfl).ret.value = 6 := by
  decide +kernel

/-- **A value larger than the weights, profits and capacity.** One item of weight `0` and value
`1024` with profit `1` at capacity `0`: the reported value `1024` exceeds `2 ^ s` for the bit
length `s = 1` of the largest weight sum, profit sum or capacity. -/
def bigValue : List Item := [⟨0, 1024⟩]

example : (solveCore bigValue #[0] #[1] #[1024] 0 rfl).ret.value = 1024 := by decide +kernel

example :
    2 ^ Nat.size (max (max 0 1) 0) < (solveCore bigValue #[0] #[1] #[1024] 0 rfl).ret.value := by
  decide +kernel

/-- `wordBound` covers it: `(1 + 1) · (1 + 1) + 0 + 1024 + 0 = 1028`, and the run is within
that bound. -/
example : wordBound (fun i => (#[1] : Array Nat)[i]?.getD 0) bigValue 0 = 1028 := by
  decide +kernel

example : RunWithin #[0] #[1] #[1024] 0 1028 :=
  solveCore_run_bounds bigValue #[0] #[1] #[1024] 0 rfl
    (fun k => by rcases k with _ | k <;> rfl) (fun k => by rcases k with _ | k <;> rfl)

/-- The final value of that run is within the bound. -/
example : (recon #[1] #[1024] (buildTable #[0] #[1] 1 1).ret 1
    (scan ((buildTable #[0] #[1] 1 1).ret[1]?.getD #[]) 0 1).ret (zeros 1).ret 0).ret.2 = 1024 := by
  decide +kernel

/-- One item of weight `0` and value `0`. -/
def zeroItem : List Item := [⟨0, 0⟩]

/-- **Separately indexed arrays, not a flat address space.** For one item of weight `0` and value
`0` with profit `0` at capacity `0`, `wordBound` is `(1 + 1)(0 + 1) = 2`. The run keeps three
input words, two table rows of one cell each and a one-word witness vector: eight words with the
two row descriptors, more than the four that `⌈log₂ 3⌉ = 2`-bit addresses reach. Every index into
each array is at most `1`, and the run is within the bound `2`. -/
example : wordBound (fun i => (#[0] : Array Nat)[i]?.getD 0) zeroItem 0 = 2 := by
  decide +kernel

theorem buildTable_zeroItem : (buildTable #[0] #[0] 0 1).ret = #[#[some 0], #[some 0]] := by
  decide +kernel

example : 3 * 1 + 2 + 2 + 1 = 8 ∧ 2 ^ Nat.size 2 < 8 := by decide +kernel

example : RunWithin #[0] #[0] #[0] 0 2 :=
  solveCore_run_bounds zeroItem #[0] #[0] #[0] 0 rfl
    (fun k => by rcases k with _ | k <;> rfl) (fun k => by rcases k with _ | k <;> rfl)

/-- The scan result and the reconstruction of that run: profit `0`, an all-false witness vector
and value `0`. -/
example : (scan ((buildTable #[0] #[0] 0 1).ret[1]?.getD #[]) 0 0).ret = 0 ∧
    (recon #[0] #[0] (buildTable #[0] #[0] 0 1).ret 1 0 (zeros 1).ret 0).ret = (#[false], 0) := by
  decide +kernel

end CSLibExtTest.Algorithms.Lean.DynamicProgramming.KnapsackProfitDP
