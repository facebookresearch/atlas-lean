/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Interaction of simultaneous parity-check updates

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.5(3), pp. 161–162. Vadhan asks for an expander-code decoder and suggests parallel
flips. The exact weighted syndrome potential correction here holds without any expansion or
decoding assumption.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.ParallelCheckFlipInteraction
open Finset
variable {I J : Type*} [DecidableEq I] [Fintype J]

/-- **Toggled check status.** The status `failed` is kept when `n` is even and reversed when
`n` is odd. A true status means a failed check. By `status_flip`, this is how the status of a
parity check at a binary word changes when a batch of coordinates, `n` of them incident to the
check, is flipped.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.5(3), pp. 161–162. Problem 5.5 defines binary parity checks. This update rule
describes their syndrome bits after one supplied batch. -/
def afterBatch (failed : Bool) (n : ℕ) := if n%2=0 then failed else !failed

/-- **Failed status of a parity check at a word.** Over `ZMod 2`, the check `j` with incidence
set `C j` fails at the word `r` when the sum of `r` over `C j` is nonzero. -/
def status (C : J → Finset I) (r : I → ZMod 2) (j : J) : Bool := decide (∑ i ∈ C j, r i ≠ 0)

omit [Fintype J] in
/-- **Flipping a batch toggles each check by the parity of its hits.** Adding the indicator of
a finite set `S` of coordinates to the word `r` gives, at every check `j`, the status
`afterBatch (status C r j) (S ∩ C j).card`. -/
theorem status_flip (C : J → Finset I) (r : I → ZMod 2) (S : Finset I) (j : J) :
    status C (fun i ↦ r i + if i ∈ S then 1 else 0) j =
      afterBatch (status C r j) (S ∩ C j).card := by
  unfold status afterBatch
  rw [sum_add_distrib, sum_boole, filter_mem_eq_inter, inter_comm, ← ZMod.natCast_mod]
  generalize ∑ i ∈ C j, r i = v
  rcases Nat.mod_two_eq_zero_or_one (S ∩ C j).card with h | h <;> rw [h] <;> revert v <;> decide

/-- **Actual and isolated gains.** A positive gain means a reduction in weighted failed
check mass. The first component is the change under the toggle rule `afterBatch`; by
`gains_word`, when `f` is the status at a binary word it is the actual change after flipping
the batch. The second adds the isolated single-coordinate gains computed against the old
statuses, even when several flips touch the same check. Negative check weights still satisfy the
identity but are not a penalty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.5(3), pp. 161–162. The source suggests simultaneous changes of suspect symbols.
The split between actual and separately predicted objective gains is local. -/
noncomputable def gains (C : J → Finset I) (f : J → Bool) (w : J → ℝ) (S : Finset I) : ℝ × ℝ :=
  (∑ j,((if f j then w j else 0)-(if afterBatch (f j) (S ∩ C j).card then w j else 0)),
    ∑ i ∈ S,∑ j,if i ∈ C j then (if f j then w j else -w j) else 0)

/-- **The first gain at a word is the actual change.** When the statuses are those of the
parity checks at a binary word `r`, the first component of `gains` is the decrease in weighted
failed checks caused by flipping the coordinates in `S`. -/
theorem gains_word (C : J → Finset I) (r : I → ZMod 2) (w : J → ℝ) (S : Finset I) :
    (gains C (status C r) w S).1 = ∑ j, ((if status C r j then w j else 0) -
      (if status C (fun i ↦ r i + if i ∈ S then 1 else 0) j then w j else 0)) := by
  simp only [gains, status_flip]

/-- **Overlap correction for simultaneous flips.** In a finite family of weighted parity
checks, subtract the actual gain from the sum of predicted individual gains. Each check
contributes twice its signed weight for every complete pair of incident flips. In particular,
with nonnegative weights, only initially failed checks can lower the actual gain relative
to the prediction. If their pair charge is strictly smaller than the predicted gain, the
batch improves the weighted syndrome. The identity requires no expansion and does not by
itself certify recovery of the transmitted word.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.5(3), pp. 161–162. Vadhan asks for contraction of a decoder under expansion. The
signed batch-overlap formula and conservative improvement test here instead concern syndrome
weight. -/
theorem correction (C : J → Finset I) (f : J → Bool) (w : J → ℝ) (S : Finset I) :
    let t := fun j ↦ (S ∩ C j).card; let z := gains C f w S
    z.2-z.1=2*(∑ j,(t j/2:ℕ)*(if f j then w j else -w j)) ∧
      ((∀ j,0 ≤ w j) → 2*(∑ j with f j=true,(t j/2:ℕ)*w j)<z.2 → 0<z.1) := by
  intro t z
  have predict : z.2=∑ j,(t j:ℝ)*(if f j then w j else -w j) := by
    change (∑ i ∈ S,∑ j,if i ∈ C j then (if f j then w j else -w j) else 0)=_
    rw [sum_comm]; apply sum_congr rfl; intro j _
    rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
  have ex : z.2-z.1=2*(∑ j,(t j/2:ℕ)*(if f j then w j else -w j)) := by
    rw [predict,mul_sum]; dsimp only [z,gains]; rw [← sum_sub_distrib]
    apply sum_congr rfl; intro j _
    have dv : (t j:ℝ)=2*((t j/2:ℕ):ℝ)+(t j%2:ℕ) := by
      exact_mod_cast (show t j=2*(t j/2)+t j%2 by omega)
    have parity : t j%2=0 ∨ t j%2=1 := by omega
    change (t j:ℝ)*_ - ((if f j then w j else 0)-(if afterBatch (f j) (t j) then w j else 0))=_
    cases b : f j <;> rcases parity with h|h <;> rw [dv] <;> simp [afterBatch,h] <;> ring
  refine ⟨ex,?_⟩; intro hn h
  have le : (∑ j,(t j/2:ℕ)*(if f j then w j else -w j)) ≤ ∑ j with f j=true,(t j/2:ℕ)*w j := by
    rw [sum_filter]; apply sum_le_sum; intro j _; cases f j
    · simpa using mul_nonneg (Nat.cast_nonneg (t j/2) : (0:ℝ) ≤ (t j/2:ℕ)) (hn j)
    · simp
  linarith

end MathlibExt.Combinatorics.ParallelCheckFlipInteraction
