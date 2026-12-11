/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Synaptic arithmetic for counter-machine simulation

Cabessa's network stores a finite control state in an additive plastic synapse and each
unbounded counter in a geometric plastic synapse. The state trigger chain uses the absolute
state distance, as in the supplementary implementation: for the two-state transition from
state 1 to state 0, the signed formula in Algorithm 1, line 30, addresses barred cell 7
in a chain of length 3. The absolute-distance formula addresses barred cell 1.
-/

@[expose] public section

namespace STDPCounterMachine

/-- For states `i`, `j` between zero and `m`, with `i ≠ j`, the one-based entry cell of
one of the two state chains is `3 * (m - |j - i|) + 1`. The chain is chosen by direction;
no connection is made for a self-transition. Subtraction in this formula is natural subtraction.
Sources: https://doi.org/10.1371/journal.pone.0223451, Fig. 9 and Algorithm 1, lines 27–31;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `aut_two_counter2net`. -/
def triggerIndex (m i j : ℕ) : ℕ := 3 * (m - Nat.dist i j) + 1

/-- For distinct states `i, j ≤ m`, the corrected entry cell belongs to the chain `1,…,3m`;
the suffix starting there contains exactly `|j - i|` triples of neurons.
Sources: https://doi.org/10.1371/journal.pone.0223451, Fig. 9 and Algorithm 1, lines 27–31;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `aut_two_counter2net`. -/
theorem triggerIndex_spec {m i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) (hne : i ≠ j) :
    1 ≤ triggerIndex m i j ∧ triggerIndex m i j ≤ 3 * m ∧
      3 * m + 1 - triggerIndex m i j = 3 * Nat.dist i j := by
  unfold triggerIndex Nat.dist
  omega

/-- Rule 1 clips the proposed weight to `[lo, hi]`. For successive pre/post activations
`p, q` and `p', q'`, the increment is `η * (⌊q'⌋⌊p⌋ - ⌊q⌋⌊p'⌋)`. In the network
`0 < lo < hi < 1`, `η > 0`, and activations belong to `[0,1]`.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eq. (2) and Fig. 9;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `trigger_pattern_module`. -/
def statePlasticity (lo hi η w p q p' q' : ℚ) : ℚ :=
  max lo (min hi (w + η * ((⌊q'⌋ * ⌊p⌋ - ⌊q⌋ * ⌊p'⌋ : ℤ) : ℚ)))

/-- Rule 2 on two successive pre/post spike pairs `(p,q)` and `(p',q')`, each in `{0,1}²`:
for `d = q' p - q p'`, add half the remaining gap to one if `d = 1`, subtract the gap
with a lower bound of zero if `d = -1`, and otherwise leave the weight unchanged.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eq. (3) and Fig. 11;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `counter_module`. -/
def counterPlasticity (w p q p' q' : ℚ) : ℚ :=
  let d := q' * p - q * p'
  if d = 1 then w + (1 - w) / 2 else if d = -1 then max (w - (1 - w)) 0 else w

/-- A counter containing `c` is encoded by the rational weight `1 - (1/2)^c`.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eq. (3), “Counter module”;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `counter_module`. -/
def counterWeight (c : ℕ) : ℚ := 1 - (1 / 2 : ℚ) ^ c

private theorem counterWeight_zero : counterWeight 0 = 0 := by norm_num [counterWeight]

private theorem counterWeight_succ (c : ℕ) :
    counterWeight (c + 1) = (1 + counterWeight c) / 2 := by
  unfold counterWeight
  rw [pow_succ]
  ring

private theorem weight_bounds (c : ℕ) : 0 ≤ counterWeight c ∧ counterWeight c < 1 := by
  induction c with
  | zero => rw [counterWeight_zero]; norm_num
  | succ c ih => rw [counterWeight_succ]; constructor <;> linarith [ih.1, ih.2]

/-- At any counter value `c`, a presynaptic spike followed by a postsynaptic spike increments
the encoded counter, and the opposite order decrements it with saturation at zero.
Sources: https://doi.org/10.1371/journal.pone.0223451, Eq. (3) and Fig. 11;
https://doi.org/10.1371/journal.pone.0223451.s001, `aut2net.py`, `counter_module`. -/
theorem counterPlasticity_spec (c : ℕ) :
    counterPlasticity (counterWeight c) 1 0 0 1 = counterWeight (c + 1) ∧
      counterPlasticity (counterWeight c) 0 1 1 0 = counterWeight (c - 1) := by
  constructor
  · rw [counterWeight_succ]
    norm_num [counterPlasticity] <;> ring
  · cases c with
    | zero => norm_num [counterPlasticity, counterWeight_zero]
    | succ c =>
      simp only [Nat.add_sub_cancel, counterWeight_succ]
      norm_num [counterPlasticity]
      rw [max_eq_left (by linarith [(weight_bounds c).1])]
      ring

end STDPCounterMachine
