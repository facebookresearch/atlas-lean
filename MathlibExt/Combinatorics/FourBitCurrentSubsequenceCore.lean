/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Init.Data.List.Sublist
import Mathlib.Tactic

/-!
# Ordered subsequences forced by four-read directionality

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan studies ordered observations along a walk. The deterministic
subsequence constraint for a cyclic bit tape is local.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.FourBitCurrentSubsequenceCore

private def shift (s : Fin 8) (b : Bool) : Fin 8 := ⟨(2*s.val+b.toNat)%8, Nat.mod_lt _ (by decide)⟩
private def current (s : Fin 8) (b : Bool) : ℤ :=
  if b then 0 else if s = 1 then 1 else if s = 2 then -1 else 0

/-- **Four-bit direction count and final three-bit history.**
Encode the three bits before the next input by an integer from zero to seven, oldest
bit first. Each incoming bit completes one four-bit window. Add one for 0010 and
subtract one for 0100. Return the updated history together with the signed sum.
Equal initial and final histories implement the circular boundary convention.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan studies observations in time order on a walk. This
deterministic window count is defined here. -/
def scan (s : Fin 8) : List Bool → Fin 8 × ℤ
  | [] => (s,0)
  | b :: w =>
    let s' : Fin 8 := ⟨(2 * s.val + b.toNat) % 8, Nat.mod_lt _ (by decide)⟩
    let p := scan s' w
    let d : ℤ := if b then 0 else if s = 1 then 1 else if s = 2 then -1 else 0
    (p.1, d + p.2)

private theorem scan_cons (s : Fin 8) (b : Bool) (w : List Bool) :
    scan s (b :: w) = ((scan (shift s b) w).1, current s b + (scan (shift s b) w).2) := rfl

private def bit (j : Fin 6) : Bool := decide (j = 2 ∨ j = 4 ∨ j = 5)

/-- **Successive letters of the periodic tape 001011 from any phase.**
Start at phase $j$ in the six-letter period, numbering from zero. Return the next $n$
letters, increasing the phase modulo six after each letter. Length zero gives the
empty word at every phase.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan considers repeated graph-based sampling. The six-phase target
is defined here. -/
def pattern (j : Fin 6) : ℕ → List Bool
  | 0 => []
  | n+1 => decide (j = 2 ∨ j = 4 ∨ j = 5) :: pattern (j+1) n

private def takeBit (j : Fin 6) (b : Bool) : ℕ := if b = bit j then 1 else 0
private def step (j : Fin 6) (b : Bool) := if b = bit j then j+1 else j

private def greedy (j : Fin 6) : List Bool → Fin 6 × ℕ
  | [] => (j,0)
  | b :: w => let p := greedy (step j b) w; (p.1,takeBit j b+p.2)

private def height : Fin 8 → Fin 6 → ℤ :=
  ![![0,0,6,0,4,3], ![2,0,0,5,0,3], ![0,7,6,0,10,9], ![8,7,0,5,0,0],
    ![0,0,6,0,4,3], ![8,7,0,5,0,9], ![0,7,6,0,4,0], ![8,7,0,5,0,0]]

private def startPhase : Fin 8 → Fin 6 := ![2,3,4,0,2,5,1,0]

private theorem local_cert : ∀ (s : Fin 8) (j : Fin 6) (b : Bool),
    6*current s b - (takeBit j b : ℤ) ≤ height (shift s b) (step j b) - height s j := by decide

private theorem start_high : ∀ (s : Fin 8) (j : Fin 6), height s j ≤ height s (startPhase s) := by
  decide

private theorem bound (w : List Bool) (s : Fin 8) (j : Fin 6) :
    6*(scan s w).2 - ((greedy j w).2 : ℤ) ≤
      height (scan s w).1 (greedy j w).1 - height s j := by
  induction w generalizing s j with
  | nil => simp [scan,greedy]
  | cons b w ih =>
    simp only [scan_cons,greedy,Nat.cast_add]
    linarith only [local_cert s j b, ih (shift s b) (step j b)]

private theorem choose_letters (w : List Bool) (j : Fin 6) (n : ℕ) (h : n ≤ (greedy j w).2) :
    (pattern j n).Sublist w := by
  induction w generalizing j n with
  | nil => simp [greedy] at h; simp [h,pattern]
  | cons b w ih =>
    by_cases e : b = bit j
    · cases n with
      | zero => exact List.nil_sublist _
      | succ n =>
        simp only [greedy,step,takeBit,ite_eq_left e] at h
        change (bit j :: pattern (j+1) n).Sublist (b :: w)
        rw [e]; exact List.Sublist.cons_cons _ (ih (j+1) n (by omega))
    · simp only [greedy,step,takeBit,ite_eq_right e,zero_add] at h
      exact List.Sublist.cons _ (ih j n h)

/-- **An excess of oriented four-bit windows forces an ordered six-bit core.**
Let a finite bit tape close its three-bit history. Write $d$ for its number of 0010
windows minus its number of 0100 windows. Suppose $d≥2$ and the length strictly exceeds
$6d$. By deleting sites without reordering, one can leave $6d$ letters of periodic
001011, beginning at a single phase. The kept letters need not be consecutive.
The proof does not use the length bound; it records the intended regime.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan analyzes observations along walks. This subsequence implication
from a directional count is proved here. -/
theorem extract (w : List Bool) (s : Fin 8) (closed : (scan s w).1 = s)
    (twice : 2 ≤ (scan s w).2) (_interior : 6 * (scan s w).2.toNat < w.length) :
    ∃ j : Fin 6, (pattern j (6 * (scan s w).2.toNat)).Sublist w := by
  let j := startPhase s
  have h := bound w s j; rw [closed] at h
  have best := start_high s (greedy j w).1
  change height s (greedy j w).1 ≤ height s j at best
  refine ⟨j,choose_letters w j _ ?_⟩; omega

end MathlibExt.Combinatorics.FourBitCurrentSubsequenceCore
