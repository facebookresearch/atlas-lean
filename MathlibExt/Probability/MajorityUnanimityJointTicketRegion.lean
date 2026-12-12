/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-!
# Coupled majority and unanimity counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, majority error reduction, pp. 22–23. Vadhan reduces error using independent
repetitions. The exact joint majority–unanimity region for arbitrary couplings on a finite ticket
pool is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.MajorityUnanimityJointTicketRegion

/-- **A three-voter ticket census realizing specified failure margins.** The pool
size, the three marginal failure counts, and the majority and unanimous failure counts
are fixed. The implicit cells count, in order, no failures, one failure of each named
voter, and the three exactly-two patterns missing the first, second or third voter.
No independence is assumed and no fractional ticket counts are permitted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, majority error reduction, pp. 22–23. Vadhan repeats randomized decisions and takes
their majority. This joint majority and unanimity census is defined here. -/
def realizes (D a b c m t : ℕ) := ∃ z x y w i j k : ℕ,
  z + x + y + w + i + j + k + t = D ∧ x + j + k + t = a ∧
    y + i + k + t = b ∧ w + i + j + t = c ∧ i + j + k + t = m

/-- **Exact joint feasibility of majority and unanimous failures on a finite seed pool.**
For three prescribed integral marginals, the individual excesses of the majority count
over those marginals must fit inside the exactly - two count. The total marginals also
impose a lower bound on the none cell. Together with unanimity not exceeding majority
these are sufficient. Every nonnegative split of the remaining exactly - two slack is
possible and uniquely determines the other cells. No parity or divisibility condition
needs to be added.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, majority error reduction, pp. 22–23. Vadhan analyzes majority error reduction. The
joint integer feasibility region for arbitrary seed couplings is proved here. -/
theorem region (D a b c m t : ℕ) :
    (realizes D a b c m t ↔ t ≤ m ∧ a + b + c ≤ D + m + t ∧
      (m - a) + (m - b) + (m - c) + t ≤ m) ∧
    ∀ i j k : ℕ, i + j + k + t = m →
      ((∃ z x y w : ℕ, z + x + y + w + m = D ∧ x + j + k + t = a ∧
        y + i + k + t = b ∧ w + i + j + t = c) ↔
        a + b + c ≤ D + m + t ∧ m - a ≤ i ∧ m - b ≤ j ∧ m - c ≤ k) ∧
      ∀ z x y w : ℕ, z + x + y + w + m = D → x + j + k + t = a →
        y + i + k + t = b → w + i + j + t = c →
        z = D + m + t - (a + b + c) ∧ x = a + i - m ∧ y = b + j - m ∧ w = c + k - m := by
  have cells i j k (sum : i + j + k + t = m) :
      (∃ z x y w : ℕ, z + x + y + w + m = D ∧ x + j + k + t = a ∧
        y + i + k + t = b ∧ w + i + j + t = c) ↔
        a + b + c ≤ D + m + t ∧ m - a ≤ i ∧ m - b ≤ j ∧ m - c ≤ k := by
    constructor
    · rintro ⟨z,x,y,w,total,A,B,C⟩; omega
    · rintro ⟨h,A,B,C⟩; refine ⟨D + m + t - (a + b + c),a + i - m,b + j - m,c + k - m,?_⟩; omega
  refine ⟨?_,fun i j k sum ↦ ⟨cells i j k sum,by intros; omega⟩⟩; constructor
  · rintro ⟨z,x,y,w,i,j,k,total,A,B,C,sum⟩; omega
  · rintro ⟨_,total,room⟩; let i := m - a; let j := m - b; let k := m - (t + i + j)
    have sum : i + j + k + t = m := by dsimp [i,j,k]; omega
    obtain ⟨z,x,y,w,h,A,B,C⟩ := (cells i j k sum).mpr ⟨total,le_rfl,le_rfl,by dsimp [i,j,k]; omega⟩
    exact ⟨z,x,y,w,i,j,k,by omega,A,B,C,sum⟩

end MathlibExt.Probability.MajorityUnanimityJointTicketRegion
