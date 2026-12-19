/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.IsolatedMatchingDeterminant
import Mathlib.Tactic

/-!
# Signed and tied matching determinants

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §2.1, Algorithm 2.7, p. 16, uses the determinant decision identity.
The low-bit tests, including deletions that leave another matching, are computed here.
-/

open Finset Equiv MathlibExt.IsolatedMatchingDeterminant

namespace MathlibExtTest.IsolatedMatchingDeterminant

/-- **Negative determinant with a surviving alternative.** In the complete two-by-two graph,
the weights on the diagonal are one and zero, while both off-diagonal weights are two. The
diagonal wins with weight one even though the signed determinant is $-14$. Deleting its
upper-left edge gives $-16$, not zero; deleting the upper-right edge gives $2$. The same
bit test at all four edges returns exactly the diagonal.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §2.1, Algorithm 2.7, p. 16, encodes matching terms. The explicit
weights, signed values and recovered edges in this example are verified here. -/
public theorem negative_winner :
    let E := (univ : Finset (Fin 2 × Fin 2))
    let w (e : Fin 2 × Fin 2) : ℕ := if e.1 = e.2 then (if e.1 = 0 then 1 else 0) else 2
    value E w = -14 ∧ value (E.erase (0, 0)) w = -16 ∧ value (E.erase (0, 1)) w = 2 ∧
      recover E w = {(0, 0), (1, 1)} := by
  intro E w
  have iso : Isolated E w (1 : Perm (Fin 2)) := by unfold Isolated; decide +kernel
  rw [recover_eq iso]; refine ⟨?_, ?_, ?_, by decide⟩ <;> rw [value, Matrix.det_fin_two] <;> decide

/-- **Tied minima can cancel completely or carry into the next bit.** Uniform zero weights
on the complete two-by-two graph give two feasible matchings with opposite signs and zero
determinant. On a three-by-three graph consisting of the identity and a cyclic shift, two
zero-weight matchings of the same sign give determinant two, not zero.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §2.1, Algorithm 2.7, p. 16, uses distinct formal edge variables.
These tied integer specializations and their different signed outcomes are computed here. -/
public theorem ties :
    let E := (univ : Finset (Fin 2 × Fin 2))
    let G : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1), (2, 2), (1, 0), (2, 1), (0, 2)}
    (univ.filter fun σ : Perm (Fin 2) ↦ edges σ ⊆ E ∧ cost (fun _ ↦ 0) σ = 0).card = 2 ∧
    value E (fun _ ↦ 0) = 0 ∧
    (univ.filter fun σ : Perm (Fin 3) ↦ edges σ ⊆ G ∧ cost (fun _ ↦ 0) σ = 0).card = 2 ∧
      value G (fun _ ↦ 0) = 2 := by
  intro E G; refine ⟨by decide +kernel, ?_, by decide +kernel, ?_⟩
  · rw [value, Matrix.det_fin_two]; decide
  · rw [value, Matrix.det_fin_three]; decide

end MathlibExtTest.IsolatedMatchingDeterminant
