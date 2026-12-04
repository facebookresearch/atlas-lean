/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Relation.Termination
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Change of variables for homogeneous linear loops

For a real square update matrix `A`, a real guard matrix `B` with as many columns as `A`,
and an invertible real square matrix `P` of the same size as `A`, the substitution `x = P y`
transports termination between the loops with matrices `(A, B)` and `(P⁻¹ A P, B P)`.
Both guards require every component to be strictly positive. In particular, a choice of `P`
that puts `A` in real Jordan form reduces the question to a block-diagonal update; existence
of a real Jordan form is not part of the result. Tiwari's Proposition 1 concerns his Program P2,
whose guard matrix has rational entries; the theorem here generalizes that argument to an
arbitrary real guard matrix.

## References

* Ashish Tiwari, *Termination of Linear Programs*, Computer Aided Verification (CAV 2004),
  Lecture Notes in Computer Science 3114, Springer, 2004, pp. 70–82,
  Section 3, Proposition 1 and the paragraph following its proof.
  <https://www.csl.sri.com/users/tiwari/papers/cav04.pdf>
-/

public section

namespace Cslib.Semantics.LinearLoop

open scoped Matrix

/-- **Change of variables preserves termination of linear loops.** Let `A` be a real
`n × n` matrix, `B` a real `m × n` matrix, and `P` an invertible real `n × n` matrix.
The loop with update `x ↦ A x` and guard `B x > 0` terminates on every input iff the
loop with update `y ↦ P⁻¹ A P y` and guard `B P y > 0` does. More precisely, for every
real vector `y`, the original loop terminates from `P y` iff the transformed loop
terminates from `y`. Thus nonterminating inputs correspond by `P` and `P⁻¹`.

The guards are strict in every row (an empty guard is always true). One step applies the
whole update to the current state if its guard holds. Termination from an input means
there is no infinite sequence of steps from that input (`Relation.SN`).

This generalizes the argument of Ashish Tiwari, *Termination of Linear Programs*, CAV 2004,
Section 3, Proposition 1, from Program P2's rational guard matrix to an arbitrary real one. -/
theorem terminating_iff_change_of_variables {m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (P : (Matrix (Fin n) (Fin n) ℝ)ˣ) :
    let step := fun x x' : Fin n → ℝ => (∀ i, 0 < (B *ᵥ x) i) ∧ x' = A *ᵥ x
    let step' := fun y y' : Fin n → ℝ =>
      (∀ i, 0 < ((B * P.val) *ᵥ y) i) ∧ y' = (P.inv * A * P.val) *ᵥ y
    (Relation.Terminating step ↔ Relation.Terminating step') ∧
      (∀ y, Relation.SN step (P.val *ᵥ y) ↔ Relation.SN step' y) := by
  intro step step'
  let e := (Matrix.toLin'OfInv (Units.inv_mul P) (Units.mul_inv P)).toEquiv
  have hupdate (y : Fin n → ℝ) : P.val *ᵥ ((P.inv * A * P.val) *ᵥ y) = A *ᵥ (P.val *ᵥ y) := by
    rw [Matrix.mulVec_mulVec, ← mul_assoc, ← mul_assoc, P.val_inv, one_mul,
      ← Matrix.mulVec_mulVec]
  -- Accessibility uses the reverse of the source-to-target step relation.
  let iso : Function.swap step' ≃r Function.swap step :=
    { e with
      map_rel_iff' := by
        intro y' y
        change ((∀ i, 0 < (B *ᵥ (P.val *ᵥ y)) i) ∧ e y' = A *ᵥ (P.val *ᵥ y)) ↔
          ((∀ i, 0 < ((B * P.val) *ᵥ y) i) ∧ y' = (P.inv * A * P.val) *ᵥ y)
        rw [Matrix.mulVec_mulVec _ B _, ← hupdate y]
        exact and_congr Iff.rfl e.injective.eq_iff }
  refine ⟨⟨iso.toRelEmbedding.wellFounded, iso.symm.toRelEmbedding.wellFounded⟩, fun y => ?_⟩
  refine ⟨iso.toRelEmbedding.acc y, fun hy => iso.symm.toRelEmbedding.acc (iso y) ?_⟩
  simpa using hy

end Cslib.Semantics.LinearLoop
