/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.SurfaceHalfTurnClasses
public import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The Lefschetz number of a surface half-turn

Compute traces on the homology of the lifted polygon chain complex, rather than assigning
traces from the cell counts. A single handle downstairs gives the torus case; two give the
genus-three model, and adding one handle downstairs adds one exchanged pair upstairs.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace SurfaceHalfTurn

variable (g : ℕ)

private def perm : Equiv.Perm (Mark g) where
  toFun := swapMark g
  invFun := swapMark g
  left_inv := by rintro (b | ⟨k,e,s⟩) <;> simp [swapMark]
  right_inv := by rintro (b | ⟨k,e,s⟩) <;> simp [swapMark]

private lemma fixed_marks : Function.fixedPoints (perm g) = {Sum.inl false, Sum.inl true} := by
  ext i; change swapMark g i = i ↔ i ∈ _
  rcases i with (b | ⟨k,e,s⟩)
  · cases b <;> simp [swapMark]
  · cases s <;> simp [swapMark]

private lemma conj_middle : (middleIso g).conj (induced g 1) = middleAction g := by
  apply LinearMap.ext; intro v; rw [LinearEquiv.conj_apply_apply, middle_action,
    LinearEquiv.apply_symm_apply]

private lemma trace_middle : LinearMap.trace ℤ _ (induced g 1) = 2 := by
  rw [← LinearMap.trace_conj' (induced g 1) (middleIso g), conj_middle]
  let b := Pi.basisFun ℤ (Mark g)
  have hm : middleAction g = ((perm g).permMatrix ℤ).toLin' := by
    apply LinearMap.ext; intro v; exact (Matrix.permMatrix_mulVec (perm g) (v := v)).symm
  rw [hm, LinearMap.trace_eq_matrix_trace ℤ b]
  change Matrix.trace (LinearMap.toMatrix' (Matrix.toLin' _)) = 2
  rw [LinearMap.toMatrix'_toLin', Matrix.trace_permutation, fixed_marks, Set.ncard_pair (by simp)]
  norm_num

private lemma trace_end {n : ℕ} (e : (chains g).homology n ≃ₗ[ℤ] ℤ)
    (h : induced g n = LinearMap.id) : LinearMap.trace ℤ _ (induced g n) = 1 := by
  rw [← LinearMap.trace_conj' (induced g n) e, h]
  have hi : e.conj LinearMap.id = LinearMap.id := LinearMap.ext fun v => e.apply_symm_apply v
  rw [hi, LinearMap.trace_id, Module.finrank_self, Nat.cast_one]

/-- **Homological traces of the free surface half-turn.** The sheet exchange of the
lifted commutator polygon has traces $1,2,1$ on integral cellular homology in degrees
zero, one and two. In the middle degree exactly the crossing and belt coordinates are fixed
and the remaining coordinates occur in exchanged pairs.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.C, Example 2C.4, printed pp. 181–182, for the genus-three
rotation and its extension by handle pairs. The calculation uses the marked polygon complex. -/
theorem traces : LinearMap.trace ℤ _ (induced g 0) = 1 ∧
    LinearMap.trace ℤ _ (induced g 1) = 2 ∧ LinearMap.trace ℤ _ (induced g 2) = 1 :=
  ⟨trace_end g (endIsos g).1 (end_actions g).1, trace_middle g,
    trace_end g (endIsos g).2 (end_actions g).2⟩

def lefschetz : ℤ := LinearMap.trace ℤ _ (induced g 0) - LinearMap.trace ℤ _ (induced g 1) +
  LinearMap.trace ℤ _ (induced g 2)

/-- **A fixed-point-free half-turn with Lefschetz number zero.** Exchanging the lifted
surface polygons has no fixed point and gives alternating trace $1-2+1=0$ on their marked
integral cellular complex. With two handles in the quotient polygon this is the genus-three
calculation; adding further pairs of exchanged handles does not change the answer.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.C, Example 2C.4, printed pp. 181–182. -/
theorem fixedPointFree_lefschetz_zero : (∀ z : Space g, rotation g z ≠ z) ∧ lefschetz g = 0 := by
  refine ⟨fun z => (free_involution g z).2, ?_⟩
  rw [lefschetz, (traces g).1, (traces g).2.1, (traces g).2.2]; decide

lemma first_rank : Module.finrank ℤ ((chains g).homology 1) = 2 + 4 * g := by
  rw [(middleIso g).finrank_eq, Module.finrank_pi]; simp [Mark]; omega

end SurfaceHalfTurn
