/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Domains.Physics.Mechanics.HomogeneousRigidMotions

/-!
# Linear blend skinning and the collapse of blended rotations

Skeletal skinning deforms a mesh surface from the rigid motions of an underlying skeleton.
Linear blend skinning averages the joint matrices. The equal-weight blend of the identity
and a half-turn about the x-axis maps each point (x, y, z) to (x, 0, 0).
-/

open scoped Matrix BigOperators

namespace WantedExt.ComputerScience

/-- Blended skinning matrix for linear blend skinning: the weighted sum
`∑ i, w i • C i` of the influencing joint homogeneous matrices. -/
public def linearBlendSkinningMatrix (n : ℕ)
    (C : Fin n → Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℝ)
    (w : Fin n → ℝ) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℝ :=
  ∑ i, w i • C i

/-- **Linear blend skinning and the collapse of blended rotations.** Joints have rigid
transformations in `SE(3)` in homogeneous coordinates; a rest-pose vertex influenced by
joints with weights deforms by `v' = ∑ i, w i • C i *ᵥ v = (∑ i, w i • C i) *ᵥ v`.
With `∑ i, w i = 1`, the blended `4 × 4` matrix has last row `(0, 0, 0, 1)`, so it is
affine, but its `3 × 3` linear part need not lie in `SO(3)` and can become rank
deficient. In the two-joint twist with `C₁ = I`, `C₂` the rotation by `π` about the
`x`-axis, and weights `1/2, 1/2`, the linear part is `diag(1, 0, 0)`: every point
`(x, y, z)` maps to `(x, 0, 0)`, collapsing a cross-section orthogonal to the bone axis
to a single point on that axis. Finiteness is via `Fin n` (the `∑ w = 1` hypothesis
excludes the empty case). The last-row conclusion assumes only homogeneous last rows and
weights summing to one; the two-joint example uses rigid rotations. Joint selection,
rest-pose binding, and weights are modeling inputs; no claim is made about visual quality
or mesh rendering.

Sources: L. Kavan, S. Collins, J. Žára and C. O'Sullivan, "Geometric skinning with
approximate dual quaternion blending", _ACM Transactions on Graphics_ 27(4), Article 105,
2008, <https://doi.org/10.1145/1409625.1409627>, Section 2.2, Equations (1)–(2) and
Figure 4; L. Kavan, _Real-time Skeletal Animation_, Doctoral Thesis, Czech Technical
University in Prague, 2007, Sections 1.5.1, 2.2.1 and Chapter 3 (p. 32); N.
Magnenat-Thalmann, R. Laperrière and D. Thalmann, "Joint-dependent local deformations for
hand animation and object grasping", _Proceedings of Graphics Interface '88_, pp. 26–33,
1988, <https://doi.org/10.20380/GI1988.04>, as cited therein. -/
public theorem_wanted linear_blend_skinning_collapse_of_blended_rotations :
  (∀ (n : ℕ) (C : Fin n → Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℝ) (w : Fin n → ℝ)
      (v : Fin 3 ⊕ Unit → ℝ),
      (linearBlendSkinningMatrix n C w) *ᵥ v = ∑ i, w i • (C i *ᵥ v))
  ∧ (∀ (n : ℕ) (C : Fin n → Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℝ) (w : Fin n → ℝ),
      (∀ i j, C i (Sum.inr ()) (Sum.inl j) = 0) →
      (∀ i, C i (Sum.inr ()) (Sum.inr ()) = 1) →
      (∑ i, w i = 1) →
      ((∀ j, (linearBlendSkinningMatrix n C w) (Sum.inr ()) (Sum.inl j) = 0) ∧
       ((linearBlendSkinningMatrix n C w) (Sum.inr ()) (Sum.inr ()) = 1)))
  ∧ (let Rx : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, -1];
     let C1 : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℝ := 1;
     let C2 : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℝ := Matrix.fromBlocks Rx 0 0 1;
     let M := linearBlendSkinningMatrix 2 ![C1, C2] (fun _ => (1/2 : ℝ));
     Rx ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ
     ∧ M.toBlocks₁₁ = Matrix.diagonal ![1, 0, 0]
     ∧ M.toBlocks₁₁ ∉ Matrix.specialOrthogonalGroup (Fin 3) ℝ
     ∧ M.toBlocks₁₁.det = 0
     ∧ (∀ x : Fin 3 → ℝ, M *ᵥ Sum.elim x (fun _ => 1) = Sum.elim ![x 0, 0, 0] (fun _ => 1)))

end WantedExt.ComputerScience
