/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.AlgebraicDecisionTree
public import CSLibExt.Algorithms.Lean.Geometry.OrientationDegree

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry

/-- **Algebraic decision trees.** For positive input dimension `N` and order `d`,
`AlgebraicDecisionTree N d` is a finite rooted tree with Boolean leaves and polynomial
internal tests of total degree at most `d`. A test follows its negative, zero, or positive
child according to its value on the input, charging one test. The tree decides `W` exactly
when its returned answer is yes precisely on `W`. Its height counts internal nodes on the
longest root-to-leaf path and bounds the number of tests on every input. This structural
bound can be strict if a path is unreachable. Planar orientation in six Cartesian
coordinates is a degree-two test; the single-test tree accepting strict clockwise turns
has height one and executes exactly one test.

Sources: D. G. Kirkpatrick and R. Seidel, "The ultimate planar convex hull algorithm?",
SIAM Journal on Computing 15(1) (1986), 287–299, §5,
https://doi.org/10.1137/0215021; D. M. Mount, CMSC 754: Computational Geometry,
Spring 2020, Lecture 3, "Lower Bound (Optional)",
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf. -/
theorem_wanted algebraic_decision_tree_specification (N d : ℕ) [NeZero N] [NeZero d]
    (t : AlgebraicDecisionTree N d) (W : Set (Fin N → ℝ)) :
    (t.Decides W ↔ ∀ z, (t.run z).1 = true ↔ z ∈ W) ∧
    (∀ (a : Bool) (z : Fin N → ℝ),
      (AlgebraicDecisionTree.leaf (d := d) a).run z = (a, 0)) ∧
    (∀ (f : MvPolynomial (Fin N) ℝ) (hf : f.totalDegree ≤ d)
        (neg zero pos : AlgebraicDecisionTree N d) (z : Fin N → ℝ),
      (AlgebraicDecisionTree.branch f hf neg zero pos).run z =
        let v := MvPolynomial.eval z f
        let r := if v < 0 then neg.run z else if v = 0 then zero.run z else pos.run z
        (r.1, r.2 + 1)) ∧
    (∀ a : Bool, (AlgebraicDecisionTree.leaf (N := N) (d := d) a).height = 0) ∧
    (∀ (f : MvPolynomial (Fin N) ℝ) (hf : f.totalDegree ≤ d)
        (neg zero pos : AlgebraicDecisionTree N d),
      (AlgebraicDecisionTree.branch f hf neg zero pos).height =
        max neg.height (max zero.height pos.height) + 1) ∧
    (∀ z : Fin N → ℝ, (t.run z).2 ≤ t.height) ∧
    orientationDet.totalDegree = 2 ∧
    (let orientationTree : AlgebraicDecisionTree 6 2 :=
      .branch orientationDet totalDegree_orientationDet_le
        (.leaf true) (.leaf false) (.leaf false)
    orientationTree.Decides {z | 0 < direction (z 0, z 1) (z 2, z 3) (z 4, z 5)} ∧
    orientationTree.height = 1 ∧
    ∀ z : Fin 6 → ℝ, (orientationTree.run z).2 = 1)

end Cslib.Algorithms.Lean.Geometry

end
