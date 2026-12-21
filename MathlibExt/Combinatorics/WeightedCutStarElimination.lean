/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Three-terminal elimination for weighted cuts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, p. 31. Vadhan defines the unweighted
maximum cut problem. This exact weighted boundary reduction and the limitation at four terminals
are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.WeightedCutStarElimination

/-- **One signed cut edge.** Earn the edge's real weight if its endpoints have opposite
Boolean sides. Negative weights are allowed, so replacing a gadget must preserve its value
on every fixed boundary, not only a particular optimal cut.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, p. 31. Vadhan gives an unweighted edge
count. This signed edge payoff is used to eliminate a hidden vertex. -/
noncomputable def edge (w : ℝ) (x y : Bool) := if x=y then 0 else w

/-- **Boundary score of a three-spoke star.** Fix three terminal sides and optimize the
central vertex by taking the larger of its two possible scores. The terminal labels are not
optimized; this value can therefore be substituted in a larger graph sharing those terminals.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, p. 31. The source asks for a maximum cut.
Exact elimination with fixed external labels is derived here. -/
noncomputable def best (u v w : ℝ) (x y z : Bool) :=
  max (edge u false x+edge v false y+edge w false z) (edge u true x+edge v true y+edge w true z)

/-- **Three terminals need only a constant and a triangle.** For arbitrary real spoke
weights, optimizing the hidden center gives exactly a constant offset and three effective
pair weights on the terminals. The offset is the all-equal boundary score. Each effective
weight is one half the sum of the two incident singleton advantages minus the opposite
advantage. Thus the identity remains exact under any additional terminal-only objective.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, p. 31. Vadhan analyzes randomized cuts.
The signed triangle formulas for the optimized star are derived here. -/
theorem triangle (u v w : ℝ) :
    let c := best u v w false false false
    let a := best u v w true false false-c; let b := best u v w false true false-c
    let d := best u v w false false true-c
    ∀ x y z, best u v w x y z = c+edge ((a+b-d)/2) x y +
      edge ((a+d-b)/2) x z + edge ((b+d-a)/2) y z := by
  intro c a b d
  have flip (x y z : Bool) : best u v w (!x) (!y) (!z) = best u v w x y z := by
    cases x <;> cases y <;> cases z <;> simp [best,edge,max_comm]
  have e0 := flip false false false; have e1 := flip true false false
  have e2 := flip false true false; have e3 := flip false false true
  simp only [Bool.not_false,Bool.not_true] at e0 e1 e2 e3
  intro x y z; cases x <;> cases y <;> cases z <;> simp [edge,c,a,b,d,e0,e1,e2,e3] <;> ring

/-- **Four spokes cannot always be eliminated by pair weights.** For four unit-weight
spokes, the best hidden-center score is the larger of the number of zero and one terminals.
No constant and no choice of six real edge weights reproduces that boundary function for
all terminal assignments. This rules out a general reduction on the same four vertices,
not reductions introducing extra auxiliary vertices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, p. 31. The source does not claim a local
four-terminal obstruction. Here the all-equal boundary fixes the offset at $4$, after which the
singleton and balanced cut equations are incompatible. -/
theorem four : ¬∃ c a b d e f g : ℝ, ∀ x y z t : Bool,
    max (edge 1 false x+edge 1 false y+edge 1 false z+edge 1 false t)
        (edge 1 true x+edge 1 true y+edge 1 true z+edge 1 true t) =
      c+edge a x y+edge b x z+edge d x t+edge e y z+edge f y t+edge g z t := by
  rintro ⟨c,a,b,d,e,f,g,h⟩; have p := h false false false false
  have p1 := h true false false false; have p2 := h false true false false
  have p3 := h false false true false; have p4 := h false false false true
  have s1 := h true true false false; have s2 := h true false true false
  have s3 := h true false false true
  norm_num [edge] at p p1 p2 p3 p4 s1 s2 s3; linarith

end MathlibExt.Combinatorics.WeightedCutStarElimination
