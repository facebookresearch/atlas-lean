/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Debreu's continuous utility representation theorem

A complete, transitive, continuous preference on a second-countable space, or on a connected
separable space, has a continuous real-valued utility representation.

## References

* G. Debreu, Representation of a preference ordering by a numerical function, in
  Decision Processes, Wiley, 1954, pp. 159–165, https://doi.org/10.1017/ccol052123736x.007
* G. Debreu, Continuity properties of Paretian utility, International Economic Review 5(3)
  (1964), 285–293, https://doi.org/10.2307/2525513
-/

set_option autoImplicit false

namespace WantedExt.Economics.DebreuContinuousUtilityWanted

-- A relation R on X (R x y: x is weakly preferred to y) is complete and transitive.
private def IsRationalPreference {X : Type*} (R : X → X → Prop) : Prop :=
  (∀ x y : X, R x y ∨ R y x) ∧ ∀ x y z : X, R x y → R y z → R x z

-- Every upper contour set {y | R y x} and every lower contour set {y | R x y} is closed.
private def IsContinuousPreference {X : Type*} [TopologicalSpace X] (R : X → X → Prop) :
    Prop :=
  ∀ x : X, IsClosed {y : X | R y x} ∧ IsClosed {y : X | R x y}

-- The function u represents R: R x y holds exactly when u y ≤ u x.
private def Represents {X : Type*} (R : X → X → Prop) (u : X → ℝ) : Prop :=
  ∀ x y : X, R x y ↔ u y ≤ u x

open TopologicalSpace in
/-- **Debreu's continuous utility representation theorem.** Let $X$ be a topological space
and let $\succsim$ be a binary relation on $X$, where $x \succsim y$ means that $x$ is weakly
preferred to $y$. Suppose that $\succsim$ is complete ($x \succsim y$ or $y \succsim x$ for all
$x, y \in X$) and transitive ($x \succsim y$ and $y \succsim z$ imply $x \succsim z$), that
$\succsim$ is continuous (for every $x \in X$ the upper contour set $\{y \in X : y \succsim x\}$
and the lower contour set $\{y \in X : x \succsim y\}$ are closed in $X$), and that $X$ is
second countable, or $X$ is connected and separable. Then there is a continuous function
$u\colon X \to \mathbb{R}$ that represents $\succsim$, that is,
$x \succsim y \iff u(x) \ge u(y)$ for all $x, y \in X$.

Sources: Gerard Debreu, *Continuity properties of Paretian utility*, International Economic
Review 5(3), 1964, pp. 285–293, https://doi.org/10.2307/2525513, Section 3, Proposition 3,
p. 291 (the second-countable case) and Proposition 4, p. 291 (the connected separable case,
which Debreu attributes to Eilenberg), both derived from the Corollary, pp. 289–290, which rests
on the open-gap lemma, the Theorem of Section 1, p. 285; Gerard Debreu, *Representation of a
preference ordering by a numerical function*, in R. M. Thrall, C. H. Coombs and R. L. Davis
(eds.), Decision Processes, Wiley, 1954, pp. 159–165, reprinted in Mathematical Economics:
Twenty Papers of Gerard Debreu, Cambridge University Press, pp. 105–110,
https://doi.org/10.1017/ccol052123736x.007, Theorem II (the second-countable case), as Debreu
(1964, p. 291) reports (not read; unverified). -/
public theorem_wanted debreu_continuous_utility_representation {X : Type*}
    [TopologicalSpace X] (R : X → X → Prop) :
    IsRationalPreference R → IsContinuousPreference R →
      (SecondCountableTopology X ∨ (ConnectedSpace X ∧ SeparableSpace X)) →
      ∃ u : X → ℝ, Continuous u ∧ Represents R u

end WantedExt.Economics.DebreuContinuousUtilityWanted
