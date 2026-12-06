/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes

@[expose] public section

namespace Cslib.PolynomialHierarchyCollapseWanted

/-- **Collapse of the polynomial hierarchy.** For every $i \ge 1$, if the $i$-th
existential and universal levels of the polynomial hierarchy coincide
($\Sigma^p_i = \Pi^p_i$), then the hierarchy collapses to that level:
$\mathsf{PH} = \Sigma^p_i$. The page's remark that $\mathsf{P} = \mathsf{NP}$
gives $\mathsf{PH} = \mathsf{P}$ is the same argument at the first level.

Source: S. Arora and B. Barak, _Computational Complexity: A Modern Approach_,
web draft of 2007-01-08, `https://theory.cs.princeton.edu/complexity/`,
Section 5.2 and Theorem 5.6, part 1. -/
theorem_wanted ph_eq_SigmaK_of_SigmaK_eq_PiK (i : ℕ)
    (hi : 1 ≤ i)
    (heq : Cslib.Complexity.Classes.SigmaK i = Cslib.Complexity.Classes.PiK i) :
    Cslib.Complexity.Classes.PH = Cslib.Complexity.Classes.SigmaK i

end Cslib.PolynomialHierarchyCollapseWanted
