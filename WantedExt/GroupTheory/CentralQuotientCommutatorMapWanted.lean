/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import MathlibExt.GroupTheory.BasicCommutatorEqualityKourovka11Problem20

/-!
# Commutator map on central cosets

For a group $G$ with center $Z = Z(G)$ and commutator subgroup $G'$, the rule
$(xZ, yZ) \mapsto [x, y] = x^{-1} y^{-1} x y$ is a well-defined function
$(G/Z) \times (G/Z) \to G'$.
-/

@[expose] public section

namespace WantedExt.GroupTheory.CentralQuotientCommutatorMapWanted

open MathlibExt.GroupTheory.BasicCommutatorEqualityKourovka11Problem20Wanted (kcomm)

/-- **Commutators depend only on cosets of the center.** The rule
$(G/Z) \times (G/Z) \to G'$, $(xZ, yZ) \mapsto [x, y] = x^{-1} y^{-1} x y$, is a well-defined
function: for every group $G$ with center $Z = Z(G)$ and commutator subgroup $G'$, some function
on pairs of central cosets takes the value $[x, y]$ at $(xZ, yZ)$.

Source: M. K. Yadav, Central Quotient Versus Commutator Subgroup of Groups, §3, opening
paragraph, p. 4; A. Odabaş, E. Ö. Uslu and E. Ilgaz, Isoclinic Crossed Modules with GAP
Implementations, arXiv:1406.6528v2, §3, first diagram, p. 6 and Appendix A, calculation for $c_0$,
p. 22, https://arxiv.org/abs/1406.6528v2 (the authors use $[x, y] = x y x^{-1} y^{-1}$; the rule
above is their map evaluated at $x^{-1}Z$ and $y^{-1}Z$); P. Moravec, Groups of order $p^5$ and
their unramified Brauer groups, arXiv:1203.3289v1, Notations, pp. 2–3,
https://arxiv.org/abs/1203.3289v1; M. R. Jones and J. Wiegold, Isoclinisms and covering groups,
Bull. Austral. Math. Soc. 11 (1974), §1, p. 71.
-/
public theorem_wanted centralQuotientCommutatorMap_exists (G : Type*) [Group G] :
    ∃ f : (G ⧸ Subgroup.center G) × (G ⧸ Subgroup.center G) → commutator G,
      ∀ x y : G, ↑(f (QuotientGroup.mk x, QuotientGroup.mk y)) = kcomm x y

end WantedExt.GroupTheory.CentralQuotientCommutatorMapWanted
