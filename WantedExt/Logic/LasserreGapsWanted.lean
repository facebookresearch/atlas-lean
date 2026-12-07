/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.LasserreGaps

/-!
# The penultimate Lasserre relaxation of Boolean optimization

Source: Kurpisz, Leppänen and Mastrolilli, *On the hardest problem formulations for the 0/1
Lasserre hierarchy*, Math. Oper. Res. 42(1) (2017), doi:10.1287/moor.2016.0797; numbering and
pages of arXiv:1510.01891v1, Theorem 6 (pp. 7–8) and Theorem 11 (p. 11). The first problem has
a feasible integral optimum, at least one constraint, and no inequalities valid on the entire
cube. The second is unconstrained.
-/

public section

namespace Cslib.Logic.LasserreGaps

/-- Theorem 6 of Kurpisz, Leppänen and Mastrolilli, Math. Oper. Res. 42(1) (2017), numbered as
in arXiv:1510.01891v1. For `0 < n` variables
and `0 < m` affine constraints, a feasible vertex, and no constraint valid on the whole cube,
there is a strict gap at level `n−1`, `LinearGap (n - 1) f g`, exactly when
`WeightCriterion f g` holds. -/
public theorem_wanted linearGap_iff_weightCriterion {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (f : Affine n) (g : Fin m → Affine n) (hfeas : ∃ I, ∀ j, 0 ≤ (g j).value I)
    (hnonred : ∀ j, ∃ I, (g j).value I < 0) :
    LinearGap (n - 1) f g ↔ WeightCriterion f g

/-- Theorem 11 of Kurpisz, Leppänen and Mastrolilli, Math. Oper. Res. 42(1) (2017), numbered as
in arXiv:1510.01891v1, with the normalization of its §4.3. For `0 < n`
variables, an unconstrained multilinear objective whose vertex values lie in `[0, 1]` and attain
both `0` and `1`, and that has a strict gap at level `n−1`, has full degree: the coefficient of
the product of all variables is nonzero. -/
public theorem_wanted fullDegree_of_unconstrainedGap {n : ℕ} (hn : 0 < n) (f : Vertex n → ℝ)
    (hbound : ∀ J, 0 ≤ cubeValue f J ∧ cubeValue f J ≤ 1)
    (hzero : ∃ J, cubeValue f J = 0) (hone : ∃ J, cubeValue f J = 1)
    (hgap : UnconstrainedGap (n - 1) f) : f Finset.univ ≠ 0

end Cslib.Logic.LasserreGaps
