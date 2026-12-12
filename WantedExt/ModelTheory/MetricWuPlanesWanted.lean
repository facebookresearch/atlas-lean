/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.ModelTheory.MetricWuPlanes

/-!
# Metric Wu planes and ordered origami planes: wanted statements

The facts stated with the definitions of `MathlibExt.ModelTheory.MetricWuPlanes` that are not
proved there:

* in a metric Wu plane, the symmetric point of a point with respect to a point and the midpoint of
  two points do not depend on the choices made in their constructions;
* in a metric Wu plane, for a line $\ell$ that is not isotropic, the points symmetric with respect
  to $\ell$ to the points of a line lie on a unique line;
* the real plane $\Pi_\mathbb{R}$ is an ordered origami plane.
-/

@[expose] public section

namespace WuPlane

/-- **The symmetric point does not depend on the choices.** In a metric Wu plane, if $C$ and $C'$
are both symmetric points of $A$ with respect to $B$ (`WuPlane.WuStructure.IsSymmetricPoint`,
possibly through different choices of the point $E$ and of the auxiliary lines), then $C = C'$.

The source states this without proof, as a consequence of Desargues' axioms, for the
construction it takes from W.-T. Wu, *Mechanical Theorem Proving in Geometries*, Springer, 1994,
page 22, Definition 3; that book was not read here. In the plane over a field the conclusion
follows from `WuPlane.coordinatePlane_isSymmetricPoint_iff`.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 2, "Background on axiomatic geometry" (the
vocabularies, the axioms and Definitions 1–3, with the symmetric-point, midpoint and
symmetric-axis constructions). -/
public theorem_wanted WuStructure.IsMetricWuPlane.isSymmetricPoint_unique {Pt Ln : Type*}
    {S : WuStructure Pt Ln} (hS : S.IsMetricWuPlane) {A B C C' : Pt}
    (hC : S.IsSymmetricPoint A B C) (hC' : S.IsSymmetricPoint A B C') : C = C'

/-- **The midpoint does not depend on the choices.** In a metric Wu plane, if $M_1$ and $M_2$ are
both midpoints of $A$ and $B$ (`WuPlane.WuStructure.IsMidpoint`, possibly through different choices
of the line $\ell'$, the point $M'$ and the auxiliary lines), then $M_1 = M_2$.

The source states this without proof, for the construction it takes from W.-T. Wu,
*Mechanical Theorem Proving in Geometries*, Springer, 1994, page 23, Definition 4; that book was
not read here. In the plane over a field in which $2 \ne 0$ the conclusion follows from
`WuPlane.coordinatePlane_isMidpoint_iff`.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 2, "Background on axiomatic geometry" (the
vocabularies, the axioms and Definitions 1–3, with the symmetric-point, midpoint and
symmetric-axis constructions). -/
public theorem_wanted WuStructure.IsMetricWuPlane.isMidpoint_unique {Pt Ln : Type*}
    {S : WuStructure Pt Ln} (hS : S.IsMetricWuPlane) {A B M₁ M₂ : Pt}
    (hM₁ : S.IsMidpoint A B M₁) (hM₂ : S.IsMidpoint A B M₂) : M₁ = M₂

/-- **Symmetric lines exist.** In a metric Wu plane, for every line $\ell$ that is not isotropic
($\ell \not\perp \ell$, `WuPlane.WuStructure.IsIsotropic`) and every line $\ell_1$, the points
symmetric with respect to $\ell$ to the points of $\ell_1$ lie on a unique line: some line
$\ell_2$ is the symmetric line of $\ell_1$ with respect to $\ell$
(`WuPlane.WuStructure.IsSymmetricLine`).

The source states this without proof, citing W.-T. Wu, *Mechanical Theorem Proving in
Geometries*, Springer, 1994, page 76, Property 1; that book was not read here.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 2, "Background on axiomatic geometry" (the
vocabularies, the axioms and Definitions 1–3, with the symmetric-point, midpoint and
symmetric-axis constructions). -/
public theorem_wanted WuStructure.IsMetricWuPlane.exists_isSymmetricLine {Pt Ln : Type*}
    {S : WuStructure Pt Ln} (hS : S.IsMetricWuPlane) {ℓ : Ln} (hℓ : ¬ S.IsIsotropic ℓ)
    (ℓ₁ : Ln) : ∃ ℓ₂ : Ln, S.IsSymmetricLine ℓ₁ ℓ ℓ₂

/-- **The real plane is an ordered origami plane.** The real plane $\Pi_\mathbb{R}$ (`realPlane`:
the plane over $\mathbb{R}$ with strict betweenness) is an ordered origami plane
(`WuPlane.OrderedWuStructure.IsOrderedOrigamiPlane`).

The source does not state this for $\Pi_\mathbb{R}$ by name. Its Theorem 8 (i) states that the plane
over a Vieta field, a Euclidean field in which every element is a cube, is an ordered Wu origami
plane, with its own readings of (InfLines), as it prints it, and of (H*6) (see
`WuPlane.WuStructure.PrintedInfLines` and `WuPlane.WuStructure.AxiomH6`).

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 9 ((H*5), (H*6), the relation Closer, Definitions 10
and 12). -/
public theorem_wanted realPlane_isOrderedOrigamiPlane : realPlane.IsOrderedOrigamiPlane

end WuPlane
