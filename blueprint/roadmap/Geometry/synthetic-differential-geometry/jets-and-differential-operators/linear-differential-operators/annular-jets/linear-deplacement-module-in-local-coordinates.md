# Local module coordinates for linear deplacements

Work in a topos $\mathcal E$ with a commutative $\mathbb Q$-algebra object $R$
satisfying Kock's KL schemes for $D_k(V)$ and $\widetilde D(m,n)$, with the
specified openness notion and formally étale open inclusions. Manifolds use
finite-free charts. All statements are uniform in generalized elements and parameters.

For a locally trivial KL vector bundle $E\to M$, define the internal
fibrewise $R$-module structure and linear anchor of the raw deplacement
bundle $A(GL(E))\to M$ from linear frames, at these Kock hypotheses.

In a linear frame $E|_U\cong U\times V$, a deplacement at $x$ is
$d\mapsto(x,\tau(d),g_d)$, with $\tau\in T_xM$ and $g_0=\mathrm{id}_V$.
Pointwise KL coefficients give a unique $A\in\operatorname{Lin}_R(V,V)$
with $g_d(v)=v+dA(v)$. Conversely $g_d=\mathrm{id}+dA$ is invertible,
with inverse $\mathrm{id}-dA$. Hence in this frame

$$
A(GL(E))_x\cong T_xM\times\operatorname{Lin}_R(V,V),\qquad
  \alpha(\tau,A)=\tau.
$$

The two factors carry their internal module structures.
If the frame changes by $h(y)$, the covariant transport becomes
$h(\tau(d))g_dh(x)^{-1}$ and its coefficient becomes

$$h(x)Ah(x)^{-1}+dh_x(\tau)h(x)^{-1}.$$

Evaluation of $dh_x(\tau)$ retains all parameters. Its linearity in
$\tau$ follows from KL for the vector space of linear maps into the KL fibre:
the unique linear first-order part of $h$ in its chart direction.
Pointwise linear-map operations give linearity of the conjugation term.
Thus transition maps are linear and the module structures glue.
The displayed product splitting is frame-dependent, not canonical.

This construction does not assume that the total arrow object of
$GL(E)$, or the manifold base, is full MR-microlinear.

## Depends on

- [Déplacements in groupoids](../../../synthetic-lie-theory/groupoids-connections-in-groupoids-and-actions/deplacements.md)
- [The groupoid of linear fibre isomorphisms](../../../synthetic-lie-theory/groupoids-connections-in-groupoids-and-actions/linear-fibre-groupoid.md)
- [Locally trivial KL vector bundles](../../../synthetic-lie-theory/groups-and-their-lie-algebras/kl-vector-bundle.md)
- [Linear Hom](../../../../../CategoryTheory/monoidal-categories/module-objects-in-cartesian-monoidal-categories/linear-hom.md)
- [Pointwise modules of internal linear maps](../../../../../CategoryTheory/monoidal-categories/module-objects-in-cartesian-monoidal-categories/pointwise-linear-hom-module.md)
- [Tangent spaces of an n-dimensional manifold are n-dimensional vector spaces](../../../microlinearity-and-tangent-bundles/tangent-bundles/tangent-spaces-of-manifolds.md)

## Proof depends on

- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md)
- [Modules satisfying the vector form of the Kock–Lawvere axiom](../../../kock-lawvere-axiom/modules-satisfying-the-kock-lawvere-axiom/kock-lawvere-axiom-for-modules.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §5.5 (‘Deplacements in groupoids’); §1.4 (‘Calculus’);
  the treatment of local module coordinates for linear deplacements.
  [Publisher](https://doi.org/10.1017/CBO9780511691690).

- Related draft pointer: Kock, [August 7, 2009 beta](https://users-math.au.dk/kock/SGM-final.pdf),
  §5.5, the constant-bundle coordinates and linear-groupoid sequence; §1.4, KL for Lin(U,U') and directional derivatives. These are locators in that beta, not in the printed edition.
