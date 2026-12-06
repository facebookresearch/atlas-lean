# The compact parameter of a Hermitian simplex boundary

Let $(p,\eta)\colon(\mathcal D,\Phi)\to(\mathcal E,\Psi)$ be a
Poincaré–Verdier projection and $n\geq1$. Write $T_n$ for the reverse face
poset of the nonempty faces of $\Delta^n$, $B_n$ for its proper-face
subposet, and $b=[n]\in T_n$ for the cone vertex. Take Hermitian forms
$(F,q)$ on $T_n$ in $(\mathcal E,\Psi)$ and $(G,r)$ on $B_n$ in
$(\mathcal D,\Phi)$, with a specified equivalence of their Hermitian
restrictions on $B_n$ after applying $p$ to $(G,r)$.

Set $X=\lim_{B_n}G$, $Y=F(b)$, and let $f\colon Y\to pX$ be the map from
the quotient cone, using $pX\simeq\lim_{B_n}pG$. The boundary form determines
$u\colon K=|B_n^{\mathrm{op}}|\to\Omega^\infty\Phi(X)$. The given
compatibility determines the homotopy of maps out of $K$

$$
 f^*(\Omega^\infty\eta_X\circ u)\simeq\operatorname{const}(q_b),
$$

where $q_b$ is the evaluation of the full form $q$ at $b$, and $K$ is
compact in spaces.

## Proof sketch

The poset $B_n$ has only finitely many nondegenerate chains, so its
realization is a finite cell space and its diagram limit is a finite
limit preserved by the exact functor $p$. View $r$ as a compatible
section of $\Omega^\infty\Phi\circ G^{\mathrm{op}}$. Apply the maps from
this diagram to the constant diagram $\Omega^\infty\Phi(X)$ induced by
the limit cone, then take the colimit of the constant point diagram.
This gives $u$. Comparing cones via the supplied boundary equivalence,
and using the restriction of the Hermitian section $q$ along every edge
from $b$, gives the indicated homotopy with endpoint $q_b$. Evaluation at
the cone vertex is used only as a map out of the full form space.

## Depends on

- [Poincaré–Verdier sequences](../poincare-verdier-sequences/poincare-verdier-sequence.md)
- [The rho and ad constructions](../rho-and-l-theory/rho-ad-construction.md)
- [Cotensoring a hermitian category](../hermitian-diagrams-and-cobordism/hermitian-cotensor.md)
- [Limit in an infinity-category](../../infinity-category-theory/limits-and-kan-extensions/infinity-limit.md)
- [Geometric realization of a simplicial object](../../infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/simplicial-geometric-realization.md)

## Proof depends on

- [Exact functors between stable ∞-categories](../../stable-infinity-categories/exact-functor-characterization.md)

## Expansion

1. Construct the map and its endpoint homotopy from the actual coherent cotensor section and the specified boundary equivalence, with compactness of the realization in spaces rather than topological compactness alone.

## Sources

- Calmès et al., *Hermitian K-theory for stable ∞-categories II: Cobordism categories and additivity*, Acta Mathematica 235 (2025), 149–400, [DOI 10.4310/acta.2025.n235.n2.a1](https://doi.org/10.4310/acta.2025.n235.n2.a1). Numbered results and pages refer to the [author edition v5](https://arxiv.org/abs/2009.07224v5). Proof of Theorem 4.4.2, first step and the displayed map from the boundary realization (p. 104).
