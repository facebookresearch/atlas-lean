# Tangent vectors as differential operators

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$, with an openness notion as in the definition of manifolds.
Let $M$ be a manifold, $x\in M$ and $W$ a KL vector space. A tangent vector $t$ at $x$ factors through
the monad $\mathfrak M(x)$. For a map $f:\mathfrak M(x)\to W$, the **derivative of $f$ along $t$**,
$D_tf\in W$, is the principal part of $f\circ t:D\to W$:

$$
f(t(d))=f(x)+d\cdot D_tf\qquad(d\in D).
$$

Then $D_tf$ depends bilinearly on $(t,f)$.

## Depends on

- [Manifolds](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md)
- [The neighbour relations of a manifold](../../synthetic-differential-topology/open-inclusions-and-manifolds/neighbour-relations-of-a-manifold.md)
- [Tangent bundle M^D](../tangent-bundles/tangent-bundle.md)
- [Tangent spaces of an n-dimensional manifold are n-dimensional vector spaces](../tangent-bundles/tangent-spaces-of-manifolds.md)
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md)

## Proof depends on

- [Homogeneity forces a map of modules to be linear](../directional-derivatives/homogeneity-forces-linearity.md)
- [Affine combinations of mutual neighbours in a manifold](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/affine-combinations-in-a-manifold.md)
- [Maps on monads extend to open neighbourhoods](maps-on-monads-extend-to-open-neighbourhoods.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §4.4, the definition of $D_tf$ and Proposition 4.4.1. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
