# Classical and simplicial differential forms correspond

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$, with an openness notion as in the definition of manifolds.
Let $M$ be a manifold and $W$ a KL vector space. For a classical $W$-valued $k$-form $\omega$ on $M$,
that is, a classical form with values in $V=W$, the formula

$$
\bar\omega(x_0,x_1,\dots,x_k)=\omega\bigl(\log_{x_0}(x_1),\dots,\log_{x_0}(x_k)\bigr)
$$

defines a simplicial differential $k$-form $\bar\omega$ on $M$, and the correspondence
$\omega\mapsto\bar\omega$ between classical and simplicial $W$-valued $k$-forms on $M$ is bijective.
When a simplicial form is given as a whisker form $\omega$, the corresponding classical form takes on
tangent vectors $t_1,\dots,t_k$ at $x$ the unique value $\omega(t_1,\dots,t_k)$ with
$d_1\cdots d_k\cdot\omega(t_1,\dots,t_k)=\omega\bigl(x,t_1(d_1),\dots,t_k(d_k)\bigr)$ for all
$(d_1,\dots,d_k)\in D^k$.

## Depends on

- [Classical differential forms](../classical-differential-forms/classical-differential-form.md)
- [The logarithm of a neighbour](../../microlinearity-and-tangent-bundles/cotangent-vectors-and-differentials/logarithm-of-a-neighbour.md)
- [Simplicial differential forms](../combinatorial-differential-forms/simplicial-differential-form.md)
- [Whisker differential forms](../combinatorial-differential-forms/whisker-differential-form.md)
- [Simplicial, whisker and cubical forms correspond](../combinatorial-differential-forms/simplicial-whisker-cubical-correspondence.md)
- [Manifolds](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md)
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md)

## Proof depends on

- [The log–exp bijection between first neighbours and tangent vectors](../../microlinearity-and-tangent-bundles/cotangent-vectors-and-differentials/log-exp-bijection.md)
- [The principal part of the logarithm in coordinates](../../microlinearity-and-tangent-bundles/cotangent-vectors-and-differentials/principal-part-of-the-logarithm.md)
- [Tangent spaces of an n-dimensional manifold are n-dimensional vector spaces](../../microlinearity-and-tangent-bundles/tangent-bundles/tangent-spaces-of-manifolds.md)
- [Classical forms on a manifold are multilinear](../classical-differential-forms/classical-forms-on-a-manifold-are-multilinear.md)
- [Simplicial differential forms are alternating](../combinatorial-differential-forms/simplicial-forms-are-alternating.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §4.7, (4.7.1), Theorem 4.7.1 and the description of the inverse for whisker forms following its proof. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
