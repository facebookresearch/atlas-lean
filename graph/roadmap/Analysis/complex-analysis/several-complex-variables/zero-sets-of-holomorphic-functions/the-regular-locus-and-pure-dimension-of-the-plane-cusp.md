# The regular locus and pure dimension of the plane cusp

Consider the analytic set $C=\{(z,w)\in\mathbb C^2:w^2=z^3\}$. Its regular locus is $C\setminus\{(0,0)\}$, and each point there has complex dimension one. The origin is singular, but $\dim_{(0,0)}C=1$. Thus $C$ has dimension one and is of pure dimension one.

Here a point is regular of dimension $k$ if, after permuting the ambient coordinates, the set agrees near it, in some product neighborhood, with the graph of a holomorphic map from an open subset of $\mathbb C^k$. The dimension at any point is the largest $k$ such that every neighborhood of the point contains a regular point of dimension $k$. Pure dimension one means that all the regular points have dimension one; it does not mean every point is regular.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the graph map at a regular point must be holomorphic.
- [Topological space](../../../../Topology/topological-spaces/topological-space.md): the graph and dimension conditions use open neighborhoods in the complex plane or its square.

## Proof depends on

- [An injective holomorphic map is biholomorphic onto its image](../../geometric-function-theory/injective-holomorphic-maps/is-biholomorphic-on-image-of-inj-on.md): away from the origin, $w\ne0$. Squaring is injective in a small disc about $w$ disjoint from its negative, so it has a holomorphic inverse on the image. Apply this inverse to $z^3$ to obtain the local graph.
- [Zeros are not isolated in dimension `≥ 2`](frequently-eq-zero-nhds-ne.md): the origin is not isolated, ruling out local graph dimension zero. The cusp contains no neighborhood of the origin, so dimension two is impossible there. For dimension one a coordinate projection would have to be injective locally; neither projection is. Hence the origin is singular. Every neighborhood of it contains points of $C\setminus\{(0,0)\}$, which are regular of dimension one by the previous item, so $\dim_{(0,0)}C=1$.

## Related topics

- [The nonsingular points of the cuspidal cubic over a field form its additive group](../../../../NumberTheory/arithmetic-geometry/birch-and-swinnerton-dyer-conjecture/congruent-number-capstone/singular-cuspidal-degeneration-n-zero.md): over any field $K$, the nonsingular points of the projective cubic $y^2=x^3$ form a group isomorphic to $(K,+)$. This identifies a group law, not the local analytic dimension at the cusp.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=185), v4.5 (December 9, 2026), §6.5, Definition 6.5.5 and Example 6.5.6, printed p. 185, and [Definition 6.5.7 and Example 6.5.8, p. 186](https://www.jirka.org/scv/scv.pdf#page=186). The examples state that the origin is singular; the proof of this assertion is posed as Exercise 6.5.7 on p. 185.
