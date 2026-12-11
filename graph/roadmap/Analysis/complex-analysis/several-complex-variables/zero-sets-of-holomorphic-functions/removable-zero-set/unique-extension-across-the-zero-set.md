# Riemann extension across the zero set of a holomorphic function

Suppose $U\subseteq\mathbb C^n$ is a domain, $g$ is holomorphic on $U$ and is not identically zero, and $N=g^{-1}(0)$. For every $f:U\setminus N\to\mathbb C$ holomorphic there and locally bounded in $U$, there exists exactly one holomorphic $F:U\to\mathbb C$ with $F=f$ on $U\setminus N$. In fact this extension is unique even among continuous extensions to $U$.

## Depends on

- [Local boundedness across a holomorphic zero set](local-boundedness-across-a-zero-set.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [A local Cauchy extension across a zero set in adapted coordinates](cauchy-extension-in-adapted-coordinates.md): construct a holomorphic extension near each deleted point.
- [The complement of the zero set is dense](../subset-closure-set-of-ne-zero.md): the complement of $N$ is dense in $U$, hence also in every open overlap.
- [Continuous maps into a Hausdorff space that agree on a dense set are equal](../../../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md): local extensions agree on the overlaps by continuity, so they patch; density gives uniqueness on all of $U$.

## Related topics

- [Hartogs extension across a subspace of codimension two](../../hartogs-extension-theorem/exists-differentiable-on-eq-on-diff-codi.md): the codimension-two subspace theorem does not require boundedness; it has different hypotheses.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §1.6, Theorem 1.6.1 and its proof, pp. 40–41.
