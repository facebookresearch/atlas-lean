# Boundary cluster values characterize properness between bounded Euclidean domains

Let $U\subseteq\mathbb R^a$ and $V\subseteq\mathbb R^b$ be bounded domains and $f:U\to V$ continuous. Then $f$ is proper if and only if the following holds: whenever $x_j\in U$ converges to a point of $\partial U$, every convergent subsequence of $f(x_j)$ has its limit in $\partial V$. The condition is on all subsequential limits, not on existence of a unique boundary value.

## Depends on

- [Properness of a continuous map between Euclidean domains](proper-map-by-compact-preimages.md)
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Connected space](../../../Topology/general-topology/connectedness/connected-space.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [In a pseudometrizable space, compact sets are exactly the sequentially compact sets](../../../Topology/topological-spaces/compact-iff-sequentially-compact.md): if an image subsequence converges inside the target, that subsequence together with its limit forms a compact set whose preimage contains a sequence escaping the source.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md): conversely, the preimage of a compact target set is relatively closed in the bounded source. A noncompact such preimage has a sequence tending to the source boundary; compactness of the target set then supplies a forbidden interior cluster value.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §1.4, Lemma 1.4.7, pp. 34–35.
