# Properness of a continuous map between Euclidean domains

For domains $U\subseteq\mathbb R^a$ and $V\subseteq\mathbb R^b$, a continuous map $f:U\to V$ is proper if $f^{-1}(K)$ is compact in $U$ for every compact subset $K$ of $V$. Both the preimage and compactness use the specified source and target. This definition does not require the map to have a continuous extension to $\overline U$.

## Depends on

- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Subspace topology](../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §1.4, Definition 1.4.3 and the discussion following it, p. 33. See also the pinned Mathlib [compact-preimage characterization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Maps/Proper/CompactlyGenerated.lean#L29 "isProperMap_iff_isCompact_preimage").
