# Cycle double cover from a nowhere-zero flow on a cubic expansion

The statement that, for every finite loopless multigraph $G$ and every rotation system $R$ of $G$, if the cubic expansion of $G$ using $R$ carries a nowhere-zero $\Gamma$-flow, where $\Gamma = (\mathbb{Z}/2\mathbb{Z})^3$, then $G$ has a cycle double cover. Rotation systems and cubic expansions are as on [Rotation systems and cubic expansion of a loopless multigraph](rotation-systems-and-cubic-expansion.md), and $\Gamma$-flows as on [Nowhere-zero group flows on loopless multigraphs](nowhere-zero-group-flows-on-multigraphs.md). The statement has no separate bridgelessness hypothesis on $G$; its premise is the nowhere-zero $\Gamma$-flow on the cubic expansion.

## Depends on

- [Circuits and double covers of finite loopless multigraphs](loopless-multigraph-circuit-cover.md)
- [Rotation systems and cubic expansion of a loopless multigraph](rotation-systems-and-cubic-expansion.md)
- [Nowhere-zero group flows on loopless multigraphs](nowhere-zero-group-flows-on-multigraphs.md)

## Expansion

Prove that a nowhere-zero $\Gamma$-flow on the cubic expansion of $(G, R)$ yields a cycle double cover of $G$: a finite list of circuits of $G$, possibly with repeated entries, in which every edge lies in exactly two entries. The hypotheses are exactly those of the statement; in particular $G$ is not assumed bridgeless, and parallel edges stay distinct edges. Along the way, prove that every even edge set of a finite loopless multigraph is a disjoint union of circuits.

## Remarks

This reduction is stated in a formal development announced by OpenAI in 2026. This library does not prove it. Jaeger proved that every bridgeless graph has a nowhere-zero $(\mathbb{Z}/2\mathbb{Z})^3$-flow (1979); Oum states it as Theorem 9 of arXiv:2607.16356v3.

## Sources

- F. Jaeger, "Flows and generalized coloring theorems in graphs", J. Combin. Theory Ser. B 26 (1979), no. 2, 205–216.
- S. Oum, "A proof of the cycle double cover conjecture by OpenAI: An exposition", arXiv:2607.16356v3 (2026), Theorem 9, <https://arxiv.org/abs/2607.16356>.
