# Cycle double cover from the nowhere-zero six-flow statement

The statement that, if every finite bridgeless loopless multigraph has a nowhere-zero $6$-flow, then every finite bridgeless loopless multigraph has a cycle double cover. Its premise is Seymour's six-flow statement: every finite bridgeless loopless multigraph $H$ has an orientation of its edges and an integer $f(e)$ on each edge $e$ with $0<|f(e)|<6$ such that at every vertex of $H$ the sum of $f$ over the edges directed out of it equals the sum over the edges directed into it. The premise is this single universal six-flow statement, not merely a flow supplied on the original graph.

## Depends on

- [Circuits and double covers of finite loopless multigraphs](loopless-multigraph-circuit-cover.md)
- [Rotation systems and cubic expansion of a loopless multigraph](rotation-systems-and-cubic-expansion.md)

## Proof depends on

- [Cycle double cover from a nowhere-zero flow on a cubic expansion](cycle-double-cover-from-eight-flow-on-expansion.md)

## Expansion

Apply the hypothesis on the bridgeless cubic expansion. Check that integer reduction modulo eight preserves conservation and nonzero labels, and formalize the coefficient-group transfer from cyclic order eight to the elementary abelian group of the same order. Then use the flow-to-cover implication.

## Remarks

This reduction is stated in a formal development announced by OpenAI in 2026. This library does not prove it. Seymour proved that every bridgeless graph has a nowhere-zero $6$-flow (1981).

## Sources

- P. D. Seymour, "Nowhere-zero 6-flows", J. Combin. Theory Ser. B 30 (1981), no. 2, 130–135.
