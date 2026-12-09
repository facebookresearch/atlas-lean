# The cubic expansion preserves bridgelessness

Every finite loopless bridgeless multigraph admits a rotation system. For any rotation system $R$ on a finite loopless multigraph $G$, the expansion is loopless and every expanded vertex has degree three, counting parallel edges separately. If $G$ is bridgeless, its expansion is bridgeless as well. These statements allow isolated vertices in $G$ and include the empty expansion.

## Depends on

- [Circuits and double covers of finite loopless multigraphs](loopless-multigraph-circuit-cover.md): bridgelessness as the absence of a singleton cut.
- [Rotation systems and cubic expansion of a loopless multigraph](rotation-systems-and-cubic-expansion.md).

## Proof

A vertex of degree one would give a singleton cut. Thus each nonempty vertex fiber of a bridgeless graph has at least two half-edges, and choosing a cyclic order in each such fiber gives a rotation system. At the expanded vertex $h$, the incident edges are its spoke and the ring edges indexed by $h$ and $R^{-1}(h)$. The ring edges are distinct because $R$ has no fixed point. This counts three edges even in a two-element fiber, where the two ring edges have the same endpoints.

A cut meeting a ring meets at least two ring edges: going around the cyclic order, each crossing to the other side has a crossing back. In a singleton cut of the expansion, the unique crossing must therefore be a spoke, and every nonempty vertex fiber lies on just one side. The original vertices with fibers on that side (with isolated vertices assigned arbitrarily) give a cut of $G$ crossed by exactly the original edge of the spoke. This contradicts bridgelessness of $G$.

## Sources

- [CDCLean, `Expansion.lean` at `577e9d9`](https://github.com/openai/cdc-lean/blob/577e9d9ea326d520f80672ee69b830bf1d513df5/CDCLean/Expansion.lean#L144-L195) (`rotationSystemOfDegreeNeOne`, `degree_ne_one_of_bridgeless`, and `rotationSystemOfBridgeless`); [construction and its cubic incidence](https://github.com/openai/cdc-lean/blob/577e9d9ea326d520f80672ee69b830bf1d513df5/CDCLean/Expansion.lean#L233-L302); [bridgelessness and its transport to the cubic graph](https://github.com/openai/cdc-lean/blob/577e9d9ea326d520f80672ee69b830bf1d513df5/CDCLean/Expansion.lean#L308-L410). The revision's [axiom audit](https://github.com/openai/cdc-lean/blob/577e9d9ea326d520f80672ee69b830bf1d513df5/CDCLean/Audit.lean) includes `expansionGraph_bridgeless`.
