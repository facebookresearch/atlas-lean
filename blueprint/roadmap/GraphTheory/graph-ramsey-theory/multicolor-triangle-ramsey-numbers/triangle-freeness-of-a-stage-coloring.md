# Triangle-freeness of a stage coloring

This definition follows the openai/ten-proofs development at revision 94bc0feb. Fix natural numbers $n,k$ and an edge coloring $C$ of the complete graph on $[n]=\{0,\ldots,n-1\}$ by $[k]$. For a color $c$, let $G_c$ have these same vertices and just the edges of color $c$. The triangle-freeness invariant is

$$
\forall c\in[k],\qquad G_c\text{ contains no clique of size }3.
$$

It forbids a triple of distinct vertices with all three edges of one color. It does not require the underlying complete graph to be triangle-free. For a graph built from palette blocks the quantifier includes triples in one block, in two blocks, and in three different blocks; checking only the first case is not the stage invariant.

## Sources

- [OpenAI, `TriangleFree`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L8-L10)
- [The block certificate's triangle condition and the global conclusion it is used for](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L1058-L1092)
