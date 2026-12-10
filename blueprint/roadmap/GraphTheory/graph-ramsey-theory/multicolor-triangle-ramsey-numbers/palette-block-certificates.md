# Palette block certificates and disjoint color classes

This definition follows the openai/ten-proofs development at revision 94bc0feb. Let $C$ color the edges of the complete graph on $I\times V$ with colors in $K$. For each block $i\in I$, a **palette block certificate** specifies a finite palette $P_i\subseteq K$ of excluded colors. For every $c\notin P_i$ it gives a label map $\ell_{i,c}:V\to[j]$, where $[j]=\{0,\ldots,j-1\}$. The certificate requires five conditions:

1. No three vertices in one block form a monochromatic triangle.
2. If $c\in P_i$, no edge inside block $i$ has color $c$.
3. If $c\notin P_i$, the endpoints of every internal $c$-edge have different $\ell_{i,c}$ labels.
4. For a $c$-edge between distinct blocks $i,k$, exactly one of $P_i,P_k$ contains $c$. Thus the two allowed cross-edge classes are the disjoint differences $P_i\setminus P_k$ and $P_k\setminus P_i$; the palettes themselves need not be disjoint.
5. Fix distinct blocks $i,k$ and a color $c\notin P_i$. If $(i,u)$ and $(i,u')$ both send a $c$-edge to the **same** vertex $(k,v)$, then $\ell_{i,c}(u)=\ell_{i,c}(u')$.

The last condition concerns two edges to a common vertex, not all edges between a pair of blocks. Conditions 2 and 4 distinguish a color missing *inside* a block from a color missing on every edge incident to it.

## Sources

- [OpenAI, the five fields of `PaletteBlockCertificate`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L1058-L1084)
- [The data specified for a recursive palette block](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L1469-L1494)
