# Global vertex labels for a stage color

This definition is stated as defined in OpenAI's ten-proofs formal development at revision 94bc0feb, which is unrefereed. Fix a palette block certificate with excluded palettes $P_i$ and active labels $\ell_{i,c}:V\to[j]$. For each edge color $c$ the certificate's global vertex label is the map $L_c:I\times V\to[j+1]$ given by

$$
L_c(i,u)=
\begin{cases}
j & \text{if }c\in P_i,\\
\ell_{i,c}(u) & \text{if }c\notin P_i.
\end{cases}
$$

Here $[j]=\{0,\ldots,j-1\}$ is included in $[j+1]$, and $j$ is the one extra label. For $L_c$ to witness $(j+1)$-colorability, its labels must differ at the ends of every $c$-edge. There is a separate vertex labeling for each **edge** color, not one proper labeling of the complete graph for all colors at once.

## Depends on

- [Palette block certificates and disjoint color classes](palette-block-certificates.md)

## Sources

- [Claimed statement: `PaletteBlockCertificate.globalLabel`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L1137-L1153)
