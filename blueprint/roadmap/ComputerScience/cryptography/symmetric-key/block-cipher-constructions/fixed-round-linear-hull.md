# Linear hull for fixed binary rounds

The endpoint correlation is a sum of signed trail contributions over every internal mask sequence. The rounds are fixed before computing any coefficient; there is no expectation over keys.

Let $n,r\ge1$, $V=\mathbb F_2^n$, and let $R_1,\ldots,R_r:V\to V$ be fixed round permutations (any key additions are part of the chosen maps). Fix $u_0,u_r\in V$. For each internal sequence $(u_1,\ldots,u_{r-1})\in V^{r-1}$ its contribution is the rational number $\prod_{i=1}^r C_{R_i}(u_{i-1},u_i)$. With input masks indexing the first argument,

$$
C_{R_r\circ\cdots\circ R_1}(u_0,u_r)=\sum_{(u_1,\ldots,u_{r-1})\in V^{r-1}}\ \prod_{i=1}^r C_{R_i}(u_{i-1},u_i).
$$

For $r=1$ the internal sequence is empty and there is one term, not an empty sum. The contributions need not be nonnegative; replacing them by absolute values or keeping only the largest is a different quantity.

## Depends on

- [Signed mask-correlation matrix of a binary map](signed-mask-correlation-matrix.md)

## Proof depends on

- [Signed mask-correlation matrix of a binary map](signed-mask-correlation-matrix.md)
- [Composition of signed mask-correlation matrices](correlation-matrix-composition.md)

## Sources

- [Joan Daemen, René Govaerts and Joos Vandewalle, “Correlation Matrices”](https://doi.org/10.1007/3-540-60590-8_21), §6.1, equations (26)–(29), for a fixed succession of round maps.
