# Linear hull for fixed binary rounds

The endpoint correlation is a sum of signed trail contributions over every internal mask sequence. The rounds are fixed before computing any coefficient; there is no expectation over keys.

Let $n,r\ge1$, $V=\mathbb F_2^n$, and let $R_1,\ldots,R_r:V\to V$ be fixed round permutations (any key additions are part of the chosen maps). Fix $u_0,u_r\in V$. For each internal sequence $(u_1,\ldots,u_{r-1})\in V^{r-1}$ its contribution is the rational number $\prod_{i=1}^r C_{R_i}(u_{i-1},u_i)$. With input masks indexing the first argument,

$$
C_{R_r\circ\cdots\circ R_1}(u_0,u_r)=\sum_{(u_1,\ldots,u_{r-1})\in V^{r-1}}\ \prod_{i=1}^r C_{R_i}(u_{i-1},u_i).
$$

For $r=1$ the internal sequence is empty and there is one term, not an empty sum. The contributions need not be nonnegative; replacing them by absolute values or keeping only the largest is a different quantity.

## Expansion

Statement prerequisites:

- [Signed mask-correlation matrix of a binary map](signed-mask-correlation-matrix.md)

Proof prerequisites:

- [Signed mask-correlation matrix of a binary map](signed-mask-correlation-matrix.md)
- [Composition of signed mask-correlation matrices](correlation-matrix-composition.md)

## Sources

- [Joan Daemen, René Govaerts and Joos Vandewalle, “Correlation Matrices”](https://doi.org/10.1007/3-540-60590-8_21), §6.1, (26)–(29) for fixed rounds; §§6.2–6.3, (30)–(31) for signed trail contributions.
- [Joan Daemen, *Cipher and Hash Function Design*](https://cs.ru.nl/~joan/papers/JDA_Thesis_1995.pdf), §5.5.1, “Fixed key”, (5.53)–(5.56), gives the matrix product and trail sum in open text.
