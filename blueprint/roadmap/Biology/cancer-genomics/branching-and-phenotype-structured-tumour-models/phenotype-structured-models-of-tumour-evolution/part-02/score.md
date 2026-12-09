# Log-rank score of a gene set

For a binary mutation matrix $M$ over genes $G$ and $m$
patients sorted by survival time, censoring indicators $c$ and a set $S \subseteq G$ of genes,
with coverage indicator $x^S$ and $m_1 = \sum_j x^S_j$, the score of $S$ is

$$w(S) = \frac{V(x^S, c)}{\sqrt{m_1 (m - m_1)}}.$$

When $m_1 = 0$ or $m_1 = m$ the denominator is $0$ and the value is $0$ (division by zero is
zero), a convention: the source's formula is undefined there.

## Sources

- Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148), Section 2.1, the score $w(S) = V(x^S) / \sigma(x^S)$ with $\sigma(x^S) = \sqrt{m_1 (m - m_1)}$.
