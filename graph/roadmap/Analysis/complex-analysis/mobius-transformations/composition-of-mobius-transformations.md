# Composition of Möbius transformations

Let $f$ and $g$ be [Möbius transformations](linear-fractional-transformation.md) of the [extended complex plane](extended-complex-plane.md) $\hat{\mathbb{C}}$, with coefficients $a_1, b_1, c_1, d_1$ and $a_2, b_2, c_2, d_2$ in $\mathbb{C}$ satisfying $a_1 d_1 - b_1 c_1 \neq 0$ and $a_2 d_2 - b_2 c_2 \neq 0$, and coefficient matrices

$$M_f = \begin{bmatrix} a_1 & b_1 \\ c_1 & d_1 \end{bmatrix}, \qquad M_g = \begin{bmatrix} a_2 & b_2 \\ c_2 & d_2 \end{bmatrix}.$$

Then $f \circ g$ is a Möbius transformation of $\hat{\mathbb{C}}$, with coefficient matrix the product $M_f M_g$.

## Depends on

- [Extended complex plane](extended-complex-plane.md)
- [Linear fractional and Möbius transformations](linear-fractional-transformation.md)
- [A Möbius transformation is a bijection of the extended complex plane](mobius-transformation-of-the-extended-plane.md)

## Proof depends on

- [Matrix of a Möbius transformation on the projective line](matrix-of-a-mobius-transformation-on-the-projective-line.md)

## Expansion

The [Möbius group theorem](mobius-group.md) places closure under composition alongside the [inverse formula](inverse-of-a-mobius-transformation.md). The remaining proof step is to show that applying the projective actions of $M_g$ and then $M_f$ gives the action of $M_f M_g$ on every projective point.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=23), v1.10, §1.4, pp. 23–24, the sentence that every invertible $2 \times 2$ matrix corresponds to an LFT and the paragraph that LFTs form a group under composition (the Möbius group).
