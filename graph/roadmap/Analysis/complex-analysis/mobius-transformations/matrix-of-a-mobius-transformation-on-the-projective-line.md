# Matrix of a Möbius transformation on the projective line

Let $\mathbb{CP}^1$ be the complex projective line and $\Psi : \hat{\mathbb{C}} \to \mathbb{CP}^1$ the [bijection](extended-plane-to-projective-line-bijection.md) with $\Psi(z) = [z:1]$ for $z \in \mathbb{C}$ and $\Psi(\infty) = [1:0]$. Let $f$ be the [Möbius transformation](mobius-transformation-of-the-extended-plane.md) of $\hat{\mathbb{C}}$ with coefficients $a, b, c, d \in \mathbb{C}$ with $ad - bc \neq 0$, and let

$$M = \begin{bmatrix} a & b \\ c & d \end{bmatrix}.$$

For every $[z:w] \in \mathbb{CP}^1$,

$$\Psi(f(\Psi^{-1}([z:w]))) = [az + bw : cz + dw],$$

the class of the vector $M \begin{bmatrix} z \\ w \end{bmatrix}$.

## Depends on

- [Extended complex plane](extended-complex-plane.md)
- [Bijection from the extended complex plane to the complex projective line](extended-plane-to-projective-line-bijection.md)
- [A Möbius transformation is a bijection of the extended complex plane](mobius-transformation-of-the-extended-plane.md)

## Expansion

Define the complex projective line $\mathbb{CP}^1$ (Lebl, §1.4).

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=23), v1.10, §1.4, pp. 23–24, the computation of $\Psi \circ f$ and $\Psi \circ f \circ \Psi^{-1}$ with the coefficient matrix $M$, including the cases $cz + d = 0$ and $w = 0$.
