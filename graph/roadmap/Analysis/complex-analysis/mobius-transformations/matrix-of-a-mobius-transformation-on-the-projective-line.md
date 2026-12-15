# Matrix of a Möbius transformation on the projective line

Define the equivalence relation $\sim$ on $\mathbb{C}^2 \setminus \{0\}$ by $(z, w) \sim (z', w')$ if and only if $(z, w) = \lambda (z', w')$ for some $\lambda \in \mathbb{C} \setminus \{0\}$. The **complex projective line** is the quotient $\mathbb{CP}^1 = (\mathbb{C}^2 \setminus \{0\})/\sim$; its elements are the classes $[z:w]$, the complex lines through the origin in $\mathbb{C}^2$.

Let $\hat{\mathbb{C}}$ be the [extended complex plane](extended-complex-plane.md). Define $\Psi : \hat{\mathbb{C}} \to \mathbb{CP}^1$ by $\Psi(z) = [z:1]$ for $z \in \mathbb{C}$ and $\Psi(\infty) = [1:0]$.

Then $\Psi$ is a bijection. Moreover, let $f$ be the [Möbius transformation](mobius-transformation-of-the-extended-plane.md) of $\hat{\mathbb{C}}$ with coefficients $a, b, c, d \in \mathbb{C}$ with $ad - bc \neq 0$, and let

$$M = \begin{bmatrix} a & b \\ c & d \end{bmatrix}.$$

For every $[z:w] \in \mathbb{CP}^1$,

$$\Psi(f(\Psi^{-1}([z:w]))) = [az + bw : cz + dw],$$

i.e. $f$ corresponds to left multiplication by $M$ on $\mathbb{C}^2$.

## Depends on

- [Extended complex plane](extended-complex-plane.md)
- [A Möbius transformation is a bijection of the extended complex plane](mobius-transformation-of-the-extended-plane.md)

## Proof depends on

- Lebl §1.4: for $z \in \mathbb{C}$ with $cz + d \neq 0$ (or $z \in \mathbb{C}$ if $c = 0$), $\Psi(f(z)) = [(az + b)/(cz + d) : 1] = [az + b : cz + d]$; when $cz + d = 0$, $\Psi(f(z)) = \Psi(\infty) = [1:0] = [az + b : cz + d]$; for $[z:w]$ with $w \neq 0$, $[z:w] = [z/w : 1]$ gives $\Psi(f(\Psi^{-1}([z:w]))) = [az + bw : cz + dw]$, and the same equality holds when $w = 0$.

## Expansion

Prove that $\Psi$ is bijective.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=23), v1.10, §1.4, pp. 23–24, definition of $\mathbb{CP}^1$ as $(\mathbb{C}^2 \setminus \{0\})/\sim$, definition of $\Psi$, the exercise that $\Psi$ is bijective, and the computation of $\Psi \circ f$ and $\Psi \circ f \circ \Psi^{-1}$ with the coefficient matrix $M$, including the cases $cz + d = 0$ and $w = 0$.
