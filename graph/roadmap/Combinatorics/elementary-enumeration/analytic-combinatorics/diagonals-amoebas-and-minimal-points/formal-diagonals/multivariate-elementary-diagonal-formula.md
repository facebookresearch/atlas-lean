# Elementary diagonal representation at a separated algebraic branch

Let $g$ be a complex algebraic power series in $d\ge1$ variables that is holomorphic near the origin, and let $P\in\mathbb C[\boldsymbol x,y]$ satisfy $P(\boldsymbol x,g(\boldsymbol x))=0$. Suppose $x_d$ divides $g$ and $P=(y-g)^m U$ near the origin, where $m\ge1$ is an integer and $U$ is holomorphic with $U(\boldsymbol 0,0)\ne0$. Define $\sigma$ by substituting $x_d\mapsto yx_d$ and leaving the other variables unchanged, and set

$$R(\boldsymbol x,y)=\frac{y^2\,\sigma(\partial_yP)}{m\,\sigma(P)}.$$

Here $\partial_yP$ is the derivative in the last argument of $P$, taken before substitution. Then $g$ is the [elementary diagonal](../../../../riordan-arrays-transforms/holonomic-and-p-recursive-theory/lipshitz-diagonal-theorem.md) of $R$ in $x_d,y$: for each $\boldsymbol k\in\mathbb N^d$, $[\boldsymbol x^{\boldsymbol k}]g=[\boldsymbol x^{\boldsymbol k}y^{k_d}]R$, where $R$ is expanded at the origin.

## Furstenberg’s univariate specialization

Let $g(x)$ be a complex algebraic power series and $P\in\mathbb C[x,y]$ satisfy $P(x,g(x))=0$. If $g(0)=0$ and $\partial_yP(0,0)\ne0$, then $g$ is the main diagonal of $y^2(\partial_yP)(xy,y)/P(xy,y)$ expanded at the origin.

## Depends on

- [Directional diagonal of a formal power series](directional-diagonal.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded 2nd ed., Cambridge University Press, 2024, [Definition 2.28, p. 62, and Proposition 2.36, p. 65](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=65) (separated branch).
- Same edition, [Proposition 2.34 and its proof, p. 65](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=65) (Furstenberg’s formula).
