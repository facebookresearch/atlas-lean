# Periodicity of a holomorphic function on a strip from the real line

Let $a > 0$ and let $F$ be [holomorphic](../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md) on the strip $S_a = \{z \in \mathbb{C} : |\operatorname{Im} z| < a\}$. If $F(x + 1) = F(x)$ for every real $x$, then $F(z + 1) = F(z)$ for every $z \in S_a$.

Here $z + 1 \in S_a$ whenever $z \in S_a$, since the shift does not change the imaginary part.

## Depends on

- [Holomorphic function](../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Identity theorem for analytic functions](../../../complex-analysis/cauchy-theory/identity-theorem-for-analytic-functions.md)
- [Holomorphic maps of several complex variables are analytic](../../../complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-of-differentiable-on.md)

## Sources

- Derived here from the identity principle in M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), open textbook, <https://matthbeck.github.io/papers/complex.pdf>: §8.2, Corollary 8.2.3, p. 126, applied on the region $S_a$ (a connected open set, Definition 1.4.8, p. 13) to $F$ and $z \mapsto F(z + 1)$, which agree at the points $1/k$, $k \ge 1$, converging to $0 \in S_a$.
