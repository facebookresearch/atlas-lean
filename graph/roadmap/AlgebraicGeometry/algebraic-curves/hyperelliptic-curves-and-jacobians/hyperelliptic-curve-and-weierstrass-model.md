# Hyperelliptic curve and affine Weierstrass model

A hyperelliptic curve of genus $g \ge 2$ over a field $k$ is a smooth, projective, geometrically irreducible curve admitting a separable degree-two morphism to $\mathbb{P}^1$, presented in imaginary affine form by $y^2 + h(x)y = f(x)$.

Let $k$ be a field with algebraic closure $\bar{k}$. A **hyperelliptic curve** of genus $g \ge 2$ over $k$ is a smooth, projective, geometrically irreducible curve $C/k$ of genus $g$ admitting a finite separable morphism $\pi : C \to \mathbb{P}^1_k$ of degree $2$.

When $C$ has a $k$-rational Weierstrass point $\infty$ (ramified under $\pi$), $C$ is birationally equivalent to an **imaginary Weierstrass model**

$$
y^2 + h(x)y = f(x)
$$

with $f, h \in k[x]$, where $f$ is monic of degree $2g + 1$, $\deg h \le g$, and no point $(x, y) \in \bar{k}^2$ satisfies simultaneously $y^2 + h(x)y = f(x)$, $2y + h(x) = 0$, and $h'(x)y - f'(x) = 0$. When $\operatorname{char}(k) \neq 2$, completing the square reduces this to $y^2 = f(x)$ with $f$ squarefree of degree $2g + 1$ (imaginary model) or $2g + 2$ (real model, with two points at infinity). The hyperelliptic involution $\iota : (x, y) \mapsto (x, -y - h(x))$ fixes the Weierstrass points and induces negation on the Jacobian $\mathrm{Jac}(C)$.

## Depends on

- [Genus of a smooth proper curve](../jacobians-of-curves/genus.md)

## Proof depends on

None.

## Sources

- H. Cohen, G. Frey, R. Avanzi, C. Doche, T. Lange, K. Nguyen, and F. Vercauteren (eds.), *Handbook of Elliptic and Hyperelliptic Curve Cryptography*, Chapman & Hall/CRC, 2005, Chapter 4 (Definition 4.28 and Section 4.2.2).
- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, [doi:10.1017/CBO9781139012843](https://doi.org/10.1017/CBO9781139012843), Chapter 10, Definition 10.1.1.
