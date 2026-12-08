# Boundary formula for the cap product of singular chains and cochains: $\partial(\sigma \frown \varphi) = (-1)^l(\partial\sigma \frown \varphi - \sigma \frown \delta\varphi)$ for a cochain $\varphi$ of degree $l$

Let $X$ be a topological space, $R$ a commutative ring with identity, and $k \ge l \ge 0$ integers. For a singular $k$-simplex $\sigma\colon \Delta^k \to X$ and a singular cochain $\varphi \in C^l(X; R)$, let $\sigma \frown \varphi = \varphi(\sigma|[v_0, \dots, v_l])\, \sigma|[v_l, \dots, v_k] \in C_{k-l}(X; R)$ be their cap product, extended $R$-bilinearly to $C_k(X; R) \times C^l(X; R) \to C_{k-l}(X; R)$. A chain of degree less than the degree of the cochain has cap product $0$. Let $\partial$ be the singular boundary map and $\delta$ the singular coboundary map. Then

$$\partial(\sigma \frown \varphi) = (-1)^l\bigl(\partial\sigma \frown \varphi - \sigma \frown \delta\varphi\bigr)$$

in $C_{k-l-1}(X; R)$. By bilinearity, the same identity holds with $\sigma$ replaced by any chain $c \in C_k(X; R)$.

## Proof sketch

Expand all three terms using the definition of the singular boundary map and of the singular coboundary map, $\delta\varphi(\tau) = \varphi(\partial\tau)$. The terms $i = 0, \dots, l$ of $\partial\sigma \frown \varphi$ that delete a vertex among $v_0, \dots, v_{l+1}$ are exactly the terms $i = 0, \dots, l$ of $\sigma \frown \delta\varphi$, and they cancel in the difference. In particular the $i = l$ terms cancel. The $i = l+1$ term of $\sigma \frown \delta\varphi$, which carries the sign $-(-1)^{l+1}$ in the difference, gives $(-1)^l$ times the $i = l$ term of $\partial(\sigma \frown \varphi)$. The remaining terms $i \ge l+1$ of $\partial\sigma \frown \varphi$ give $(-1)^l$ times the other terms of $\partial(\sigma \frown \varphi)$. For $k = l$ both sides are $0$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Singular homology functor](../singular-homology-functor.md)
- [Singular chain complex functor](../singular-chain-complex-functor.md)
- [Singular cohomology with coefficients in an abelian group](../singular-cohomology-coefficients.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
