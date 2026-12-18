# Kodaira–Akizuki–Nakano vanishing for positive line bundles on compact Kähler manifolds

For any positive holomorphic line bundle $L$ on a compact complex manifold $X$ of dimension $n$, the Bochner–Kodaira–Nakano identity implies $H^q(X, \Omega^p_X \otimes L) = 0$ for all $p + q > n$, and in particular Kodaira vanishing $H^q(X, K_X \otimes L) = 0$ for all $q > 0$, without assuming projectivity.

Let $X$ be a compact connected complex manifold of complex dimension $n \ge 1$, and let $L \to X$ be a **positive** holomorphic line bundle, meaning that $L$ admits a smooth Hermitian fiber metric $h$ whose Chern curvature $(1,1)$-form $\Theta(L, h) = -\partial\bar\partial \log h$ satisfies that $\omega = \frac{i}{2\pi}\Theta(L, h)$ is a Kähler form on $X$. Equip $X$ with the Kähler metric $\omega$, and let $\nabla = \nabla^{1,0} + \bar\partial_L$ be the Chern connection on $(L, h)$ with bundle-valued Laplacians $\Delta_{\nabla^{1,0}}$ and $\Delta_{\bar\partial_L}$.

1. **Bochner–Kodaira–Nakano identity.** On smooth $L$-valued forms $\mathcal{A}^{p,q}(X, L)$,

$$\Delta_{\bar\partial_L} = \Delta_{\nabla^{1,0}} + [i\Theta(L, h), \Lambda] = \Delta_{\nabla^{1,0}} + 2\pi [L_\omega, \Lambda],$$

where $[L_\omega, \Lambda]$ acts on $\mathcal{A}^{p,q}(X, L)$ as multiplication by $p + q - n$.
2. **Kodaira–Akizuki–Nakano vanishing theorem.** For every pair of integers $(p, q)$ with $p + q > n$ and every nonzero $L$-valued $(p,q)$-form $\alpha$, $(\Delta_{\bar\partial_L} \alpha, \alpha)_{L^2} \ge 2\pi (p + q - n) \|\alpha\|_{L^2}^2 > 0$, so $\mathcal{H}^{p,q}(X, L) = 0$ and therefore

$$H^q(X, \Omega^p_X \otimes L) = 0 \qquad (p + q > n).$$

In particular, setting $p = n$ yields **analytic Kodaira vanishing** $H^q(X, K_X \otimes L) = 0$ for all $q > 0$, and Serre duality gives $H^q(X, \Omega^p_X \otimes L^{-1}) = 0$ for all $p + q < n$.

## Depends on

- [Kähler identities](kahler-identities.md)
- [Hermitian Laplacians and the Dolbeault Hodge theorem](hermitian-laplacians-and-dolbeault-hodge-theorem.md)
- [Lefschetz operators and the $\mathfrak{sl}_2$-action on differential forms](kahler-lefschetz-operators-and-sl2-action.md)

## Proof depends on

- [Kähler identities](kahler-identities.md)
- [Hermitian Laplacians and the Dolbeault Hodge theorem](hermitian-laplacians-and-dolbeault-hodge-theorem.md)
- [Lefschetz operators and the $\mathfrak{sl}_2$-action on differential forms](kahler-lefschetz-operators-and-sl2-action.md)

## Sources

- D. Huybrechts, [*Complex Geometry: An Introduction*](https://doi.org/10.1007/b137952), Universitext, Springer, 2005, §5.2, Proposition 5.2.3 and Theorem 5.2.4.
- P. Griffiths and J. Harris, [*Principles of Algebraic Geometry*](https://doi.org/10.1002/9781118032527), Wiley Classics Library, 1994, Ch. 1, §2, pp. 154–156.
- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, I*](https://doi.org/10.1017/CBO9780511615344), Cambridge Studies in Advanced Mathematics 76, Cambridge University Press, 2002, §7.1.3, Theorem 7.10.
