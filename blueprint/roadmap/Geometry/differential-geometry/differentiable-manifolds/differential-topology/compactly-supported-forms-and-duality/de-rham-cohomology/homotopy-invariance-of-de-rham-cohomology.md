# Homotopy invariance of de Rham cohomology

Smoothly homotopic maps between smooth manifolds induce identical pullback homomorphisms on de Rham cohomology. Consequently, any smooth homotopy equivalence induces an isomorphism of de Rham cohomology rings, and contractible manifolds have trivial cohomology in positive degrees.

Let $M$ and $N$ be smooth finite-dimensional manifolds without boundary, and let $f_0, f_1 : M \to N$ be smooth maps connected by a smooth homotopy $H : M \times [0, 1] \to N$ with $H(\cdot, 0) = f_0$ and $H(\cdot, 1) = f_1$.

1. There exists a linear cochain homotopy operator $K : \Omega^k(M \times [0, 1]) \to \Omega^{k-1}(M)$ (integration along the fiber $[0, 1]$) satisfying $d K + K d = i_1^* - i_0^*$, where $i_t(x) = (x, t)$.
2. Therefore $f_1^* \omega - f_0^* \omega = d(K H^* \omega) + K(H^* d\omega)$ for every $\omega \in \Omega^k(N)$, so $f_0^* = f_1^* : H^k_{\mathrm{dR}}(N) \to H^k_{\mathrm{dR}}(M)$ for all $k \ge 0$.
3. Analogously, properly homotopic smooth maps induce identical pullbacks on compactly supported cohomology $H^k_{c,\mathrm{dR}}$.

## Depends on

- [De Rham complex and de Rham cohomology](de-rham-complex-and-cohomology.md)

## Proof depends on

- [De Rham complex and de Rham cohomology](de-rham-complex-and-cohomology.md)
- [Proper pullback and gluing by zero](../proper-pullback-and-gluing-by-zero.md)

## Sources

- R. Bott and L. W. Tu, [*Differential Forms in Algebraic Topology*](https://doi.org/10.1007/978-1-4757-3951-0), Springer GTM 82, 1982, Ch. I, §4, Corollary 4.1.2, pp. 34–38.
- J. M. Lee, [*Introduction to Smooth Manifolds*](https://doi.org/10.1007/978-1-4419-9982-5), 2nd ed., Springer GTM 218, 2013, Ch. 17, Theorem 17.11, pp. 446–448.
