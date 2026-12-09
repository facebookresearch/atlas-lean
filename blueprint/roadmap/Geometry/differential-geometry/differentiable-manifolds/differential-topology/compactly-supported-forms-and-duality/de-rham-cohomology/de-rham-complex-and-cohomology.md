# De Rham complex and de Rham cohomology

On a smooth finite-dimensional manifold $M$ without boundary, the exterior derivative $d : \Omega^k(M) \to \Omega^{k+1}(M)$ satisfies $d^2 = 0$, defining the ordinary de Rham cohomology $H^k_{\mathrm{dR}}(M)$ and the compactly supported de Rham cohomology $H^k_{c,\mathrm{dR}}(M)$.

Let $M$ be a Hausdorff, second-countable smooth real manifold without boundary of dimension $n \ge 0$. Let $\Omega^k(M)$ denote the real vector space of smooth differential $k$-forms on $M$ (with $\Omega^k(M) = 0$ for $k < 0$ or $k > n$), and let $\Omega_c^k(M) \subseteq \Omega^k(M)$ be the subspace of smooth $k$-forms with compact support.

The exterior derivative $d : \Omega^k(M) \to \Omega^{k+1}(M)$ satisfies $d \circ d = 0$ and preserves compact support. The $k$-th **de Rham cohomology** and **compactly supported de Rham cohomology** groups are the quotient real vector spaces

$$H^k_{\mathrm{dR}}(M) = \frac{\ker(d : \Omega^k(M) \to \Omega^{k+1}(M))}{\operatorname{im}(d : \Omega^{k-1}(M) \to \Omega^k(M))}, \qquad H^k_{c,\mathrm{dR}}(M) = \frac{\ker(d : \Omega_c^k(M) \to \Omega_c^{k+1}(M))}{\operatorname{im}(d : \Omega_c^{k-1}(M) \to \Omega_c^k(M))}.$$

The wedge product induces a graded-commutative associative $\mathbb{R}$-algebra structure on $H^*_{\mathrm{dR}}(M)$, functorial contravariantly under smooth maps $f : M \to N$ via pullback $f^*$.

## Depends on

- [Proper pullback and gluing by zero](../proper-pullback-and-gluing-by-zero.md)

## Proof depends on

- [Proper pullback and gluing by zero](../proper-pullback-and-gluing-by-zero.md)

## Sources

- R. Bott and L. W. Tu, [*Differential Forms in Algebraic Topology*](https://doi.org/10.1007/978-1-4757-3951-0), Springer GTM 82, 1982, Ch. I, §1, pp. 14–19.
- J. M. Lee, [*Introduction to Smooth Manifolds*](https://doi.org/10.1007/978-1-4419-9982-5), 2nd ed., Springer GTM 218, 2013, Ch. 17, pp. 440–444.
