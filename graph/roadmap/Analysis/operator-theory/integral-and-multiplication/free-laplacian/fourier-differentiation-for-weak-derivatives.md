# Fourier differentiation identity for $L^2$ weak derivatives

Let $n \ge 1$ and $r \in \mathbb N_0$, and let $\mathcal F$ be the unitary Fourier transform on complex [$L^2(\mathbb R^n)$](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) with phase $e^{-ix \cdot \xi}$. A function $u \in L^2(\mathbb R^n)$ has [weak derivatives](../../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md) $\partial^\alpha u \in L^2(\mathbb R^n)$ for every multi-index $\alpha$ with $|\alpha| \le r$ if and only if $|\xi|^r \widehat u(\xi) \in L^2(\mathbb R^n)$; when this holds, every multi-index $\alpha$ with $|\alpha| \le r$ satisfies

$$\widehat{\partial^\alpha u}(\xi) = (i\xi)^\alpha \widehat u(\xi).$$

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Weak derivative of order `m` on a set](../../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)
- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)

## Proof depends on

- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Fourier transform on the Schwartz space](../../../harmonic-analysis/fourier-transform/fourier-transform-clm.md)
- [Schwartz functions and their seminorm topology](../../../distributions/tempered-distributions/definitions-and-examples/schwartz-space.md)
- [Is Test Function](../../../partial-differential-equations/viscous-dispersive-and-kinetic-evolution/is-test-function.md)

## Expansion

- Prove that for every [Schwartz function](../../../distributions/tempered-distributions/definitions-and-examples/schwartz-space.md) $u \in \mathcal S(\mathbb R^n)$ and every multi-index $\alpha$, $\widehat{\partial^\alpha u}(\xi) = (i\xi)^\alpha \widehat u(\xi)$ (Teschl, 2014, Section 7.1, Lemma 7.1, p. 187).
- Prove that for every $u \in L^2(\mathbb R^n)$ with $|\xi|^r \widehat u(\xi) \in L^2(\mathbb R^n)$ and every multi-index $\alpha$ with $|\alpha| \le r$, the function $h_\alpha = \mathcal F^{-1}((i\xi)^\alpha \widehat u)$ belongs to $L^2(\mathbb R^n)$ (stated without proof in Teschl, 2014, Section 7.2, Equation (7.21), p. 195).
- Prove that for every $u$ with $|\xi|^r \widehat u \in L^2(\mathbb R^n)$ and every [test function](../../../partial-differential-equations/viscous-dispersive-and-kinetic-evolution/is-test-function.md) $\phi \in C_c^\infty(\mathbb R^n)$, $\int_{\mathbb R^n} \phi(x) h_\alpha(x)\, dx = (-1)^{|\alpha|} \int_{\mathbb R^n} (\partial^\alpha \phi)(x) u(x)\, dx$ (Teschl, 2014, Section 7.2, Equations (7.22)–(7.23), p. 195).
- Prove that if $u \in L^2(\mathbb R^n)$ has weak derivatives $\partial^\alpha u \in L^2(\mathbb R^n)$ for all $|\alpha| \le r$, then $\langle \widehat\phi, \widehat{\partial^\alpha u} \rangle = \langle \widehat\phi, (i\xi)^\alpha \widehat u \rangle$ for every test function $\phi \in C_c^\infty(\mathbb R^n)$ (stated without proof in Teschl, 2014, Section 7.2, Equation (7.23), p. 195).
- Prove that for every $\xi \in \mathbb R^n$ and $r \in \mathbb N_0$, $|\xi|^{2r} \le C_r \sum_{|\alpha| \le r} |\xi^\alpha|^2$ for a constant $C_r > 0$ depending only on $n$ and $r$ (stated without proof in Teschl, 2014, Section 7.2, Equation (7.24), p. 195).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, Section 7.2, Equations (7.19)–(7.24), pp. 194–195.
- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., online edition posted with the permission of the AMS (PDF of 13 March 2018), read (SHA-256 ee2cfd1c9fdc41ef5a585ef8e9657dc632f92b557aeb9c052afe5164a02a2917).
