# Deuring's theorem on L-functions of CM elliptic curves

For an elliptic curve $E$ over $\mathbb{Q}$ with complex multiplication by the ring of integers $\mathcal{O}_K$ of an imaginary quadratic field $K$, the Hasse–Weil $L$-function $L(E, s)$ coincides with the Hecke $L$-function $L(\psi_E, s)$ of an algebraic Grössencharakter $\psi_E$ of $K$.

Let $E$ be an elliptic curve over $\mathbb{Q}$ with complex multiplication by the maximal order $\mathcal{O}_K$ of an imaginary quadratic field $K$, meaning $\operatorname{End}_{\bar{\mathbb{Q}}}(E) \cong \mathcal{O}_K$ (which forces $K$ to have class number $1$; curves over $\mathbb{Q}$ with CM by a non-maximal order in $K$ are $\mathbb{Q}$-isogenous to an $\mathcal{O}_K$-CM curve and share the same $L$-function). Then there exists an algebraic Hecke character $\psi_E$ on $\mathbb{A}_K^\times / K^\times$ of conductor $\mathfrak{f}$ supported on the bad primes of $E$, normalized on principal ideals by $\psi_E((\alpha)) = \alpha$ whenever $\alpha \equiv 1 \pmod{\mathfrak{f}}$, such that on the half-plane $\operatorname{Re}(s) > \frac{3}{2}$ (and hence on all of $\mathbb{C}$ by analytic continuation)

$$
L(E, s) = L(\psi_E, s).
$$

In particular, for every rational prime $p$ of good reduction for $E$, $a_p(E) = 0$ if $p$ is inert in $K$, and $a_p(E) = \psi_E(\mathfrak{p}) + \psi_E(\bar{\mathfrak{p}})$ if $p\mathcal{O}_K = \mathfrak{p}\bar{\mathfrak{p}}$ splits in $K$.

## Expansion

Decompose the proof following Silverman ATAEC Chapter II, §10:

- construction of the Grössencharakter $\psi_E$ from the Galois action on torsion points via the main theorem of complex multiplication (Silverman ATAEC Theorem II.9.2 and §II.10);
- verification that $\psi_E(\mathfrak{p})$ acts as the Frobenius endomorphism of the reduced curve $\tilde{E}$ modulo $\mathfrak{p}$ at every prime of good reduction, matching the local Euler factor $L_p(E, p^{-s})$ at split and inert good primes;
- matching of the bad-reduction Euler factors (all bad primes of a CM curve over $\mathbb{Q}$ have additive reduction, since $j(E) \in \mathbb{Z}$, so $L_p(E, T) = 1$ matches the ramified Hecke factors).

## Depends on

- [Absolute convergence of the Hasse–Weil L-function for Re(s) > 3/2](../l-function-and-parity/hasse-weil-l-function-convergence.md), for the Hasse–Weil $L$-function $L(E, s)$ on $\operatorname{Re}(s) > 3/2$
- [Functional equation of Hecke L-functions](../../../zeta-l-functions/dirichlet-l-functions/hecke-l-function-functional-equation.md), for Hecke $L$-functions and their continuation
- [Main theorem of complex multiplication for elliptic curves](../../../algebraic-number-theory/adeles-class-field-theory/hilbert-class-field/main-theorem-of-complex-multiplication.md), for complex multiplication of elliptic curves

## Proof depends on

- [Main theorem of complex multiplication for elliptic curves](../../../algebraic-number-theory/adeles-class-field-theory/hilbert-class-field/main-theorem-of-complex-multiplication.md), relating the Galois action on torsion to the idelic Artin map
- [Functional equation of Hecke L-functions](../../../zeta-l-functions/dirichlet-l-functions/hecke-l-function-functional-equation.md), for analytic continuation of $L(\psi_E, s)$
- [The L-function of a Weierstrass curve over a number field is multiplicative](../../../../AlgebraicGeometry/elliptic-curves/l-functions-of-elliptic-curves/is-multiplicative-lfunction.md), for comparing Euler products term by term

## Sources

- Joseph H. Silverman, [*Advanced Topics in the Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-1-4612-0851-8), GTM 151, Springer, 1994, Chapter II, §10, Theorem II.10.5 and Remark II.10.5.1, pp. 174–178.
