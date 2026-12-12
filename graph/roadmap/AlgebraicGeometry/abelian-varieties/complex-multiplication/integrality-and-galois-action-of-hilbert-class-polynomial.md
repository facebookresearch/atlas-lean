# Integrality and ring-class-field generation of the Hilbert class polynomial

For every negative discriminant $D < 0$ ($D \equiv 0, 1 \pmod{4}$), the Hilbert class polynomial $H_D(X)$ lies in $\mathbb{Z}[X]$, is irreducible over $K = \mathbb{Q}(\sqrt{D})$ (and hence over $\mathbb{Q}$), and its splitting field over $K$ is the ring class field of $\mathcal{O}_D$.

Let $D < 0$ be an integer with $D \equiv 0 \text{ or } 1 \pmod{4}$, let $\mathcal{O}_D$ be the imaginary quadratic order of discriminant $D$ inside $K = \mathbb{Q}(\sqrt{D})$, and let $H_D(X)$ be its Hilbert class polynomial. Then:

1. **Integrality:** Every root $j(E)$ ($E \in \operatorname{Ell}_D(\mathbb{C})$) is an algebraic integer, so $H_D(X) \in \mathbb{Z}[X]$.
2. **Irreducibility and Galois action:** $H_D(X)$ is irreducible over $K$ (and hence over $\mathbb{Q}$) of degree $h(D) = \#\mathrm{Cl}(\mathcal{O}_D)$. For any root $j_0 = j(\mathbb{C}/\mathfrak{a})$, the field $L = K(j_0)$ is the **ring class field** of $\mathcal{O}_D$ (the Hilbert class field of $K$ when $D$ is fundamental), and the Artin map identifies $\mathrm{Cl}(\mathcal{O}_D) \xrightarrow{\sim} \operatorname{Gal}(L/K)$ via

$$
\sigma_{[\mathfrak{b}]}\!\left(j(\mathbb{C}/\mathfrak{a})\right) = j\!\left(\mathbb{C}/(\mathfrak{b}^{-1}\mathfrak{a})\right).
$$

3. **Reduction modulo splitting primes:** If a prime $p$ satisfies $4p = t^2 - v^2 D$ for integers $t, v$ with $p \nmid v$ (so $p$ splits completely in $L$), then $H_D(X) \bmod p$ splits into $h(D)$ distinct linear factors over $\mathbb{F}_p$, whose roots are precisely the $j$-invariants of ordinary elliptic curves over $\mathbb{F}_p$ with endomorphism ring $\mathcal{O}_D$.

## Depends on

- [Hilbert class polynomial of an imaginary quadratic order](hilbert-class-polynomial.md)
- [Degree of a singular modulus](../../../NumberTheory/algebraic-number-theory/quadratic-fields/finrank-adjoin-j-function-eq-gauss-class.md)

## Proof depends on

- [Hilbert class polynomial of an imaginary quadratic order](hilbert-class-polynomial.md)
- [Degree of a singular modulus](../../../NumberTheory/algebraic-number-theory/quadratic-fields/finrank-adjoin-j-function-eq-gauss-class.md)

## Expansion

Break down into: (1) integrality of singular moduli from monic modular polynomials $\Phi_m(X, X)$ (Deuring's criterion); (2) Shimura reciprocity / main theorem of CM for the $\mathrm{Cl}(\mathcal{O}_D)$-action on $\operatorname{Ell}_D(\mathbb{C})$; (3) Deuring lifting theorem connecting roots of $H_D(X) \bmod p$ to ordinary elliptic curves over $\mathbb{F}_p$ with endomorphism ring $\mathcal{O}_D$.

## Sources

- D. A. Cox, *Primes of the Form $x^2 + ny^2$*, 2nd ed., Wiley, 2013, [doi:10.1002/9781118400722](https://doi.org/10.1002/9781118400722), Theorem 11.1, Theorem 13.2, and Theorem 13.14.
- J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Springer, 1994, [doi:10.1007/978-1-4612-0851-8](https://doi.org/10.1007/978-1-4612-0851-8), Chapter II, Theorems 4.3, 6.1, and 6.4.
