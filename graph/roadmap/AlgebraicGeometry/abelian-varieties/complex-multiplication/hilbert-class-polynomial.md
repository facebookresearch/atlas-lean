# Hilbert class polynomial of an imaginary quadratic order

For a negative discriminant $D < 0$ ($D \equiv 0, 1 \pmod{4}$), the Hilbert class polynomial $H_D(X)$ is the monic polynomial whose roots are the distinct $j$-invariants of complex elliptic curves with endomorphism ring isomorphic to the imaginary quadratic order $\mathcal{O}_D$.

Let $D < 0$ be an integer with $D \equiv 0 \text{ or } 1 \pmod{4}$, and let $\mathcal{O}_D = \mathbb{Z}[(D + \sqrt{D})/2]$ be the unique imaginary quadratic order of discriminant $D$. Let $\operatorname{Ell}_D(\mathbb{C})$ denote the finite set of $\mathbb{C}$-isomorphism classes of elliptic curves $E/\mathbb{C}$ whose endomorphism ring $\operatorname{End}(E)$ is isomorphic to $\mathcal{O}_D$; its cardinality equals the class number $h(D) = \#\mathrm{Cl}(\mathcal{O}_D)$.

The **Hilbert class polynomial** of discriminant $D$ is defined by

$$
H_D(X) = \prod_{E \in \operatorname{Ell}_D(\mathbb{C})} \bigl(X - j(E)\bigr) = \prod_{[\mathfrak{a}] \in \mathrm{Cl}(\mathcal{O}_D)} \bigl(X - j(\mathbb{C}/\mathfrak{a})\bigr),
$$

where $j(\tau)$ is the modular $j$-invariant. Equivalently, indexing by reduced primitive positive-definite binary quadratic forms $a x^2 + b x y + c y^2$ of discriminant $b^2 - 4ac = D$, the roots of $H_D(X)$ are $j((-b + \sqrt{D})/(2a))$.

For example, $H_{-3}(X) = X$, $H_{-4}(X) = X - 1728$, and $H_{-7}(X) = X + 3375$.

## Depends on

- [Degree of a singular modulus](../../../NumberTheory/algebraic-number-theory/quadratic-fields/finrank-adjoin-j-function-eq-gauss-class.md)

## Proof depends on

None.

## Sources

- D. A. Cox, *Primes of the Form $x^2 + ny^2$: Fermat, Class Field Theory, and Complex Multiplication*, 2nd ed., Wiley, 2013, [doi:10.1002/9781118400722](https://doi.org/10.1002/9781118400722), Section 13.A.
- J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in Mathematics 151, Springer, 1994, [doi:10.1007/978-1-4612-0851-8](https://doi.org/10.1007/978-1-4612-0851-8), Chapter II, Section 6.
