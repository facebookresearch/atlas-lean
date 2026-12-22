# Jakobsen–Knudsen interpolation attack on low-degree algebraic ciphers

If an iterated cipher or permutation over a finite field $\mathbb{F}_q$ evaluates as a univariate polynomial of degree $D < q - 1$, then $D + 1$ distinct plaintext-ciphertext pairs suffice to reconstruct the exact polynomial via Lagrange interpolation.

Let $\mathbb{F}_q$ be a finite field and let $E_k : \mathbb{F}_q \to \mathbb{F}_q$ be a keyed permutation or encryption map (with fixed unknown key $k$) whose functional representation as a univariate polynomial in $\mathbb{F}_q[X]$ has degree at most $D < q - 1$.

**Theorem (Jakobsen–Knudsen, 1997).**

1. **Global polynomial recovery:** Given $D + 1$ distinct plaintext-ciphertext pairs $(x_0, y_0), \dots, (x_D, y_D) \in \mathbb{F}_q^2$ with $y_i = E_k(x_i)$, the unique Lagrange interpolant

$$
P(X) = \sum_{i=0}^D y_i \prod_{\substack{0 \le j \le D \\ j \neq i}} \frac{X - x_j}{x_i - x_j} \in \mathbb{F}_q[X]
$$

equals $E_k(X)$ identically as a polynomial in $\mathbb{F}_q[X]$, enabling universal forgery/encryption on all unqueried inputs without recovering $k$.
2. **Meet-in-the-middle polynomial recovery:** Suppose $E_k = G_{k_{\mathrm{out}}} \circ F_{k_{\mathrm{in}}}$ where $F_{k_{\mathrm{in}}}(X) = \sum_{j=0}^{D_1} a_j X^j$ has degree $D_1 \ge 1$ and $G_{k_{\mathrm{out}}}^{-1}(Y) = \sum_{r=0}^{D_2} b_r Y^r$ has degree $D_2 \ge 1$. Merging the two constant terms into a single constant $c_0 = a_0 - b_0$ gives the equation

$$
c_0 + \sum_{j=1}^{D_1} a_j x_i^j - \sum_{r=1}^{D_2} b_r y_i^r = 0
$$

in $D_1 + D_2 + 1$ unknowns $(c_0, a_1, \dots, a_{D_1}, b_1, \dots, b_{D_2})$. Normalizing one nonzero coefficient (for instance $b_{D_2} = 1$, leaving $D_1 + D_2$ affine unknowns) recovers the relation $F(x) = G^{-1}(y)$ up to a nonzero scalar factor using $O(D_1 + D_2)$ pairs, provided that the equations of the pairs used have rank $D_1 + D_2$ (a condition that the source leaves unstated).

## Proof sketch

For (1), both $P(X)$ and the true univariate representation $E_k(X)$ have degree at most $D$ in $\mathbb{F}_q[X]$ and agree at all $D + 1$ distinct points $x_0, \dots, x_D \in \mathbb{F}_q$. Because $\mathbb{F}_q$ is a field, their difference $P(X) - E_k(X)$ has degree at most $D$ and at least $D + 1$ distinct roots, forcing $P(X) = E_k(X)$ identically. For (2), merging $a_0 - b_0$ into a single constant $c_0$ eliminates the trivial constant-shift solution $(a_0, b_0) = (1, 1)$ and leaves $D_1 + D_2 + 1$ homogeneous coefficients; normalizing one leading coefficient (such as $b_{D_2} = 1$) gives an inhomogeneous linear system of $D_1 + D_2$ unknowns solvable via Gaussian elimination from $D_1 + D_2$ linearly independent pairs (with one extra pair testing the solution).

## Depends on

- [Lagrange interpolation over a field](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/lagrange-interpolation-over-a-field.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Proof depends on

- [Lagrange interpolation over a field](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/lagrange-interpolation-over-a-field.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Sources

- T. Jakobsen and L. R. Knudsen, "The Interpolation Attack on Block Ciphers", *FSE 1997*, LNCS 1267, Springer, 1997, Section 3 (equation (6)), Section 3.1 (Theorem 2) and Section 3.3 (equation (7)) ([DOI 10.1007/BFb0052332](https://doi.org/10.1007/BFb0052332)).
