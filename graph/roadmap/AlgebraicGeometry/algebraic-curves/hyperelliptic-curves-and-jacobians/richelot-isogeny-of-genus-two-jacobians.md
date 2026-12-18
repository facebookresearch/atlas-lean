# Richelot (2,2)-isogenies between Jacobians of genus-two curves

Given a maximal isotropic subgroup $G \cong (\mathbb{Z}/2\mathbb{Z})^2 \subset \mathrm{Jac}(C)[2]$ corresponding to a quadratic factorization $f(x) = G_1(x) G_2(x) G_3(x)$ of a genus-$2$ curve $C: y^2 = f(x)$, the quotient $\mathrm{Jac}(C)/G$ is explicitly computed by Richelot's formulas.

Let $k$ be a field with $\operatorname{char}(k) \neq 2$, and let $C/k : y^2 = f(x)$ be a smooth genus-$2$ curve where $\deg f \in \{5, 6\}$ factors over $k$ into three quadratic polynomials (one possibly of degree $1$, corresponding to a factor at $\infty$)

$$
f(x) = G_1(x)\, G_2(x)\, G_3(x), \qquad G_i(x) = g_{i,2} x^2 + g_{i,1} x + g_{i,0},
$$

encoding a maximal Weil-isotropic subgroup $G \cong (\mathbb{Z}/2\mathbb{Z})^2 \subset \mathrm{Jac}(C)[2]$. Define the determinant $\delta = \det(g_{i,j})_{1 \le i \le 3,\, 0 \le j \le 2}$ and the three Wronskians $H_1 = [G_2, G_3]$, $H_2 = [G_3, G_1]$, $H_3 = [G_1, G_2]$, where $[A, B] = A' B - A B'$.

1. **Generic (Jacobian) case ($\delta \neq 0$):** The quotient abelian surface $\mathrm{Jac}(C)/G$ is principally polarized and isomorphic to the Jacobian $\mathrm{Jac}(C')$ of the smooth genus-$2$ curve

$$
C' : \delta\, y^2 = H_1(x)\, H_2(x)\, H_3(x),
$$

with an explicit $(2,2)$-isogeny $\phi : \mathrm{Jac}(C) \to \mathrm{Jac}(C')$ of kernel $G$.
2. **Split (product of elliptic curves) case ($\delta = 0$):** The quotient $\mathrm{Jac}(C)/G$ splits as a product $E_1 \times E_2$ of two elliptic curves equipped with the product principal polarization.

## Depends on

- [Hyperelliptic curve and affine Weierstrass model](hyperelliptic-curve-and-weierstrass-model.md)
- [Jacobian of a smooth proper curve](../jacobians-of-curves/jacobian.md)

## Proof depends on

- [Jacobian of a smooth proper curve](../jacobians-of-curves/jacobian.md)

## Expansion

Decompose into: (1) correspondence between maximal Weil-isotropic $(\mathbb{Z}/2\mathbb{Z})^2$-subgroups of $\mathrm{Jac}(C)[2]$ and unordered splittings of the $6$ Weierstrass points into three pairs; (2) explicit correspondence curve in $C \times C'$ realizing the $(2,2)$-isogeny when $\delta \neq 0$; (3) degeneration to a product of two elliptic curves when $\delta = 0$.

## Sources

- J.-B. Bost and J.-F. Mestre, "Moyenne arithmético-géométrique et périodes des courbes de genre 1 et 2", *Gazette des Mathématiciens* **38** (1988), 36–64.
- B. Smith, "Isogenies and the discrete logarithm problem in Jacobians of genus 3 hyperelliptic curves", *Journal of Cryptology* **22** (2009), 505–529, [doi:10.1007/s00145-009-9040-7](https://doi.org/10.1007/s00145-009-9040-7), Section 3.
