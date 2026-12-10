# Convexity of amoeba complement components

This page is about the complement of the amoeba of a nonzero complex Laurent polynomial $f$ in $\mathbb{R}^n$. It asks what shape the connected components of this complement have, and how they relate to the Laurent expansions of the function $1/f$.

Let $f \in \mathbb{C}[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$ be a nonzero Laurent polynomial over $\mathbb{C}$ equipped with the standard Archimedean absolute value $|\cdot|_\infty$, the usual modulus of a complex number. Write $(\mathbb{C}^\times)^n$ for the complex torus, the set of points of $\mathbb{C}^n$ whose coordinates are all nonzero. Write $V(f) \cap (\mathbb{C}^\times)^n = \{z \in (\mathbb{C}^\times)^n : f(z) = 0\}$ for the zero set of $f$ in the torus. The logarithm map $\operatorname{Log} : (\mathbb{C}^\times)^n \to \mathbb{R}^n$ is

$$\operatorname{Log}(z_1, \dots, z_n) = (\log|z_1|_\infty, \dots, \log|z_n|_\infty),$$

and the amoeba of $f$ is the closed subset

$$\mathcal{A}(f) = \operatorname{Log}\bigl(V(f) \cap (\mathbb{C}^\times)^n\bigr) \subseteq \mathbb{R}^n.$$

The function $1/f$ is the reciprocal of $f$. It is holomorphic on the torus outside $V(f)$. A Laurent expansion of $1/f$ is a Laurent series $\sum_{a \in \mathbb{Z}^n} c_a x^a$ that converges to $1/f$ on an open subset of $(\mathbb{C}^\times)^n$. Its logarithmic domain of convergence is the image under $\operatorname{Log}$ of the set of points of $(\mathbb{C}^\times)^n$ where the series converges.

**Theorem.** Every connected component of the complement $\mathbb{R}^n \setminus \mathcal{A}(f)$ is convex, being a logarithmic domain of convergence of a Laurent expansion of $1/f$.

## Depends on

- [Archimedean amoeba of a Laurent polynomial](archimedean-amoeba-of-a-laurent-polynomial.md)
- [Laurent polynomials](../../varieties-and-projective-geometry/tropical-varieties/laurent-poly.md)
- [Evaluation of a Laurent polynomial on the torus](../../varieties-and-projective-geometry/tropical-varieties/eval-torus.md)

## Proof depends on

None.

## Sources

- Israel M. Gelfand, Mikhail M. Kapranov, and Andrei V. Zelevinsky, *Discriminants, Resultants, and Multidimensional Determinants*, Birkhäuser, 1994 ([doi:10.1007/978-0-8176-4771-1](https://doi.org/10.1007/978-0-8176-4771-1)), Chapter 6, Section 1, Corollary 1.6.
- Diane Maclagan and Bernd Sturmfels, *Introduction to Tropical Geometry*, Graduate Studies in Mathematics 161, American Mathematical Society, 2015 ([doi:10.1090/gsm/161](https://doi.org/10.1090/gsm/161)), Section 1.4.
