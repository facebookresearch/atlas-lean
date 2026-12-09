# Archimedean amoeba of a Laurent polynomial

This page defines the Archimedean amoeba of a nonzero complex Laurent polynomial. The amoeba is the subset of $\mathbb{R}^n$ that comes from the zeros of the polynomial in the complex torus when you take the logarithm of the modulus of each coordinate.

Let $f \in \mathbb{C}[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$ be a nonzero Laurent polynomial over $\mathbb{C}$ equipped with the standard Archimedean absolute value $|\cdot|_\infty$, the usual modulus of a complex number. Write $(\mathbb{C}^\times)^n$ for the complex torus, the set of points of $\mathbb{C}^n$ whose coordinates are all nonzero. Write $V(f) \cap (\mathbb{C}^\times)^n = \{z \in (\mathbb{C}^\times)^n : f(z) = 0\}$ for the zero set of $f$ in the torus. Define the logarithm map $\operatorname{Log} : (\mathbb{C}^\times)^n \to \mathbb{R}^n$ by

$$\operatorname{Log}(z_1, \dots, z_n) = (\log|z_1|_\infty, \dots, \log|z_n|_\infty).$$

**Definition.** The **(Archimedean) amoeba** of $f$ (or of any subvariety $X \subseteq (\mathbb{C}^\times)^n$) is the closed subset

$$\mathcal{A}(f) = \operatorname{Log}\bigl(V(f) \cap (\mathbb{C}^\times)^n\bigr) \subseteq \mathbb{R}^n.$$

## Depends on

- [Laurent polynomials](../../varieties-and-projective-geometry/tropical-varieties/laurent-poly.md)
- [Evaluation of a Laurent polynomial on the torus](../../varieties-and-projective-geometry/tropical-varieties/eval-torus.md)

## Proof depends on

None.

## Sources

- Israel M. Gelfand, Mikhail M. Kapranov, and Andrei V. Zelevinsky, *Discriminants, Resultants, and Multidimensional Determinants*, Birkhäuser, 1994 ([doi:10.1007/978-0-8176-4771-1](https://doi.org/10.1007/978-0-8176-4771-1)), Chapter 6, Section 1, Definition 1.1.
- Diane Maclagan and Bernd Sturmfels, *Introduction to Tropical Geometry*, Graduate Studies in Mathematics 161, American Mathematical Society, 2015 ([doi:10.1090/gsm/161](https://doi.org/10.1090/gsm/161)), Section 1.4.
