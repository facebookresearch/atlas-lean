# Archimedean amoeba of a complex Laurent polynomial

The amoeba $\mathcal{A}(f) \subseteq \mathbb{R}^n$ of a nonzero complex Laurent polynomial $f \in \mathbb{C}[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$ is the image of its zero set in $(\mathbb{C}^\times)^n$ under the coordinatewise logarithm of the Archimedean modulus.

Let $f \in \mathbb{C}[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$ be a nonzero Laurent polynomial over $\mathbb{C}$ equipped with the standard Archimedean absolute value $|\cdot|_\infty$. Define the logarithm map $\operatorname{Log} : (\mathbb{C}^\times)^n \to \mathbb{R}^n$ by

$$\operatorname{Log}(z_1, \dots, z_n) = (\log|z_1|_\infty, \dots, \log|z_n|_\infty).$$

The **(Archimedean) amoeba** of $f$ (or of any subvariety $X \subseteq (\mathbb{C}^\times)^n$) is the closed subset

$$\mathcal{A}(f) = \operatorname{Log}\bigl(V(f) \cap (\mathbb{C}^\times)^n\bigr) \subseteq \mathbb{R}^n.$$

Every connected component of the complement $\mathbb{R}^n \setminus \mathcal{A}(f)$ is convex, being a logarithmic domain of convergence of a Laurent expansion of $1/f$. Moreover, because the Archimedean absolute value satisfies only the ordinary triangle inequality $|a + b|_\infty \le |a|_\infty + |b|_\infty$ rather than the ultrametric inequality, for $n \ge 2$ and non-monomial $f$ the amoeba $\mathcal{A}(f)$ generally has nonempty interior rather than collapsing to a lower-dimensional polyhedral complex.

## Depends on

- [Laurent polynomials](../../varieties-and-projective-geometry/tropical-varieties/laurent-poly.md)
- [Evaluation of a Laurent polynomial on the torus](../../varieties-and-projective-geometry/tropical-varieties/eval-torus.md)

## Proof depends on

None.

## Sources

- Israel M. Gelfand, Mikhail M. Kapranov, and Andrei V. Zelevinsky, *Discriminants, Resultants, and Multidimensional Determinants*, Birkhäuser, 1994 ([doi:10.1007/978-0-8176-4771-1](https://doi.org/10.1007/978-0-8176-4771-1)), Chapter 6, Section 1, Definition 1.1 and Corollary 1.6, pp. 194–197.
- Diane Maclagan and Bernd Sturmfels, *Introduction to Tropical Geometry*, Graduate Studies in Mathematics 161, American Mathematical Society, 2015 ([doi:10.1090/gsm/161](https://doi.org/10.1090/gsm/161)), Section 1.4, pp. 17–19.
