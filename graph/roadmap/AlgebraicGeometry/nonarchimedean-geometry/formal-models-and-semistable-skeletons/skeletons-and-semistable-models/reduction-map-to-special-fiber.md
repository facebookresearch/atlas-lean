# Reduction map to the special fiber

The reduction map $\operatorname{red}_{\mathfrak{X}} : \mathfrak{X}_\eta \to \mathfrak{X}_s$ sends each point of the Berkovich generic fiber of an admissible formal model $\mathfrak{X}$ to the center of its bounded multiplicative seminorm on the special fiber.

Let $\mathfrak{X}$ be an admissible formal scheme over $R = k^\circ$ with generic fiber $\mathfrak{X}_\eta$ and special fiber $\mathfrak{X}_s = \mathfrak{X} \times_R \tilde{k}$.

On an affine formal open $\mathfrak{U} = \operatorname{Spf}(A) \subseteq \mathfrak{X}$ with generic fiber $U = \mathcal{M}(A \otimes_R k)$, every point $x \in U$ satisfies $|f|_x \le 1$ for all $f \in A$ (since $A$ is power-bounded in $A \otimes_R k$). Hence the character $\chi_x : A \otimes_R k \to \mathcal{H}(x)$ restricts to a ring homomorphism $A \to \mathcal{H}(x)^\circ$ and induces a prime ideal

$$\operatorname{red}_{\mathfrak{U}}(x) = \{ \bar{f} \in A \otimes_R \tilde{k} : |f|_x < 1 \} \in \operatorname{Spec}(A \otimes_R \tilde{k}) = \mathfrak{U}_s.$$

These local maps glue canonically to the **reduction** (or **specialization**) **map**

$$\operatorname{red}_{\mathfrak{X}} : \mathfrak{X}_\eta \longrightarrow \mathfrak{X}_s.$$

For any subset $S \subseteq \mathfrak{X}_s$, the preimage $\operatorname{red}_{\mathfrak{X}}^{-1}(S)$ is called the **tube** (or **formal fiber** when $S = \{\bar{x}\}$ is a point) over $S$. When $\mathcal{X}$ is a proper flat algebraic $R$-model of a proper $k$-scheme $X$, the same formula on its formal $\varpi$-adic completion $\widehat{\mathcal{X}}$ yields $\operatorname{red}_{\mathcal{X}} : X^{\mathrm{an}} \to \mathcal{X}_s$.

## Depends on

- [Berkovich spectrum of a Banach algebra](../../affinoid-algebras-and-berkovich-spaces/berkovich-spaces/berkovich-spectrum.md)
- [Admissible formal model and Raynaud generic fiber](admissible-formal-model-and-generic-fiber.md)

## Proof depends on

None.

## Sources

- Vladimir G. Berkovich, *Spectral Theory and Analytic Geometry over Non-Archimedean Fields*, Mathematical Surveys and Monographs 33, American Mathematical Society, 1990 ([doi:10.1090/surv/033](https://doi.org/10.1090/surv/033)), Section 2.4, pp. 34–36.
- Matthew Baker, Sam Payne, and Joseph Rabinoff, *Nonarchimedean geometry, tropicalization, and metrics on curves*, Algebraic Geometry 3 (2016), no. 1, 63–105 ([doi:10.14231/AG-2016-004](https://doi.org/10.14231/AG-2016-004)), Section 4.6, pp. 82–84.
- Siegfried Bosch, *Lectures on Formal and Rigid Geometry*, Lecture Notes in Mathematics 2105, Springer, 2014 ([doi:10.1007/978-3-319-04417-0](https://doi.org/10.1007/978-3-319-04417-0)), Section 7.4, pp. 171–174.
