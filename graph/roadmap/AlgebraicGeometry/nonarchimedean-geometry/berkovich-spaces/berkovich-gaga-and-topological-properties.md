# Berkovich GAGA and comparison of algebraic and analytic properties

Under Berkovich analytification of a $k$-scheme $X$ of finite type, separatedness, properness, and connectedness correspond to Hausdorffness, compact Hausdorffness, and connectedness, and coherent sheaves on proper $X$ satisfy GAGA.

Let $(k, |\cdot|)$ be a complete non-Archimedean valued field and let $X$ be a scheme of finite type over $k$ with Berkovich analytification $\pi : X^{\mathrm{an}} \to X$.

1. (**Topological dictionary.**) The scheme $X$ is separated over $k$ if and only if $X^{\mathrm{an}}$ is Hausdorff; $X$ is connected if and only if $X^{\mathrm{an}}$ is connected; and $X$ is proper over $k$ if and only if $X^{\mathrm{an}}$ is Hausdorff and compact (every analytification automatically has empty Berkovich boundary $\partial(X^{\mathrm{an}}) = \emptyset$).
2. (**Non-Archimedean GAGA.**) If $X$ is proper over $k$, then pullback along $\pi$ induces an equivalence of abelian categories

$$\pi^* : \operatorname{Coh}(X) \xrightarrow{\;\sim\;} \operatorname{Coh}(X^{\mathrm{an}})$$

between coherent $\mathcal{O}_X$-modules and coherent $\mathcal{O}_{X^{\mathrm{an}}}$-modules, together with canonical isomorphisms in cohomology

$$H^q(X, \mathcal{F}) \xrightarrow{\;\sim\;} H^q(X^{\mathrm{an}}, \pi^* \mathcal{F})$$

for every $\mathcal{F} \in \operatorname{Coh}(X)$ and every $q \ge 0$.

## Depends on

- [Berkovich $k$-analytic space](berkovich-analytic-space.md)
- [Berkovich analytification of a scheme of locally finite type](berkovich-analytification-of-schemes.md)

## Proof depends on

- [Non-emptiness and compactness of the Berkovich spectrum](berkovich-spectrum-nonempty-compact-hausdorff.md)
- [Tate's acyclicity theorem](tate-acyclicity-theorem.md)
- [Berkovich analytification of a scheme of locally finite type](berkovich-analytification-of-schemes.md)

## Sources

- Vladimir G. Berkovich, *Spectral Theory and Analytic Geometry over Non-Archimedean Fields*, Mathematical Surveys and Monographs 33, American Mathematical Society, 1990 ([doi:10.1090/surv/033](https://doi.org/10.1090/surv/033)), Theorem 3.4.8 (pp. 62–64) and Theorem 3.5.3 (p. 67).
- Michael Temkin, *Introduction to Berkovich Analytic Spaces*, in *Berkovich Spaces and Applications*, Lecture Notes in Mathematics 2119, Springer, 2015, pp. 3–66 ([doi:10.1007/978-3-319-11029-5_1](https://doi.org/10.1007/978-3-319-11029-5_1)), Theorem 4.3.2, p. 38.
