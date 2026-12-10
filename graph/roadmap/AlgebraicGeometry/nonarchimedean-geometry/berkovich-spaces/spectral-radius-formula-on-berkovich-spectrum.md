# Spectral radius formula on the Berkovich spectrum

For every element $f$ of a nonzero non-Archimedean $k$-Banach algebra $A$, the spectral seminorm equals the maximum of $|f|_x$ over the Berkovich spectrum $\mathcal{M}(A)$.

Let $(A, \|\cdot\|)$ be a nonzero non-Archimedean $k$-Banach algebra over a complete non-Archimedean field $(k, |\cdot|)$. For every $f \in A$,

$$\rho(f) = \max_{x \in \mathcal{M}(A)} |f|_x.$$

In particular:

1. An element $f \in A$ is invertible in $A$ if and only if $|f|_x > 0$ for all $x \in \mathcal{M}(A)$.
2. An element $f \in A$ is topologically nilpotent if and only if $|f|_x < 1$ for all $x \in \mathcal{M}(A)$.
3. The kernel of $\rho$ coincides with the intersection $\bigcap_{x \in \mathcal{M}(A)} \mathfrak{p}_x$.

The inequality $|f|_x \le \rho(f)$ holds for every $x \in \mathcal{M}(A)$ because $|f|_x = |f^n|_x^{1/n} \le \|f^n\|^{1/n}$. Conversely, when $\rho(f) > 0$, one constructs a point $x \in \mathcal{M}(A)$ with $|f|_x = \rho(f)$ by applying non-emptiness of the Berkovich spectrum to the $k$-Banach localization $A\{r^{-1} T\}/(fT - 1)$ at radius $r = \rho(f)^{-1} > 0$.

## Depends on

- [Spectral seminorm and uniform Banach algebra](spectral-seminorm-and-uniform-banach-algebra.md)
- [Berkovich spectrum of a Banach algebra](berkovich-spectrum.md)

## Proof depends on

- [Spectral seminorm and uniform Banach algebra](spectral-seminorm-and-uniform-banach-algebra.md)
- [Berkovich spectrum of a Banach algebra](berkovich-spectrum.md)
- [Non-emptiness and compactness of the Berkovich spectrum](berkovich-spectrum-nonempty-compact-hausdorff.md)
- [Tate algebra and generalized polyradius Gauss norm](tate-algebra-and-gauss-norm.md)

## Sources

- Vladimir G. Berkovich, *Spectral Theory and Analytic Geometry over Non-Archimedean Fields*, Mathematical Surveys and Monographs 33, American Mathematical Society, 1990 ([doi:10.1090/surv/033](https://doi.org/10.1090/surv/033)), Theorem 1.3.1 and Corollary 1.2.4, pp. 16–18.
- Michael Temkin, *Introduction to Berkovich Analytic Spaces*, in *Berkovich Spaces and Applications*, Lecture Notes in Mathematics 2119, Springer, 2015, pp. 3–66 ([doi:10.1007/978-3-319-11029-5_1](https://doi.org/10.1007/978-3-319-11029-5_1)), Theorem 2.1.6, p. 10.
