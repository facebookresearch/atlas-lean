# Non-emptiness and compactness of the Berkovich spectrum

For every nonzero non-Archimedean $k$-Banach algebra $A$, the Berkovich spectrum $\mathcal{M}(A)$ is nonempty, compact, and Hausdorff.

Let $(k, |\cdot|)$ be a complete non-Archimedean valued field and let $(A, \|\cdot\|)$ be a nonzero non-Archimedean $k$-Banach algebra. Then the topological space $\mathcal{M}(A)$ is:

1. **nonempty**;
2. **compact**;
3. **Hausdorff**.

Compactness and Hausdorffness follow by realizing $\mathcal{M}(A)$ as a closed subset of the compact Hausdorff product $\prod_{f \in A} [0, \|f\|]$ via Tychonoff's theorem, since the multiplicativity, ultrametric, and scalar conditions are closed pointwise relations. Non-emptiness is deeper than in the complex Banach case: by Zorn's lemma, there exists a minimal bounded non-Archimedean $k$-algebra seminorm $|\cdot|_0 \le \|\cdot\|$ on $A$ with $|1|_0 = 1$, and minimality forces $|\cdot|_0$ to be multiplicative (passing to the completion of $A / \ker(|\cdot|_0)$ yields a complete valued field extension of $k$).

## Depends on

- [Non-Archimedean Banach algebra](nonarchimedean-banach-algebra.md)
- [Berkovich spectrum of a Banach algebra](berkovich-spectrum.md)

## Proof depends on

- [Non-Archimedean Banach algebra](nonarchimedean-banach-algebra.md)
- [Berkovich spectrum of a Banach algebra](berkovich-spectrum.md)

## Sources

- Vladimir G. Berkovich, *Spectral Theory and Analytic Geometry over Non-Archimedean Fields*, Mathematical Surveys and Monographs 33, American Mathematical Society, 1990 ([doi:10.1090/surv/033](https://doi.org/10.1090/surv/033)), Theorem 1.2.1, pp. 13–15.
- Michael Temkin, *Introduction to Berkovich Analytic Spaces*, in *Berkovich Spaces and Applications*, Lecture Notes in Mathematics 2119, Springer, 2015, pp. 3–66 ([doi:10.1007/978-3-319-11029-5_1](https://doi.org/10.1007/978-3-319-11029-5_1)), Theorem 2.1.5, p. 9.
