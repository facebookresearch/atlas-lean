# Berkovich classification of points (Types I–IV) on the projective line

Over a complete algebraically closed non-Archimedean field $K$, every point of $\mathbb{P}_K^{1,\mathrm{an}}$ falls into exactly one of four types (I, II, III, IV), corresponding to classical points, rational radii, irrational radii, and nested disks with empty intersection.

Let $(K, |\cdot|)$ be a complete algebraically closed non-Archimedean valued field with value group $|K^\times| \subseteq \mathbb{R}_{>0}$ and residue field $\tilde{K}$. Every point $x \in \mathbb{A}_K^{1,\mathrm{an}}$ is represented as the infimum limit $|f|_x = \inf_{n \ge 1} |f|_{\zeta_{a_n, r_n}}$ along a nested sequence of closed disks $D(a_1, r_1) \supseteq D(a_2, r_2) \supseteq \cdots$ in $K$, and $\mathbb{P}_K^{1,\mathrm{an}}$ partitions into four disjoint classes:

1. **Type I (classical / rigid points):** $x = \zeta_{a, 0}$ for $a \in K$, or $x = \infty$. Here $\mathcal{H}(x) = K$.
2. **Type II (divisorial / rational disk points):** $x = \zeta_{a, r}$ with $a \in K$ and $r \in |K^\times|$. Here $\widetilde{\mathcal{H}(x)} \cong \tilde{K}(t)$ has transcendence degree $1$ over $\tilde{K}$, and $|\mathcal{H}(x)^\times| = |K^\times|$.
3. **Type III (irrational disk points):** $x = \zeta_{a, r}$ with $a \in K$ and $r \in \mathbb{R}_{>0} \setminus |K^\times|$. Here $\widetilde{\mathcal{H}(x)} = \tilde{K}$ and $\dim_{\mathbb{Q}}(|\mathcal{H}(x)^\times| / |K^\times| \otimes_{\mathbb{Z}} \mathbb{Q}) = 1$.
4. **Type IV (limit points):** $\bigcap_{n \ge 1} D(a_n, r_n) = \emptyset$ with $\inf_n r_n > 0$ (which occur precisely when $K$ is not spherically complete). Here $\widetilde{\mathcal{H}(x)} = \tilde{K}$ and $|\mathcal{H}(x)^\times| = |K^\times|$, yet $\mathcal{H}(x) \supsetneq K$.

Notice that when the valuation on $K$ is trivial ($|K^\times| = \{1\}$), Type IV points do not exist and the only Type II point in $\mathbb{A}_K^{1,\mathrm{an}}$ is the Gauss point $\zeta_{0, 1}$.

## Depends on

- [Berkovich spectrum of a Banach algebra](berkovich-spectrum.md)
- [Berkovich affine line and projective line](berkovich-affine-and-projective-line.md)

## Proof depends on

- [Berkovich spectrum of a Banach algebra](berkovich-spectrum.md)
- [Berkovich affine line and projective line](berkovich-affine-and-projective-line.md)

## Sources

- Vladimir G. Berkovich, *Spectral Theory and Analytic Geometry over Non-Archimedean Fields*, Mathematical Surveys and Monographs 33, American Mathematical Society, 1990 ([doi:10.1090/surv/033](https://doi.org/10.1090/surv/033)), Section 1.4.4, pp. 19–20.
- Matthew Baker and Robert Rumely, *Potential Theory and Dynamics on the Berkovich Projective Line*, Mathematical Surveys and Monographs 159, American Mathematical Society, 2010 ([doi:10.1090/surv/159](https://doi.org/10.1090/surv/159)), Theorem 1.2 (p. 5) and Section 2.1 (pp. 27–31).
- Michael Temkin, *Introduction to Berkovich Analytic Spaces*, in *Berkovich Spaces and Applications*, Lecture Notes in Mathematics 2119, Springer, 2015, pp. 3–66 ([doi:10.1007/978-3-319-11029-5_1](https://doi.org/10.1007/978-3-319-11029-5_1)), Section 3.1, Theorem 3.1.1, pp. 19–21.
