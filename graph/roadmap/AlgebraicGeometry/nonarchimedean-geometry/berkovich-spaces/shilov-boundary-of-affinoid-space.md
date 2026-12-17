# Shilov boundary of a $k$-affinoid space

Every nonzero $k$-affinoid space $X = \mathcal{M}(\mathcal{A})$ has a unique minimal closed subset $\Gamma(\mathcal{A}) \subseteq X$ on which every $f \in \mathcal{A}$ attains its maximum $|f|_x$, and $\Gamma(\mathcal{A})$ is finite.

Let $(k, |\cdot|)$ be a complete non-Archimedean valued field and let $\mathcal{A}$ be a nonzero $k$-affinoid algebra with spectrum $X = \mathcal{M}(\mathcal{A})$. A closed subset $S \subseteq X$ is a **boundary** of $X$ if for every $f \in \mathcal{A}$ there exists $x \in S$ with $|f|_x = \rho(f) = \max_{y \in X} |f|_y$.

1. (**Existence, uniqueness, and finiteness.**) There exists a unique minimal closed boundary $\Gamma(\mathcal{A}) \subseteq X$, called the **Shilov boundary** of $\mathcal{A}$, and $\Gamma(\mathcal{A})$ is a finite nonempty set.
2. (**Canonical reduction description.**) Assume $\mathcal{A}$ is strictly $k$-affinoid and let $\mathcal{A}^\circ = \{f \in \mathcal{A} : \rho(f) \le 1\}$, $\mathcal{A}^{\circ\circ} = \{f \in \mathcal{A} : \rho(f) < 1\}$, and $\tilde{\mathcal{A}} = \mathcal{A}^\circ / \mathcal{A}^{\circ\circ}$. Then the canonical reduction map $\pi : \mathcal{M}(\mathcal{A}) \to \operatorname{Spec}(\tilde{\mathcal{A}})$ restricts to a bijection between $\Gamma(\mathcal{A})$ and the set of generic points of irreducible components of $\operatorname{Spec}(\tilde{\mathcal{A}})$.

## Depends on

- [Spectral seminorm and uniform Banach algebra](spectral-seminorm-and-uniform-banach-algebra.md)
- [$k$-affinoid algebra and Berkovich affinoid space](k-affinoid-algebra-and-strictly-affinoid-spectrum.md)

## Proof depends on

- [Spectral radius formula on the Berkovich spectrum](spectral-radius-formula-on-berkovich-spectrum.md)
- [Noether normalization and Noetherianity of Tate algebras](noether-normalization-and-noetherianity-of-tate-algebras.md)
- [$k$-affinoid algebra and Berkovich affinoid space](k-affinoid-algebra-and-strictly-affinoid-spectrum.md)

## Sources

- Vladimir G. Berkovich, *Spectral Theory and Analytic Geometry over Non-Archimedean Fields*, Mathematical Surveys and Monographs 33, American Mathematical Society, 1990 ([doi:10.1090/surv/033](https://doi.org/10.1090/surv/033)), Corollary 2.4.5 and Proposition 2.4.4, pp. 34–37.
- Michael Temkin, *Introduction to Berkovich Analytic Spaces*, in *Berkovich Spaces and Applications*, Lecture Notes in Mathematics 2119, Springer, 2015, pp. 3–66 ([doi:10.1007/978-3-319-11029-5_1](https://doi.org/10.1007/978-3-319-11029-5_1)), Section 3.3, Proposition 3.3.1, pp. 23–25.
