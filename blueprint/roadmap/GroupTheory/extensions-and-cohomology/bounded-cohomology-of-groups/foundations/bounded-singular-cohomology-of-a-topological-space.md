# Bounded singular cohomology of a topological space

The $n$-th bounded singular cohomology $H^n_b(X, \mathbb{R})$ of a topological space $X$ is the cohomology of the subcomplex $C^\bullet_b(X, \mathbb{R})$ of singular real cochains bounded on all singular $n$-simplices, equipped with the quotient $\ell^\infty$-seminorm.

**Definition (Gromov, 1982).** Let $X$ be a topological space, possibly empty, and for each natural number $n$ let $S_n(X)$ denote the set of continuous singular $n$-simplices $\sigma \colon \Delta^n \to X$. A real singular $n$-cochain $f \in C^n(X, \mathbb{R}) = \mathrm{Map}(S_n(X), \mathbb{R})$ is **bounded** if there is a real number $C \ge 0$ such that $|f(\sigma)| \le C$ for every $\sigma \in S_n(X)$. For a bounded cochain, define

$$
\|f\|_\infty = \inf\{C \in \mathbb{R} \mid 0 \le C \text{ and } |f(\sigma)| \le C \text{ for every } \sigma \in S_n(X)\}.
$$

This expresses the cochain sup norm using nonnegative uniform bounds and gives norm zero when the simplex set is empty.

The subspaces $C^n_b(X, \mathbb{R}) \subseteq C^n(X, \mathbb{R})$ of bounded cochains form a subcomplex of the singular cochain complex under the standard singular coboundary $(\delta^n f)(\sigma) = \sum_{i=0}^{n+1} (-1)^i f(\partial_i \sigma)$. On this subcomplex the coboundary preserves boundedness and satisfies $\delta^{n+1}\delta^n = 0$. The incoming coboundary subspace in degree zero is zero. The $n$-**th bounded singular cohomology** of $X$ is

$$
H^n_b(X, \mathbb{R}) = H^n\bigl(C^\bullet_b(X, \mathbb{R})\bigr),
$$

namely bounded cocycles modulo bounded coboundaries themselves, without taking their closure, equipped with the canonical quotient $\ell^\infty$-seminorm $\|\alpha\|_\infty = \inf\{\|c\|_\infty \mid c \text{ is a bounded cocycle and } [c] = \alpha\}$. Every continuous map $f \colon X \to Y$ induces a norm non-increasing pullback $H^n_b(f) \colon H^n_b(Y, \mathbb{R}) \to H^n_b(X, \mathbb{R})$. This is the linear map induced on cohomology by the cochain pullback $c \mapsto (\sigma \mapsto c(f \circ \sigma))$.

## Expansion

Statement prerequisites:

- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)

## Sources

- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); verified in [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 5, Section 5.1.
- Mikhail Gromov, *Volume and bounded cohomology*, Publ. Math. IHÉS 56 (1982), 5–99, [DOI 10.5802/pmihes.3](https://doi.org/10.5802/pmihes.3), Section 1.1.
