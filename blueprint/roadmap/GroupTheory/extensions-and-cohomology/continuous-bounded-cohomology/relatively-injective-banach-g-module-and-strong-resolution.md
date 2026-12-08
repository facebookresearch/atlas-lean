# Relatively injective Banach G-module and strong resolution

In Burger-Monod functorial bounded cohomology, a Banach $G$-module $E$ is relatively injective if bounded $G$-morphisms extend along admissible injections with norm control, and a strong resolution is an augmented complex admitting a bounded linear contracting homotopy.

**Definition.** Let $G$ be a locally compact second countable Hausdorff group.

1. A bounded $G$-morphism $\iota \colon A \to B$ of Banach $G$-modules is **admissible** (or strongly injective) if there exists a bounded $\mathbb{R}$-linear map $\sigma \colon B \to A$ (not required to be $G$-equivariant) with $\sigma \circ \iota = \mathrm{id}_A$ and $\|\sigma\| \le 1$.
2. A Banach $G$-module $E$ is **relatively injective** if for every admissible injection $\iota \colon A \to B$ and every bounded $G$-morphism $\alpha \colon A \to E$, there exists a bounded $G$-morphism $\beta \colon B \to E$ with $\beta \circ \iota = \alpha$ and $\|\beta\| \le \|\alpha\|$.
3. An augmented cochain complex of Banach $G$-modules

    $$
    0 \longrightarrow V \xrightarrow{\;\varepsilon\;} V^0 \xrightarrow{\;\delta^0\;} V^1 \xrightarrow{\;\delta^1\;} V^2 \longrightarrow \cdots
    $$

    is a **strong resolution** of $V$ if there exists a family of bounded $\mathbb{R}$-linear maps $k^n \colon V^n \to V^{n-1}$ ($n \ge 0$, with $V^{-1} = V$, $\delta^{-1} = \varepsilon$) satisfying $\|k^n\| \le 1$, $k^0 \circ \varepsilon = \mathrm{id}_V$, and $\delta^{n-1} \circ k^n + k^{n+1} \circ \delta^n = \mathrm{id}_{V^n}$ for all $n \ge 0$. A **relatively injective strong resolution** is a strong resolution in which every $V^n$ ($n \ge 0$) is relatively injective.

## Depends on

- [Banach G-module and coefficient module](banach-g-module-and-coefficient-module.md)

## Proof depends on

None.

## Sources

- Nicolas Monod, *Continuous Bounded Cohomology of Locally Compact Groups*, Lecture Notes in Mathematics, vol. 1758, Springer (2001), [DOI 10.1007/b80626](https://doi.org/10.1007/b80626).
- Marc Burger and Nicolas Monod, *Continuous bounded cohomology and applications to rigidity theory*, Geom. Funct. Anal. 12 (2002), 219–280, [DOI 10.1007/s00039-002-8245-9](https://doi.org/10.1007/s00039-002-8245-9).
- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 4, Definition 4.9 and Section 4.7.
