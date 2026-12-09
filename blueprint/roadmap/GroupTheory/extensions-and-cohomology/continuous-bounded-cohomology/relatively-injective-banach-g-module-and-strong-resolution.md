# Relatively injective Banach G-module and strong resolution

In Burger-Monod functorial bounded cohomology, a Banach $G$-module $E$ is relatively injective if $G$-morphisms extend with norm control along injective admissible $G$-morphisms of continuous Banach $G$-modules, and a strong resolution is a resolution whose subcomplex of continuous vectors admits a contracting homotopy of norm at most one.

**Definition.** Let $G$ be a locally compact second countable Hausdorff group.

1. A $G$-morphism $\eta \colon A \to B$ of Banach $G$-modules is **admissible** if there exists a continuous linear map $\sigma \colon B \to A$ (not required to be $G$-equivariant) with $\|\sigma\| \le 1$ and $\eta \circ \sigma \circ \eta = \eta$. An injective $G$-morphism $\iota$ is admissible if and only if it has such a left inverse, $\sigma \circ \iota = \mathrm{id}_A$ (Frigerio calls such an $\iota$ strongly injective).
2. A Banach $G$-module $E$ is **relatively injective** if for every injective admissible $G$-morphism $\iota \colon A \to B$ of continuous Banach $G$-modules $A$, $B$ and every $G$-morphism $\alpha \colon A \to E$, there exists a $G$-morphism $\beta \colon B \to E$ with $\beta \circ \iota = \alpha$ and $\|\beta\| \le \|\alpha\|$.
3. An augmented cochain complex of Banach $G$-modules

    $$
    0 \longrightarrow V \xrightarrow{\;\varepsilon\;} V^0 \xrightarrow{\;\delta^0\;} V^1 \xrightarrow{\;\delta^1\;} V^2 \longrightarrow \cdots
    $$

    is a **resolution** of $V$ if it is exact. It is **admissible** if there exists a family of continuous linear maps $k^n \colon V^n \to V^{n-1}$ ($n \ge 0$, with $V^{-1} = V$, $\delta^{-1} = \varepsilon$), not required to be $G$-equivariant, satisfying $\|k^n\| \le 1$, $k^0 \circ \varepsilon = \mathrm{id}_V$, and $\delta^{n-1} \circ k^n + k^{n+1} \circ \delta^n = \mathrm{id}_{V^n}$ for all $n \ge 0$. A resolution is a **strong resolution** of $V$ if the subcomplex $0 \to \mathcal{C}V \to \mathcal{C}V^0 \to \mathcal{C}V^1 \to \cdots$ of maximal continuous submodules ($\mathcal{C}W$ being the vectors of $W$ whose orbit map is continuous) is an admissible resolution of $\mathcal{C}V$. A **relatively injective strong resolution** is a strong resolution in which every $V^n$ ($n \ge 0$) is relatively injective.

## Depends on

- [Banach G-module](banach-g-module.md)
- [Coefficient G-module](coefficient-g-module.md)
- [Semi-separable coefficient G-module](semi-separable-coefficient-g-module.md)

## Proof depends on

None.

## Sources

- Nicolas Monod, *Continuous Bounded Cohomology of Locally Compact Groups*, Lecture Notes in Mathematics, vol. 1758, Springer (2001), [DOI 10.1007/b80626](https://doi.org/10.1007/b80626).
- Marc Burger and Nicolas Monod, *Continuous bounded cohomology and applications to rigidity theory*, Geom. Funct. Anal. 12 (2002), 219–280, [DOI 10.1007/s00039-002-8245-9](https://doi.org/10.1007/s00039-002-8245-9).
- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 4, Definition 4.9 and Section 4.7.
