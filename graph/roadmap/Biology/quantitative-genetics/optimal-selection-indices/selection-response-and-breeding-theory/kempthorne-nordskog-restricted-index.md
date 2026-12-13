# Kempthorne-Nordskog restricted selection index

The selection index maximizing progress in an aggregate breeding value while holding chosen linear combinations of breeding values genetically constant is an explicit projection of the Smith–Hazel index.

Let $x\in\mathbb{R}^n$ be phenotypes with positive definite covariance $P$, let $g\in\mathbb{R}^m$ be breeding values with $G=\operatorname{Cov}(x,g)$, let $H=a^\top g$ be the aggregate genotype, and let $C\in\mathbb{R}^{m\times r}$ define restricted combinations with $C^\top G^\top P^{-1}GC$ nonsingular; assume $\operatorname{Var}(H)=a^\top\operatorname{Var}(g)a>0$ and that the vector $b$ displayed below is nonzero.

**Theorem (Kempthorne and Nordskog, 1959).** Under the hypotheses above, among indices $I=c^\top x$ with $c\ne0$ and $C^\top G^\top c=0$, the correlation of $I$ with $H$ is maximized exactly by the positive multiples of

$$
b=\Bigl[I_n-P^{-1}GC\,(C^\top G^\top P^{-1}GC)^{-1}C^\top G^\top\Bigr]P^{-1}G\,a.
$$

Without restrictions ($r=0$) this is the Smith–Hazel weight vector $P^{-1}Ga$. If the displayed vector is zero, every feasible index has zero covariance with $H$, so no restricted index improves $H$.

## Depends on

None.

## Proof depends on

- [Hazel's selection index](../hazel-selection-index.md)
- [Pearson–Aitken selection formulas under linear homoscedastic regression](../../lande-s-selection-gradient/pearson-aitken-lawley-selection-formulas.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Index, aggregate genotype and genetic responses G'b.
2. Lagrangian maximization of correlation under linear restrictions.
3. Closed-form projected solution and reduction to Smith-Hazel.

## Sources

- [O. Kempthorne and A. W. Nordskog, *Restricted selection indices*, Biometrics 15 (1959), 10-19](https://doi.org/10.2307/2527598)
- [B. Walsh and M. Lynch, Evolution and Selection of Quantitative Traits, Oxford University Press (2018)](https://doi.org/10.1093/oso/9780198830870.001.0001)
