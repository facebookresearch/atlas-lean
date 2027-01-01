# Guesnerie Pareto-improving directions of tax reform

At a commodity-tax equilibrium, either some small price reform is feasible and makes every household strictly better off, or the current taxes satisfy the first-order multiplier conditions of a second-best Pareto optimum, which in a degenerate case put weight zero on every household; this is a theorem of the alternative.

**Setting.** Households $h=1,\dots,H$ face consumer prices $q\in\mathbb R^N_{>0}$ for the taxed goods, the numeraire being untaxed, and have smooth demands $x^h(q)$ and indirect utilities $v^h(q)$ with $\nabla v^h(q)=-\lambda^hx^h(q)$, $\lambda^h>0$. Aggregate demand is $X(q)=\sum_hx^h(q)$, and production feasibility is $g(X(q))\le0$ for a continuously differentiable $g$. A tax equilibrium is a $q$ with $g(X(q))=0$. Let $b(q)=DX(q)^{\top}\nabla g(X(q))$.

**Theorem (Guesnerie 1977).** Let $q$ be a tax equilibrium. Exactly one of the following holds.

1. There is $d\in\mathbb R^N$ with $x^h(q)\cdot d<0$ for all $h$ and $b(q)\cdot d<0$; then for all sufficiently small $\varepsilon>0$ the prices $q+\varepsilon d$ are feasible and $v^h(q+\varepsilon d)>v^h(q)$ for every $h$.
2. There are $\alpha_1,\dots,\alpha_H\ge0$ and $\nu\ge0$, not all zero, with

    $$
    \sum_{h=1}^H\alpha_h\,x^h(q)+\nu\,b(q)=0,
    $$

    which are the first-order conditions at $q$ of maximizing the sum of the utilities with weights $\alpha_h/\lambda^h$ subject to feasibility, with multiplier $\nu$. If $b(q)=0$, they hold with $\nu=1$ and all $\alpha_h=0$, and then say nothing about welfare.

## Depends on

None.

## Proof depends on

None.

## Sources

- Guesnerie (1977), On the direction of tax reform, Journal of Public Economics: [doi:10.1016/0047-2727(77)90045-7](https://doi.org/10.1016/0047-2727(77)90045-7)
