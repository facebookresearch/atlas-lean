# Becker–Starczak optimal vaccination strategies for a community of households

The vaccination allocation that brings the household reproduction number to at most one with the fewest doses solves a linear program over how many members of each household size to vaccinate; an optimal solution vaccinates every household size at a single level except at most one size, which mixes two levels.

Let a fraction $h_n>0$ of households have size $n\in\{1,\dots,n_{\max}\}$, with mean size $\mu_H=\sum_nnh_n$. For $0\le k\le n$ let $\mu_{n,k}\ge 0$ be the expected final number infected in a household of size $n$ with $k$ vaccinated members after one of its unvaccinated members is infected from outside, with $\mu_{n,n}=0$. Each infected person makes on average $m>0$ global contacts with uniformly chosen individuals, so the infected household is reached through a uniformly chosen person and is size-biased by its number $n-k$ of unvaccinated members. Let $x_{n,k}\ge 0$ be the fraction of households of size $n$ with $k$ vaccinated members, $\sum_{k=0}^{n}x_{n,k}=h_n$.

**Theorem (Becker and Starczak, 1997).** Under the hypotheses above, the household reproduction number is $R_*(x)=\frac{m}{\mu_H}\sum_{n,k}(n-k)\,\mu_{n,k}\,x_{n,k}$, and the minimal number of doses per household achieving $R_*\le 1$ is the value of the linear program

$$
\min_{x\ge 0}\ \sum_{n=1}^{n_{\max}}\sum_{k=0}^{n}k\,x_{n,k}\quad\text{s.t.}\quad\frac{m}{\mu_H}\sum_{n,k}(n-k)\,\mu_{n,k}\,x_{n,k}\le 1,\qquad\sum_{k=0}^{n}x_{n,k}=h_n\ \ \forall n,
$$

which is always feasible (vaccinating everyone gives $R_*=0$); it has an optimal basic solution in which, for all household sizes but at most one, all households of that size receive the same number of doses, the exceptional size mixing two numbers of doses; when for each $n$ the reduction $k\mapsto(n-k)\mu_{n,k}$ is convex, the optimum is obtained greedily by repeatedly giving the next dose where it gives the largest reduction of $R_*$ per dose.

## Depends on

None.

## Proof depends on

- [Karush–Kuhn–Tucker conditions for inequality constraints](../../../../Analysis/convex-analysis-and-variations/karush-kuhn-tucker-inequality.md)
- [Threshold for epidemics with two levels of mixing](../../reproduction-numbers/household-reproduction-number-and-threshold/stochastic-epidemic-thresholds/ball-mollison-scalia-tomba-households-threshold-r-two-levels-of-mixing.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Household reproduction number with size-biased sampling of infected households and partial vaccination.
2. Linear programming formulation, feasibility and basic optimal solutions.
3. Greedy computation of the optimum under convexity of the reductions.

## Sources

- [N. G. Becker and D. N. Starczak, *Optimal vaccination strategies for a community of households*, Mathematical Biosciences 139 (1997), 117-132](https://doi.org/10.1016/S0025-5564(96)00139-3)
