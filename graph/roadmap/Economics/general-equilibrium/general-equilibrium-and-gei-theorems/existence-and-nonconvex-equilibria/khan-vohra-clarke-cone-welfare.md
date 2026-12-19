# Khan-Vohra second welfare theorem with Clarke normal cones

Khan and Vohra extended the second welfare theorem to economies with nonconvex production, nonconvex preferences and public goods: every Pareto optimum is supported by personalized prices lying in Clarke normal cones.

**Setting.** There are $\ell$ private goods, $k$ public goods and consumers $i=1,\dots,m$ with total private endowment $\omega\in\mathbb{R}^{\ell}$. Consumer $i$ consumes $(x_i,g)\in\mathbb{R}^{\ell}_{+}\times\mathbb{R}^{k}_{+}$ and has a continuous preference $\succsim_i$, locally non-satiated in private goods. Let $\overline{P}_i(x_i,g)=\{(x_i',g')\in\mathbb{R}^{\ell+k}_{+}:(x_i',g')\succsim_i(x_i,g)\}$, a closed set. Aggregate production is a closed set $Y\subseteq\mathbb{R}^{\ell+k}$ with free disposal, $Y-\mathbb{R}^{\ell+k}_{+}\subseteq Y$. A feasible state is $(x,g,y)$ with $y=(y^x,g)\in Y$ and $\sum_i x_i=\omega+y^x$. Normal cones $N_C$ are Clarke normal cones.

**Theorem (Khan and Vohra 1987).** Let $(x^*,g^*,y^*)$ be a weakly Pareto optimal feasible state. Then there exist $p\in\mathbb{R}^{\ell}$ and $q_1,\dots,q_m\in\mathbb{R}^{k}$, not all zero, such that

$$
\Big(p,\sum_{i=1}^{m}q_i\Big)\in N_Y(y^*)\quad\text{and}\quad-(p,q_i)\in N_{\overline{P}_i(x_i^*,g^*)}(x_i^*,g^*)\quad(i=1,\dots,m).
$$

With convex sets these are profit maximization at $(p,\sum_i q_i)$ and Lindahl-type expenditure minimization at personalized prices $(p,q_i)$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Express weak Pareto optimality as the statement that the point $(\omega,0)$ lies on the boundary of an aggregate set built from $Y$ and the upper preference sets.
- Use free disposal to make the sets epi-Lipschitzian, so their Clarke normal cones are pointed and a nonsmooth separation (sum rule) for normal cones applies.
- Read off the private price as common across agents and production, and the public-good prices as personalized prices summing to the producer price.

## Sources

- [Khan and Vohra (1987), An Extension of the Second Welfare Theorem to Economies with Nonconvexities and Public Goods, Quarterly Journal of Economics 102, 223-241](https://doi.org/10.2307/1885061)
