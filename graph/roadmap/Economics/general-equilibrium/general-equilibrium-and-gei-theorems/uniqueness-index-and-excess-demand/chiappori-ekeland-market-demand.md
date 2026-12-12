# Chiappori-Ekeland aggregation and market demand

Locally, every regular function satisfying Walras' law is the market demand of consumers with fixed incomes, provided there are at least as many consumers as goods; aggregation imposes no local structure.

**Setting.** Fix $\ell\ge 2$, total income $W>0$ and $\bar p\in\mathbb{R}^\ell_{++}$. Let $X$ be real-analytic on a neighborhood of $\bar p$ with $X(\bar p)\in\mathbb{R}^\ell_{++}$ and

$$
p\cdot X(p)=W\quad\text{for all }p\text{ near }\bar p .
$$

A demand of a consumer with income $w>0$ is $x(p)=\arg\max\{u(x):p\cdot x\le w\}$ for a smooth, strictly increasing, strictly quasi-concave $u$.

**Theorem (Chiappori and Ekeland 1999).** For every $n\ge\ell$ there are a neighborhood $V$ of $\bar p$, incomes $w_1,\dots,w_n>0$ with $\sum_h w_h=W$, and locally defined utilities $u^1,\dots,u^n$ with demands $x^h$ such that

$$
X(p)=\sum_{h=1}^{n}x^h(p)\qquad (p\in V).
$$

## Depends on

None.

## Proof depends on

None.

## Expansion

- Express each individual demand through the gradient of an indirect utility and recast the decomposition as an exterior differential system on price space.
- Show the system is involutive when $n\ge\ell$ and solve it locally near $\bar p$.
- Recover utilities by duality and check strict quasi-concavity near $\bar p$.

## Sources

- [Chiappori, P.-A. and Ekeland, I. (1999). Aggregation and Market Demand: An Exterior Differential Calculus Viewpoint. Econometrica 67, 1435-1457.](https://doi.org/10.1111/1468-0262.00085)
