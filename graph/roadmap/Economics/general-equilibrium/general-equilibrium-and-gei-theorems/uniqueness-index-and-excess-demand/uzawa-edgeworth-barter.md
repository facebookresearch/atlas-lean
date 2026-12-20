# Uzawa stability of the Edgeworth barter process

In an Edgeworth barter process allocations change only through trades that harm no one, and trade continues while gains remain; every limit of such a process is Pareto optimal.

**Setting.** Pure exchange with $\ell$ goods, households $h=1,\dots,H$ with continuous, strictly increasing utilities $u^h$ on $\mathbb{R}^\ell_+$, and aggregate endowment $\bar\omega\in\mathbb{R}^\ell_{++}$. The feasible set $F=\{x:x^h\ge 0,\ \sum_h x^h=\bar\omega\}$ is compact. A barter process is $x_{t+1}\in\Phi(x_t)$, $x_0\in F$, where $\Phi:F\to F$ has nonempty values and closed graph, and

$$
u^h(y^h)\ge u^h(x^h)\quad\text{for all }h,\ y\in\Phi(x);
$$

moreover, if some $y\in\Phi(x)$ gives every household the same utility as $x$, then $x$ is Pareto optimal.

**Theorem (Uzawa 1962).** The utility profile $(u^h(x^h_t))_h$ converges, and every limit point of $(x_t)$ is Pareto optimal.

**Proof sketch.** Each $u^h(x^h_t)$ is nondecreasing and bounded on the compact set $F$, hence convergent. If $x_{t_k}\to x^*$, pass to a subsequence with $x_{t_k+1}\to y^*$; the closed graph gives $y^*\in\Phi(x^*)$, and continuity gives

$$
u^h(y^{*h})=\lim_t u^h(x^h_t)=u^h(x^{*h})\qquad\text{for all }h,
$$

so $x^*$ is Pareto optimal.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Uzawa, H. (1962). On the Stability of Edgeworth's Barter Process. International Economic Review 3, 218-232.](https://doi.org/10.2307/2525426)
