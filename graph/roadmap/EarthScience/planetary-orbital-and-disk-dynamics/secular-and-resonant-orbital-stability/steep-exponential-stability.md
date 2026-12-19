# Exponential stability with explicit steepness exponents

Let $n\ge3$ and consider $H=h(I)+\varepsilon f(I,\varphi)$ on $U\times\mathbb T^n$ with the [steep analytic data](analytic-action-angle-data.md). In particular the frequency is bounded away from zero, $h$ is steep with indices $\alpha_1,\ldots,\alpha_{n-1}$, and $h,f$ extend holomorphically to a fixed complex neighborhood. Put

$$
a=\frac{1}{2n\alpha_1\cdots\alpha_{n-2}},\qquad
b=\frac{a}{\alpha_{n-1}}.
$$

There are constants $\varepsilon_0,R_0,T,c>0$ such that for $0<\varepsilon<\varepsilon_0$ and any initial angle, if the open ball of radius $2R_0\varepsilon^b$ about $I(0)$ lies in $U$, the solution of Hamilton's equations satisfies

$$
\|I(t)-I(0)\|\le R_0\varepsilon^b
\quad\text{for}\quad
|t|\le \frac{T}{\sqrt\varepsilon}\exp\!\left(\frac{c}{\varepsilon^a}\right).
$$

For positive perturbation norm the constants can be chosen from the dimension, the steepness data, the frequency bounds and Lipschitz constant, the two analytic widths and the Fourier norm $|f|_{U;r,s}$. For zero perturbation the actions are constant.

## Depends on

- [Analytic action–angle data for exponential stability](analytic-action-angle-data.md)
- [Steepness of an integrable Hamiltonian](steepness-of-an-integrable-hamiltonian.md)
- [Hamiltonian vector field](../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/hamiltonian-vector-field.md)

## Proof depends on

- [Covering an action ball by resonant blocks](resonant-block-cover.md)
- [Resonant trapping and descent to a lower rank](resonant-trapping-and-rank-descent.md)

## Sources

- M. Guzzo, L. Chierchia and G. Benettin, [*The Steep Nekhoroshev’s Theorem*](https://arxiv.org/pdf/1403.6776v1#page=4), [Communications in Mathematical Physics 342 (2016)](https://doi.org/10.1007/s00220-015-2555-x). See §1, pp. 1–5, (1), footnote 4, Theorem 1, (4)–(5), (9), and §4, pp. 23–24.
