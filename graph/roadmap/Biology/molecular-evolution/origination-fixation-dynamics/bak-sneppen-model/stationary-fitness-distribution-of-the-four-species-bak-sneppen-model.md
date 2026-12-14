# Stationary fitness distribution of the four-species Bak–Sneppen model

Consider four sites $1, 2, 3, 4$ on a cycle, the site opposite site $m$ being site $m + 2$ (indices
modulo $4$), and fitness vectors $x = (x_1, x_2, x_3, x_4) \in [0,1]^4$. One step of the
four-species Bak–Sneppen model goes from $x$ as follows: let $m$ be the least index with
$x_m = \min_j x_j$; the next state keeps the fitness $x_{m+2}$ of the site opposite $m$ and gives
the other three sites independent fitnesses, each uniformly distributed on $[0,1]$. Let

$$
q(x) = \frac32\,\frac{x\,\big(3 - x(3-x)\big)}{\big(3 - x(3 - x(3-x))\big)^2}, \qquad 0 \le x \le 1 .
$$

This Markov chain on $[0,1]^4$ has a unique invariant probability measure $\mu_4$, and

$$
\mu_4(d^4 x) = \Big[\sum_{\nu=1}^4 q(x_\nu)\Big]\,\mathbf 1_{[0,1]^4}(x)\,d^4 x .
$$

Under $\mu_4$, the fitness at each fixed site has the density $\big(\tfrac34 + q(x)\big)\,\mathbf 1_{[0,1]}(x)$.
From every initial probability distribution on $[0,1]^4$, the probability that the fitness at a
fixed site after $k$ steps lies in a Borel set $B \subseteq \mathbb{R}$ converges, as $k \to \infty$,
to the probability of $B$ under this density.

## Sources

- Eckhard Schlemm, "Asymptotic fitness distribution in the Bak-Sneppen model of biological evolution with four species", *Journal of Statistical Physics* 148 (2012), 191–203, <https://doi.org/10.1007/s10955-012-0538-2>; read in arXiv:1207.0108v1, <https://arxiv.org/abs/1207.0108v1>: Section 2, pp. 2–3 (the model, Eq. (2.2), and Proposition 1, uniform ergodicity, with its consequences: a unique invariant distribution and convergence in total variation); Section 3, Proposition 4, Eq. (3.3), p. 5, and Theorem 1, Eqs. (3.4)–(3.5), p. 6. The source leaves ties unspecified and assumes an absolutely continuous initial distribution, and it omits the technical details of the proof of Proposition 1; it does not treat the least-index rule for ties or initial distributions under which ties have positive probability.
