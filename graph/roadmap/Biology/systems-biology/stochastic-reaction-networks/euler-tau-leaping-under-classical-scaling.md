# Euler tau-leaping for a reaction network under the classical scaling

Anderson, Ganguly and Kurtz couple the exact jump process of a chemical reaction network, normalized by a system size $V$, with its Euler tau-leap approximation by driving both with the same Poisson processes.

**Network and scaling.** Let $G$ be a [chemical reaction network](../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md) with species $1, \ldots, d$ and reactions $k = 1, \ldots, K$. Write $\nu^s_k \in \mathbb Z^d_{\ge 0}$ for the source complex of reaction $k$ and $\nu_k \in \mathbb Z^d$ for its [reaction vector](../../../Chemistry/chemical-kinetics/kurtz-s-law-of-large-numbers-for-reaction-networ/reaction-vector.md), the product complex minus the source complex. Fix rate constants $d_k > 0$ and a horizon $T > 0$. Let $x$ solve the [mean-field equation](../../../Chemistry/chemical-kinetics/kurtz-s-law-of-large-numbers-for-reaction-networ/is-solution.md) of $G$ on $[0, T]$ with the mass-action rate functions $u \mapsto d_k u^{\nu^s_k}$, that is, $\dot x = f(x)$ on $[0, T]$ for the [mass-action vector field](../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md) $f$ with rate constants $d_k$, with $x(0) = x_0 \in \mathbb R^d_{\ge 0}$; assume such a solution exists. Here $u^v = u_1^{v_1} \cdots u_d^{v_d}$ and $0^0 = 1$.

**Truncated intensities.** Let $\gamma \ge 0$ be a $C^\infty$ function on $\mathbb R^d$ whose support is a compact subset of $\mathbb R^d_{> 0}$, such that $\gamma(x) = 1$ whenever $|x - x(t)| \lt r$ for some $t \in [0, T]$, for a fixed $r > 0$ and the Euclidean norm $|\cdot|$. Such a $\gamma$ exists only if $x(t)$ lies in $\mathbb R^d_{> 0}$ for all $t \in [0, T]$. The system size $V \ge 1$ is a real number. For $x \in \mathbb R^d$ set $c^V_k = d_k V^{1 - \nu^s_k \cdot \mathbf 1}$, where $\mathbf 1 = (1, \ldots, 1)$, and

$$
\lambda^V_k(x) = \gamma(x/V)\, c^V_k \prod_{\ell=1}^{d} \prod_{j=0}^{\nu^s_{k\ell} - 1} (x_\ell - j)
\qquad\text{and}\qquad
A^V_k(x) = V^{-1} \lambda^V_k(Vx),
$$

where an empty product is $1$. When $V$ is a natural number and $x \in \mathbb Z^d_{\ge 0}$, $\lambda^V_k(x)$ is $\gamma(x/V)$ times the [stochastic mass-action propensity at system size $V$](../../../Chemistry/chemical-kinetics/kurtz-s-law-of-large-numbers-for-reaction-networ/mass-action-propensity.md) of reaction $k$ with rate constants $d_k$. The formula above extends it to real $V \ge 1$ and real $x$, with the falling factorials written as polynomials.

**The two processes.** Let $Y_1, \ldots, Y_K$ be independent unit-rate [Poisson processes](../../../Probability/point-processes/poisson-processes/is-poisson-process.md). The normalized exact process $X^V$ is $V^{-1}$ times the count path that solves the [random time-change equations](../../../Chemistry/chemical-kinetics/kurtz-s-law-of-large-numbers-for-reaction-networ/is-chain-path.md) of $G$ with the propensities $\lambda^V_k$, driven by the $Y_k$. For $0 \lt \beta \lt 1$ let $h_V = V^{-\beta}$ and $\eta(s) = h_V \lfloor s / h_V \rfloor$. The normalized Euler tau-leap process $Z^V$ freezes the intensities on each step of length $h_V$. The two processes solve

$$
X^V(t) = X^V(0) + \sum_{k=1}^{K} \frac{\nu_k}{V}\, Y_k\Bigl(V \int_0^t A^V_k(X^V(s))\, ds\Bigr),
\qquad
Z^V(t) = X^V(0) + \sum_{k=1}^{K} \frac{\nu_k}{V}\, Y_k\Bigl(V \int_0^t A^V_k(Z^V(\eta(s)))\, ds\Bigr),
$$

driven by the same $Y_k$ and started at the same point $X^V(0) \in V^{-1}\mathbb Z^d_{\ge 0}$.

## Depends on

- [Chemical reaction network](../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)
- [Reaction vector of a reaction](../../../Chemistry/chemical-kinetics/kurtz-s-law-of-large-numbers-for-reaction-networ/reaction-vector.md)
- [Solution of the mean-field equation of a reaction network](../../../Chemistry/chemical-kinetics/kurtz-s-law-of-large-numbers-for-reaction-networ/is-solution.md)
- [Mass-action vector field](../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)
- [Stochastic mass-action propensity at system size N](../../../Chemistry/chemical-kinetics/kurtz-s-law-of-large-numbers-for-reaction-networ/mass-action-propensity.md)
- [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md)
- [Random time-change equations of a stochastic reaction network](../../../Chemistry/chemical-kinetics/kurtz-s-law-of-large-numbers-for-reaction-networ/is-chain-path.md)
- [Poisson clock construction of bounded lattice jump paths](../../../Probability/markov-chains/density-dependent-markov-chains/poisson-clock-construction-on-the-lattice.md), for equations of this form with bounded intensities

## Proof depends on

None.

## Sources

- D. F. Anderson, A. Ganguly and T. G. Kurtz, "Error analysis of tau-leap simulation methods", *Ann. Appl. Probab.* 21 (2011), 2226–2262, <https://doi.org/10.1214/10-aap756>; read in the Institute of Mathematical Statistics' electronic reprint of the article, posted as arXiv:0909.4790v3, <https://arxiv.org/abs/0909.4790v3>, with the reprint's page numbers: §1.1, (1.2) and (1.3), pp. 2–3; §2.1, assumptions (i) and (ii), (2.1) and (2.5), pp. 6–8; §2.2, (2.6), p. 9; and (3.1) and (3.2), p. 10. The source states the condition $\gamma = 1$ near the deterministic path without naming the time interval; this page takes it on $[0, T]$. §2.1 prints the rate constants as $c^V_k = d_k / V^{1 - \nu^s_k \cdot \mathbf 1}$ (p. 6); this page uses $c^V_k = d_k V^{1 - \nu^s_k \cdot \mathbf 1}$, the form that the order bound in assumption (ii) and the examples on p. 7 require.
