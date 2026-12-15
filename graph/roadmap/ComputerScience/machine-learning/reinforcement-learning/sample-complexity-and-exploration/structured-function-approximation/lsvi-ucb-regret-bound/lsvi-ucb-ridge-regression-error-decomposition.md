# LSVI-UCB ridge-regression error decomposition

Let $(\mathcal{S},\mathcal{A},H,\mathbb{P},r)$ be a [linear MDP](../linear-mdp.md) of dimension $d\ge1$ and horizon $H\ge1$, with a known measurable feature map $\phi$, a finite nonempty action set, deterministic rewards in $[0,1]$, $\lVert\phi(x,a)\rVert_2\le1$, $\max\{\lVert\mu_h(\mathcal{S})\rVert_2,\lVert\theta_h\rVert_2\}\le\sqrt d$, and the integrated normalization $\lVert\int g\,d\mu_h\rVert_2\le\sqrt d$ for every measurable $g:\mathcal{S}\to[0,1]$. Fix $K\ge1$ and $p\in(0,1)$. Run [LSVI-UCB](../lsvi-ucb.md) for $K$ episodes with $T=KH$, $\lambda=1$, $\iota=\log(2dT/p)$ and $\beta=c_\beta dH\sqrt\iota$. Write $\Lambda^k_h$ and $w^k_h$ for its Gram matrix and ridge vector, and $\phi^\tau_h=\phi(x^\tau_h,a^\tau_h)$.

Let $\mathcal{E}$ be the event that, simultaneously for all $(k,h)\in[K]\times[H]$,

$$
\left\lVert\sum_{\tau=1}^{k-1}\phi^\tau_h
  \left[V^k_{h+1}(x^\tau_{h+1})
    -\mathbb{P}_hV^k_{h+1}(x^\tau_h,a^\tau_h)\right]
\right\rVert_{(\Lambda^k_h)^{-1}}
\le C dH\sqrt\chi,
$$

where $C$ is the absolute constant of the common concentration event, independent of $c_\beta$, and $\chi=\log(2(c_\beta+1)dT/p)$.

There is an absolute choice of $c_\beta>0$ such that, for every fixed measurable policy $\pi$, on $\mathcal{E}$ and for every $(x,a,h,k)\in\mathcal{S}\times\mathcal{A}\times[H]\times[K]$,

$$
\langle\phi(x,a),w^k_h\rangle-Q^\pi_h(x,a)
=\mathbb{P}_h\big(V^k_{h+1}-V^\pi_{h+1}\big)(x,a)+\Delta^k_h(x,a),
$$

for a residual satisfying

$$
|\Delta^k_h(x,a)|
\le\beta\sqrt{\phi(x,a)^{\mathsf T}(\Lambda^k_h)^{-1}\phi(x,a)}.
$$

The conclusion is conditional on the common event and concerns one fixed policy; it is not an unconditional regression guarantee.

## Depends on

- [Linear MDP](../linear-mdp.md)
- [LSVI-UCB](../lsvi-ucb.md)

## Proof depends on

- [Action values are linear in a linear MDP](../action-values-are-linear-in-a-linear-mdp.md)

## Expansion

Subtract the coefficient $w^\pi_h$ of the policy's linear action value from the ridge normal equations. The difference splits into regularization bias, the centred next-value sum controlled by $\mathcal{E}$, and a transition-expectation term. Linearity of the transition kernel turns the last term into $\mathbb{P}_h(V^k_{h+1}-V^\pi_{h+1})$ plus another regularization remainder. The bound $\lVert w^\pi_h\rVert_2\le2H\sqrt d$, integrated normalization, and a sufficiently large absolute $c_\beta$ absorb the remaining terms into the confidence radius.

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, "Provably Efficient Reinforcement Learning with Linear Function Approximation", *Proceedings of the 33rd Conference on Learning Theory*, PMLR 125, 2020. [Publisher version](https://proceedings.mlr.press/v125/jin20a.html). The event and numbering follow Lemmas B.3–B.4 and the proof of Lemma B.4, pp. 17–19, of [arXiv:1907.05388v2](https://arxiv.org/abs/1907.05388v2).
