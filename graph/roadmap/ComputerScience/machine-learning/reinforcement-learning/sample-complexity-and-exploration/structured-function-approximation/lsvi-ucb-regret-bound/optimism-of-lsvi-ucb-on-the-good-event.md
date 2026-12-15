# Optimism of LSVI-UCB on the good event

Let $(\mathcal{S},\mathcal{A},H,\mathbb{P},r)$ be a [linear MDP](../linear-mdp.md) of dimension $d\ge1$ and horizon $H\ge1$, with a known measurable feature map $\phi$, a finite nonempty action set, deterministic rewards in $[0,1]$, $\lVert\phi(x,a)\rVert_2\le1$, $\max\{\lVert\mu_h(\mathcal{S})\rVert_2,\lVert\theta_h\rVert_2\}\le\sqrt d$, and the integrated normalization $\lVert\int g\,d\mu_h\rVert_2\le\sqrt d$ for every measurable $g:\mathcal{S}\to[0,1]$. Fix $K\ge1$ and $p\in(0,1)$. Run [LSVI-UCB](../lsvi-ucb.md) for $K$ episodes with $T=KH$, $\lambda=1$, $\iota=\log(2dT/p)$ and $\beta=c_\beta dH\sqrt\iota$. Let $\mathcal{E}$ be the common event that, for every $(k,h)\in[K]\times[H]$,

$$
\left\lVert\sum_{\tau=1}^{k-1}\phi^\tau_h
  \left[V^k_{h+1}(x^\tau_{h+1})
    -\mathbb{P}_hV^k_{h+1}(x^\tau_h,a^\tau_h)\right]
\right\rVert_{(\Lambda^k_h)^{-1}}
\le C dH\sqrt{\log(2(c_\beta+1)dT/p)}.
$$

where $C$ is the absolute constant of the common concentration event, independent of $c_\beta$.

For the absolute choice of $c_\beta$ in the ridge-error decomposition, on $\mathcal{E}$ the action-value estimates of [LSVI-UCB](../lsvi-ucb.md) are optimistic:

$$
Q^k_h(x,a)\ge Q^\star_h(x,a)
$$

for every $(x,a,h,k)\in\mathcal{S}\times\mathcal{A}\times[H]\times[K]$.

## Depends on

- [Linear MDP](../linear-mdp.md)
- [LSVI-UCB](../lsvi-ucb.md)

## Proof depends on

- [LSVI-UCB ridge-regression error decomposition](lsvi-ucb-ridge-regression-error-decomposition.md)

## Expansion

Proceed backwards in $h$. At $h=H$, both next-stage values vanish, so the ridge-error decomposition and the confidence bonus place $Q^\star_H$ below the optimistic estimate; the cap at $H$ is compatible with $Q^\star_H\le H$. If $Q^k_{h+1}\ge Q^\star_{h+1}$, then $V^k_{h+1}\ge V^\star_{h+1}$, so the transition-expectation term in the decomposition for the optimal policy is nonnegative. Adding the bonus and applying the cap therefore gives $Q^k_h\ge Q^\star_h$.

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, "Provably Efficient Reinforcement Learning with Linear Function Approximation", *Proceedings of the 33rd Conference on Learning Theory*, PMLR 125, 2020. [Publisher version](https://proceedings.mlr.press/v125/jin20a.html). The statement and induction follow Lemma B.5, p. 19, of [arXiv:1907.05388v2](https://arxiv.org/abs/1907.05388v2).
