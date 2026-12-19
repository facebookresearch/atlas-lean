# Optimism of LSVI-UCB on the good event

Let $(\mathcal{S},\mathcal{A},H,\mathbb{P},r)$ be a [linear MDP](../linear-mdp.md) of dimension $d\ge1$ and horizon $H\ge1$, with a known measurable feature map $\phi$, a finite nonempty action set, deterministic rewards in $[0,1]$, $\lVert\phi(x,a)\rVert_2\le1$, $\max\{\lVert\mu_h(\mathcal{S})\rVert_2,\lVert\theta_h\rVert_2\}\le\sqrt d$, and the integrated normalization $\lVert\int g\,d\mu_h\rVert_2\le\sqrt d$ for every measurable $g:\mathcal{S}\to[0,1]$. Fix $K\ge1$ and $p\in(0,1)$.

For a function $f:\mathcal{S}\to\mathbb{R}$, write $\mathbb{P}_hf(x,a)=\int f(x')\,\mathbb{P}_h(dx'\mid x,a)$. For [LSVI-UCB](../lsvi-ucb.md), put $V^k_h(x)=\max_{a\in\mathcal{A}}Q^k_h(x,a)$. Write $Q^\star_h$ for the optimal action value and $V^\star_h(x)=\max_{a\in\mathcal{A}}Q^\star_h(x,a)$.

Let $C>0$ and $c_\beta>0$ be the same absolute constants fixed on the [ridge-regression error decomposition](lsvi-ucb-ridge-regression-error-decomposition.md): $C$ is the event constant of Lemma B.3 of the cited source, and $c_\beta$ is chosen for it as in Lemma B.4. Run LSVI-UCB for $K$ episodes with $T=KH$, $\lambda=1$, $\iota=\log(2dT/p)$ and $\beta=c_\beta dH\sqrt\iota$. Write $\Lambda^k_h$ for its Gram matrix and $\phi^\tau_h=\phi(x^\tau_h,a^\tau_h)$. Let $\mathcal{E}$ be the event that, for every $(k,h)\in[K]\times[H]$,

$$
\left\lVert\sum_{\tau=1}^{k-1}\phi^\tau_h
  \left[V^k_{h+1}(x^\tau_{h+1})
    -\mathbb{P}_hV^k_{h+1}(x^\tau_h,a^\tau_h)\right]
\right\rVert_{(\Lambda^k_h)^{-1}}
\le C dH\sqrt{\log(2(c_\beta+1)dT/p)}.
$$

On $\mathcal{E}$ the action-value estimates are optimistic:

$$
Q^k_h(x,a)\ge Q^\star_h(x,a)
$$

for every $(x,a,h,k)\in\mathcal{S}\times\mathcal{A}\times[H]\times[K]$.

## Depends on

- [Linear MDP](../linear-mdp.md)
- [LSVI-UCB](../lsvi-ucb.md)
- [LSVI-UCB ridge-regression error decomposition](lsvi-ucb-ridge-regression-error-decomposition.md)

## Expansion

Proceed backwards in $h$. At $h=H$, both next-stage values vanish, so the ridge-error decomposition and the confidence bonus place $Q^\star_H$ below the optimistic estimate; the cap at $H$ is compatible with $Q^\star_H\le H$. If $Q^k_{h+1}\ge Q^\star_{h+1}$, then $V^k_{h+1}\ge V^\star_{h+1}$, so the transition-expectation term in the decomposition for the optimal policy is nonnegative. Adding the bonus and applying the cap therefore gives $Q^k_h\ge Q^\star_h$.

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, "Provably Efficient Reinforcement Learning with Linear Function Approximation", *Proceedings of the 33rd Conference on Learning Theory*, PMLR 125, 2020. [Publisher version](https://proceedings.mlr.press/v125/jin20a.html). The statement and induction follow Lemma B.5, p. 19, of [arXiv:1907.05388v2](https://arxiv.org/abs/1907.05388v2).
