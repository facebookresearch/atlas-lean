# Bias of projected linear TD(0) along a Markov trajectory

In the setting of [the mean direction of linear TD(0)](td-mean-direction-is-a-pseudo-gradient.md), with its $h_\theta$, $\bar h$ and $\theta^*$, let $(s_t)_{t\ge0}$ be a Markov chain with transition matrix $P$ whose initial state has the stationary law $\pi$. Let $O_t=(s_t,r_t,s_{t+1})$, where the rewards are independent given the chain, the law of $r_t$ depends only on $(s_t,s_{t+1})$, and $|r_t|\le r_{\max}$. Let $R\ge\lVert\theta^*\rVert_2$, let $\Pi_R$ be the orthogonal projection onto the closed ball of radius $R$ around $0$, let $G=r_{\max}+2R$ and, for a fixed $\theta_0$ with $\lVert\theta_0\rVert_2\le R$ and fixed steps $\alpha_t\ge0$,

$$
\theta_{t+1}=\Pi_R\bigl(\theta_t+\alpha_t\,h_{\theta_t}(O_t)\bigr).
$$

Then $\lVert h_\theta(O_t)\rVert_2\le G$ whenever $\lVert\theta\rVert_2\le R$, and for all integers $t,\tau\ge0$

$$
\mathbb E\bigl\langle h_{\theta_t}(O_t)-\bar h(\theta_t),\ \theta_t-\theta^*\bigr\rangle\le4G^2d(\tau)+6G^2\sum_{i=\max(0,t-\tau)}^{t-1}\alpha_i ,
$$

where $d(\tau)=\max_{i\in S}\lVert P^\tau(i,\cdot)-\pi\rVert_{\mathrm{TV}}$ is the [distance to stationarity](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/mixing-time-bounds/coupling-and-total-variation-mixing/distance-to-stationarity-and-mixing-time.md).

For independent observations the left side is $0$. Here it need not vanish, since $\theta_t$ depends on the states before $s_t$.

## Depends on

- [The mean direction of linear TD(0) is a pseudo-gradient](td-mean-direction-is-a-pseudo-gradient.md)
- [Distance to stationarity and total-variation mixing time](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/mixing-time-bounds/coupling-and-total-variation-mixing/distance-to-stationarity-and-mixing-time.md)

## Proof depends on

- [Nonexpansiveness of nearest-point selection](../../../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/norm-sub-le-of-is-nearest-point.md)

## Expansion

A good expansion first finds the place of this bound in the paper of Bhandari, Russo and Singal, and then replaces $\theta_t$ by the iterate $\tau$ steps earlier, which determines the law of $O_t$ up to the distance $d(\tau)$.

## Sources

- J. Bhandari, D. Russo and R. Singal, *A finite time analysis of temporal difference learning with linear function approximation*, Operations Research 69(3), 950-973, 2021, Theorems 2 and 3, with numbering as in arXiv:1806.02450v2, <https://doi.org/10.1287/opre.2020.2024>, for the use of such a bound (not read; unverified). The form given here and its proof are derived here.
