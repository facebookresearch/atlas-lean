# Finite-time bounds for projected linear TD(0) on a Markov trajectory

In the setting of [the bias of projected linear TD(0) along a Markov trajectory](bias-of-projected-td-along-a-markov-trajectory.md), with a chain that starts in its stationary law, $R\ge\lVert\theta^*\rVert_2$, $\lVert\theta_0\rVert_2\le R$ and $G=r_{\max}+2R$, let $\bar\theta_T=\frac1T\sum_{t<T}\theta_t$ for $T\ge1$, let $\omega>0$ be the smallest eigenvalue of $\Sigma$, and let $t_{\mathrm{mix}}$ be the [mixing time](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/mixing-time-bounds/coupling-and-total-variation-mixing/distance-to-stationarity-and-mixing-time.md) of $P$, supposed finite where it occurs.

1. If $\alpha_t=1/\sqrt T$ for $t<T$, then

    $$
    \mathbb E\lVert\bar\theta_T-\theta^*\rVert_\Sigma^2\le\frac{\lVert\theta_0-\theta^*\rVert_2^2+G^2\bigl(9+12\,t_{\mathrm{mix}}(1/\sqrt T)\bigr)}{2\sqrt T\,(1-\gamma)} .
    $$

2. If $\alpha_t=\alpha$ for all $t$ with $0<\alpha<\frac1{2\omega(1-\gamma)}$, then

    $$
    \mathbb E\lVert\theta_T-\theta^*\rVert_2^2\le e^{-2\alpha(1-\gamma)\omega T}\lVert\theta_0-\theta^*\rVert_2^2+\frac{\alpha\,G^2\bigl(9+12\,t_{\mathrm{mix}}(\alpha)\bigr)}{2(1-\gamma)\omega} .
    $$

3. If $\alpha_t=\frac1{\omega(1-\gamma)(t+1)}$, then

    $$
    \mathbb E\lVert\bar\theta_T-\theta^*\rVert_\Sigma^2\le\frac{G^2\bigl(9+12\,t_{\mathrm{mix}}(\alpha_T)\bigr)}{T\,(1-\gamma)^2\omega}\,(1+\log T) .
    $$

If $P$ is irreducible and aperiodic, the mixing times are finite and grow at most logarithmically: $t_{\mathrm{mix}}(\varepsilon)=O(\log(1/\varepsilon))$ for $\varepsilon\to0$.

## Depends on

- [The mean direction of linear TD(0) is a pseudo-gradient](td-mean-direction-is-a-pseudo-gradient.md)
- [Bias of projected linear TD(0) along a Markov trajectory](bias-of-projected-td-along-a-markov-trajectory.md)
- [Distance to stationarity and total-variation mixing time](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/mixing-time-bounds/coupling-and-total-variation-mixing/distance-to-stationarity-and-mixing-time.md)

## Proof depends on

- [The mean direction of linear TD(0) is a pseudo-gradient](td-mean-direction-is-a-pseudo-gradient.md), its item 1
- [Bias of projected linear TD(0) along a Markov trajectory](bias-of-projected-td-along-a-markov-trajectory.md)
- [Feature norm equivalence for linear TD](linear-td-feature-norm-equivalence.md): the comparison $\omega\lVert x\rVert_2^2\le\lVert x\rVert_\Sigma^2$, for items 2 and 3
- [Nonexpansiveness of nearest-point selection](../../../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/norm-sub-le-of-is-nearest-point.md)
- [The convergence theorem](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/exists-tv-dist-pow-le.md), for the growth of the mixing times.

## Expansion

A good expansion first compares the statement with the cited theorem, in particular its assumption on the initial state and its definition of the mixing time, and then gives a page for the recursion of the mean squared distance to $\theta^*$.

## Sources

- J. Bhandari, D. Russo and R. Singal, *A finite time analysis of temporal difference learning with linear function approximation*, Operations Research 69(3), 950-973, 2021, Theorems 2 and 3, with numbering as in arXiv:1806.02450v2, <https://doi.org/10.1287/opre.2020.2024>, for the bounds on a Markov trajectory, with $24$ in place of $12$ in item 3 (not read; unverified). The proof is derived here.
