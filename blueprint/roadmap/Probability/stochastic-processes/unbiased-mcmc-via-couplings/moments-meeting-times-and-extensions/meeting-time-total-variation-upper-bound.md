# Total-variation upper bound from L-lag meeting times

The distribution of the meeting time $\tau^{(L)}$ of an $L$-lag faithful coupling yields an explicit, computable upper bound on the total-variation distance $\|\pi_0 P^t - \pi\|_{\mathrm{TV}}$ without requiring analytic drift or minorization constants.

Let $(X_t, Y_{t-L})_{t \ge L}$ be an $L$-lag faithful coupling ($L \ge 1$) of a Markov kernel $P$ with initial law $\pi_0$ and invariant probability measure $\pi$, and let $\tau^{(L)} = \inf\{t \ge L : X_t = Y_{t-L}\}$. Assume $\|\pi_0 P^t - \pi\|_{\mathrm{TV}} \to 0$ as $t \to \infty$ and $\mathbb{E}[\tau^{(L)}] < \infty$. Then for every integer $t \ge 0$,

$$
\|\pi_0 P^t - \pi\|_{\mathrm{TV}} \le \mathbb{E}\left[\max\left(0, \left\lceil \frac{\tau^{(L)} - L - t}{L} \right\rceil\right)\right] = \sum_{j=1}^\infty \mathbb{P}\bigl(\tau^{(L)} > t + j L\bigr).
$$

In particular, independent replicates of $\tau^{(L)}$ yield an unbiased Monte Carlo estimator of a rigorous upper bound on $\|\pi_0 P^t - \pi\|_{\mathrm{TV}}$ for every $t \ge 0$.

## Proof sketch

By the triangle inequality for total variation along step-size-$L$ shifts and convergence $\pi_0 P^{t + jL} \to \pi$ in total variation,

$$
\|\pi_0 P^t - \pi\|_{\mathrm{TV}} \le \sum_{j=1}^\infty \|\pi_0 P^{t + (j-1)L} - \pi_0 P^{t + jL}\|_{\mathrm{TV}}.
$$

Since $X_{t + jL} \sim \pi_0 P^{t + jL}$ and $Y_{t + (j-1)L} \sim \pi_0 P^{t + (j-1)L}$, the coupling inequality bounds the $j$-th summand by $\mathbb{P}(X_{t+jL} \ne Y_{t+(j-1)L}) = \mathbb{P}(\tau^{(L)} > t + jL)$. Evaluating $\sum_{j=1}^\infty \mathbf{1}_{\tau^{(L)} > t + jL} = \max(0, \lceil (\tau^{(L)} - L - t)/L \rceil)$ completes the proof.

## Depends on

- [Lagged faithful coupling of Markov chains](../glynn-rhee-and-coupled-telescoping/lagged-faithful-coupling-of-markov-chains.md)
- [Markovian couplings bound total-variation mixing](../../../markov-chains/mixing-time-bounds/coupling-and-total-variation-mixing/markovian-coupling-bound.md)
- [Total variation distance between finite measures](../../../convergence-of-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [Lagged faithful coupling of Markov chains](../glynn-rhee-and-coupled-telescoping/lagged-faithful-coupling-of-markov-chains.md)
- [Markovian couplings bound total-variation mixing](../../../markov-chains/mixing-time-bounds/coupling-and-total-variation-mixing/markovian-coupling-bound.md)
- [Total variation distance between finite measures](../../../convergence-of-measures/total-variation-distance/total-variation-dist.md)

## Sources

- N. Biswas, P. E. Jacob, and P. Vanetti, *Estimating convergence of Markov chains with L-lag couplings*, Advances in Neural Information Processing Systems 32 (2019), 7391–7401, Theorem 2.1, [NeurIPS Proceedings](https://proceedings.neurips.cc/paper/2019/hash/aec851e565646f6835e915293381e20a-Abstract.html).
