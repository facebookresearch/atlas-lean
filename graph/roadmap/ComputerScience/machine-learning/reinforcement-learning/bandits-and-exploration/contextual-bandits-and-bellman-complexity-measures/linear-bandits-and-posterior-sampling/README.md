# Linear bandits and posterior sampling

Minimax lower bounds for stochastic linear bandits and regret guarantees for posterior sampling: linear Thompson sampling and the information-ratio analysis of Thompson sampling.

- [Information-theoretic analysis of Thompson sampling](information-ratio-analysis-of-thompson-sampling.md)
- [Minimax lower bound Omega(d sqrt T) for stochastic linear bandits](minimax-lower-bound-for-stochastic-linear-bandits.md)
- [Contextual bandits with a shared linear payoff parameter](shared-parameter-contextual-bandit.md)
- [Gaussian Thompson sampling with a fixed scale](fixed-scale-gaussian-thompson-sampling.md)
- [Confidence events and saturated arms for fixed-scale Thompson sampling](thompson-confidence-and-saturation.md)
- [One-round regret on the Thompson confidence events](thompson-regret-on-confidence-events.md)
- [Adjusted regret process for fixed-scale Thompson sampling](thompson-adjusted-regret-process.md)

## Two versions of linear Thompson sampling

Agrawal and Goyal's [ICML 2013 paper](https://proceedings.mlr.press/v28/agrawal13.pdf), §§2.1–2.3,
uses a single Gaussian draw per round with a scale set by the noise parameter $R$, dimension $d$ and
parameters $\epsilon$ and $\delta$. The five pages above on the shared-parameter setting and fixed-scale Thompson sampling follow its setting (§2.1), its Algorithm 1 (§2.2) and the definitions and the proof of Lemma 4 in its §3.2.

The separate [long version, arXiv:1209.3352v4](https://arxiv.org/pdf/1209.3352v4) of S. Agrawal and N. Goyal,
*Thompson Sampling for Contextual Bandits with Linear Payoffs* (2014), §§2.1–2.3 (pp. 4–6), uses
$v=R\sqrt{9d\ln(T/\delta)}$ for a known horizon and analyses $v_t=R\sqrt{9d\ln(t/\delta)}$ without it.
For dimension $d$, $N$ arms and $0<\delta<1$, its Theorem 1, equations (1) and (2), claims the smaller of
the following two orders for cumulative gap regret with probability at least $1-\delta$:

$$
O\!\left(d^{3/2}\sqrt T\,L\right),\qquad
O\!\left(d\sqrt{T\log N}\,L\right),\qquad
L=\ln T+\sqrt{\ln T\ln(1/\delta)}.
$$

These are the preprint's claims, not the bound in the proceedings. Its §3.2, Definitions 1–5 (p. 10),
compares an arm's gap with a multiple of its width to define saturation, whereas the proceedings compare
widths (§3.2, Definition 5, p. 132).

## Related topics

- [Bernoulli Thompson sampling](../../../../bayesian-inference-and-sampling/thompson-sampling/thompson-sampling.md)
- [Confidence ellipsoid of regularized least squares](../../multi-armed-bandits/linear-bandits/confidence-ellipsoid-of-regularized-least-squares.md)
- [Elliptical potential lemma](../../multi-armed-bandits/linear-bandits/elliptical-potential-lemma.md)
- [Azuma's inequality](../../../../../../Probability/concentration-inequalities/azuma-s-inequality/azuma-inequality.md)
