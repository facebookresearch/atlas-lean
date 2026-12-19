# High-probability regret for fixed-scale Thompson sampling

The question is which hypotheses justify the regret rate in Agrawal and Goyal's ICML Theorem 1.
Consider the shared-parameter contextual bandit with $N$ arms, dimension $d$, horizon $T$ and noise parameter
$R\ge 0$. For $0<\epsilon<1$ and $0<\delta<1$, use Algorithm 1 with
$v=R\sqrt{(24d/\epsilon)\ln(1/\delta)}$.

**Published claim (not a settled bound in this generality).** Theorem 1 states that with probability at least
$1-\delta$, the cumulative gap regret satisfies

$$
\mathcal R(T)=O\!\left(\frac{d^2}{\epsilon}\sqrt{T^{1+\epsilon}}\,\ln(Td)\ln(1/\delta)\right).
$$

The rate is in the horizon $T$ and has no factor depending on the number of arms. The setting in §2.1 allows
$R=0$, for which the scale in §2.2 vanishes. No guarantee at that endpoint is asserted here.

## Expansion

- Identify a settled range of parameters for the bound that excludes the zero-scale obstruction.
- Check the self-normalized estimate and Gaussian concentration in Lemma 1 for that range.
- Establish the anti-concentration needed for Lemma 3, accounting for the additive $1$ in $\ell(T)$ and optimal arms of zero width.
- Justify the supermartingale property of the adjusted regret process and apply the supermartingale form of Azuma's inequality.
- Bound the sum of the played widths and combine the probability estimates at confidence $1-\delta$.

## Depends on

- [Contextual bandits with a shared linear payoff parameter](shared-parameter-contextual-bandit.md)
- [Gaussian Thompson sampling with a fixed scale](fixed-scale-gaussian-thompson-sampling.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Real power of a real number](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)

## Proof depends on

- [Confidence events and saturated arms for fixed-scale Thompson sampling](thompson-confidence-and-saturation.md)
- [One-round regret on the Thompson confidence events](thompson-regret-on-confidence-events.md)
- [Adjusted regret process for fixed-scale Thompson sampling](thompson-adjusted-regret-process.md)
- [Self-normalized bound for vector-valued martingales](../../sample-complexity-and-exploration/structured-function-approximation/self-normalized-bound-for-vector-martingales.md)
- [Two-sided Gaussian tail](../../../../../Probability/high-dimensional-probability/generic-chaining-and-gaussian-processes/gaussian-real-abs-tail.md)
- [Martingales, submartingales and supermartingales](../../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md)
- The supermartingale tail inequality of Appendix A.2, Lemma 6, and the width sum in Appendix A.5.

## Sources

- S. Agrawal and N. Goyal, [*Thompson Sampling for Contextual Bandits with Linear Payoffs*](https://proceedings.mlr.press/v28/agrawal13.pdf), ICML 2013, PMLR 28(3), §§2.1–2.3, Algorithm 1, Theorem 1 and Remark 3 (pp. 129–130, setting and claimed rate); §3.2, Lemmas 1–4 and proof of Theorem 1 (pp. 132–134, proof steps).
- S. Agrawal and N. Goyal, [supplement to *Thompson Sampling for Contextual Bandits with Linear Payoffs*](https://proceedings.mlr.press/v28/agrawal13-supp.pdf), ICML 2013, Appendix A.2–A.5 (PDF pp. 1–2, concentration, anti-concentration and sum of widths).
