# Averaging spread variations below the plan

In the setting of the lemma on [spreading a positive variation](spreading-a-positive-variation-over-nearby-fibers.md), the average

$$\tilde\sigma = \frac{1}{\mu(A_1) \cdots \mu(A_n)} \int_{A_1 \times \dots \times A_n} \sigma_{t_1, \dots, t_n}\,d\mu(t_1) \cdots d\mu(t_n)$$

is a positive [variation](variations-of-martingale-transport-plans.md) with $\tilde\sigma^+ \le \pi$; hence $\pi - \tilde\sigma$ is a martingale transport plan with the marginals of $\pi$ and strictly smaller cost.

## Depends on

- [Spreading a positive variation over nearby fibers](spreading-a-positive-variation-over-nearby-fibers.md)

## Proof depends on

- [Spreading a positive variation over nearby fibers](spreading-a-positive-variation-over-nearby-fibers.md)

## Expansion

The proof averages the inequalities

$$\sigma_{t_1, \dots, t_n}^+ \le \sum_i \mu(A_i)\, \delta_{t_i} \otimes \pi_{t_i}$$

to get $\tilde\sigma^+ \le \pi|_{\bigcup_i A_i \times \mathbb R}$, and positivity from the positivity of each $\sigma_{t_1, \dots, t_n}$. A proof must establish: the measurability of $(t_1, \dots, t_n) \mapsto \sigma_{t_1, \dots, t_n}$, so that the integral is defined, through a measurable version of the construction; and that the positive part of an average is bounded by the average of the positive parts. Until these are in place, this page is not ready.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix B.2, Lemma B.7 and its proof.
