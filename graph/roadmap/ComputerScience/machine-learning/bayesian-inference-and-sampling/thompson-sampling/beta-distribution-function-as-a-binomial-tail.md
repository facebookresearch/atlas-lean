# Distribution function of a beta law with integer parameters as a binomial tail

Let $a \ge 1$ and $b \ge 1$ be integers and let $y \in [0, 1]$. The distribution function at $y$ of the beta law with
parameters $a$ and $b$ is one minus the probability that a binomial variable with $a + b - 1$ trials and success
probability $y$ is at most $a - 1$:

$$
\frac{(a + b - 1)!}{(a - 1)!\,(b - 1)!} \int_0^y x^{a - 1} (1 - x)^{b - 1} \, dx
= 1 - \sum_{k=0}^{a-1} \binom{a + b - 1}{k} y^k (1 - y)^{a + b - 1 - k}.
$$

with $0^0 = 1$. The integral is the [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
over $[0, y]$.

## Depends on

- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

None.

## Sources

- E. Kaufmann, N. Korda and R. Munos, "Thompson Sampling: An Asymptotically Optimal Finite-Time Analysis", in *Algorithmic Learning Theory (ALT 2012)*, Lecture Notes in Computer Science 7568, Springer, 2012, 199–213; the version read is arXiv:1205.4217v2, whose numbering and pages are used here, <https://arxiv.org/abs/1205.4217v2>: Section 2, the expression of beta distribution functions through binomial ones (p. 3), which the source recalls from earlier work on Bayesian bandit algorithms and states for the parameters of the beta posteriors, positive integers. The source writes it with the distribution functions; the page writes them out.
