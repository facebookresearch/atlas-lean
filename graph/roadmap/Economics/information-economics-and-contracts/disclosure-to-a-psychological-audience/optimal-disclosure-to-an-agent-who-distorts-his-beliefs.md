# Optimal disclosure to an agent who distorts his beliefs

In [an agent with psychological preferences](agent-with-psychological-preferences.md), let $\Theta = \{0, 1\}$ and identify a belief with the probability $\nu \in [0, 1]$ of the state $1$. Let $A$ be a compact subset of $(-\infty, 1]$, $\delta \in [0, 1]$, $\tilde u(a) = -\tfrac12 a^2$, and

$$
u(a, \theta, \nu) = \mathbb{E}_{\hat\theta \sim \nu^*(\nu)}\big[\tilde u(a) + \delta\,\tilde u(1 + \hat\theta - a)\big],
$$

where, for constants $0 < \underline\nu < \bar\nu < 1$ and $\alpha > 0$ with $\alpha(\bar\nu - \underline\nu) \le 1$, $\nu^*(\nu) = 0$ for $\nu \le \underline\nu$, $\nu^*(\nu) = \alpha(\nu - \underline\nu)$ for $\underline\nu \le \nu \le \bar\nu$, and $\nu^*(\nu) = \alpha(\bar\nu - \underline\nu)$ for $\nu \ge \bar\nu$. Then some optimal policy is supported on $\{0, \underline\nu, \bar\nu, 1\}$.

## Proof sketch

For each $a$,

$$
u(a, \nu) = \tilde u(a) + \delta\big[(1 - \nu^*(\nu))\tilde u(1 - a) + \nu^*(\nu)\tilde u(2 - a)\big]
$$

is affine in $\nu^*(\nu)$, and $\nu^*$ is affine on each of $[0, \underline\nu]$, $[\underline\nu, \bar\nu]$ and $[\bar\nu, 1]$. So these three intervals form a $u(a, \cdot)$-cover for every $a$, hence a $U$-cover by the reduction part of [the method of posterior covers](method-of-posterior-covers.md); its outer points are $0, \underline\nu, \bar\nu, 1$, since every other belief is interior to one of the intervals. The optimal-support part gives the conclusion. The proof uses the optimal-support part, linked under Proof depends on.

## Depends on

- [An agent with psychological preferences](agent-with-psychological-preferences.md)

## Proof depends on

- [The method of posterior covers](method-of-posterior-covers.md)

## Sources

- E. Lipnowski and L. Mathevet, "Disclosure to a psychological audience", *American Economic Journal: Microeconomics* 10(4) (2018), 67–93, <https://doi.org/10.1257/mic.20160247>: Appendix A, model (g) (after Brunnermeier, Papakonstantinou and Parker) and prescription (g). This page states the four-point conclusion given by the cover. Read in the published version.
