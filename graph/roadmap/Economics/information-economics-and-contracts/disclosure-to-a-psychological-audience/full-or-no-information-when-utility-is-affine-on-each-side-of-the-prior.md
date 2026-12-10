# Full or no information when utility is affine on each side of the prior

In [an agent with psychological preferences](agent-with-psychological-preferences.md), let $\Theta = \{0, 1\}$ and identify a belief with the probability $\nu \in [0, 1]$ of the state $1$, so that the prior is $\mu \in (0, 1)$, and suppose that for every $a \in A$ the function $u(a, \cdot)$ is affine on $[0, \mu]$ and on $[\mu, 1]$. Then no information, $\delta_\mu$, or full information, $(1 - \mu)\delta_0 + \mu\delta_1$, is optimal. This applies to

1. a prior-biased agent, $u(a, \theta, \nu) = u_C(a, \theta) - \rho|\nu - \mu|$ with $\rho > 0$;
2. a loss-averse agent,

    $$
    u(a, \theta, \nu) = u_C(a, \theta) + g\big(\mathbb{E}_{\hat\theta \sim \nu} u_C(a, \hat\theta) - \mathbb{E}_{\hat\theta \sim \mu} u_C(a, \hat\theta)\big)
    $$

    with $g(x) = k(1 + \epsilon \mathbf 1\{x < 0\})x$ for constants $k$ and $\epsilon > 0$;

each with a classical utility $u_C$ for which the model's continuity assumption holds.

## Proof sketch

In both examples the argument of the psychological term is affine in $\nu$ and vanishes at $\nu = \mu$, and the psychological term is linear on each side of $0$, so $u(a, \cdot)$ is affine on $[0, \mu]$ and on $[\mu, 1]$. Then $\{[0, \mu], [\mu, 1]\}$ is a $u(a, \cdot)$-cover for every $a$, hence a $U$-cover by the reduction part of [the method of posterior covers](method-of-posterior-covers.md), with outer points $\{0, \mu, 1\}$. By the optimal-support part some optimal policy is supported on $\{0, \mu, 1\}$; a policy there with mean $\mu$ has the form $(1 - \lambda)\delta_\mu + \lambda[(1 - \mu)\delta_0 + \mu\delta_1]$ with $\lambda \in [0, 1]$, and its value is affine in $\lambda$, so $\lambda = 0$ or $\lambda = 1$ is optimal.

The proof uses the optimal-support part of [the method of posterior covers](method-of-posterior-covers.md), linked under Proof depends on.

## Depends on

- [An agent with psychological preferences](agent-with-psychological-preferences.md)

## Proof depends on

- [The method of posterior covers](method-of-posterior-covers.md)

## Sources

- E. Lipnowski and L. Mathevet, "Disclosure to a psychological audience", *American Economic Journal: Microeconomics* 10(4) (2018), 67–93, <https://doi.org/10.1257/mic.20160247>: Section I, model (b); Appendix A, model (f) and prescriptions (b) and (f). This page takes gain-loss functions proportional to $(1 + \epsilon \mathbf 1\{x < 0\})x$ as its hypothesis, as in prescription (f). Read in the published version.
