# Full information is optimal for a purely psychological agent

In [an agent with psychological preferences](agent-with-psychological-preferences.md), let $\Theta = \{0, 1\}$ and identify a belief with the probability $\nu \in [0, 1]$ of the state $1$, so that the prior is $\mu \in (0, 1)$, let $A$ be a single action and let $u(a, \theta, \nu) = -\nu(1 - \nu)$, the negative of the variance of the state under the agent's belief. Then full information, the policy $(1 - \mu)\delta_0 + \mu\delta_1$, is optimal.

## Proof sketch

Full information leaves the agent at beliefs $0$ or $1$, where $-\nu(1 - \nu) = 0$, so its value is $0$; every policy has value $\int -\nu(1 - \nu)\, dp(\nu) \le 0$.

## Depends on

- [An agent with psychological preferences](agent-with-psychological-preferences.md)

## Proof depends on

None: the proof compares values directly.

## Sources

- E. Lipnowski and L. Mathevet, "Disclosure to a psychological audience", *American Economic Journal: Microeconomics* 10(4) (2018), 67–93, <https://doi.org/10.1257/mic.20160247>: Section I, model (a), and Appendix A, prescription (a). Read in the published version.
