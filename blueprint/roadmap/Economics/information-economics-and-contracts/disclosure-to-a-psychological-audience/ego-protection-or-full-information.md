# Ego protection or full information

In [an agent with psychological preferences](agent-with-psychological-preferences.md), let $\Theta = \{0, 1\}$ and identify a belief with the probability $\nu \in [0, 1]$ of the state $1$, so that the prior is $\mu \in (0, 1)$, let $\underline e \in (0, 1)$ with $\mu \ge \underline e$, and let

$$
u(a, \theta, \nu) = u_C(a, \theta) + \mathbf 1\{\nu \ge \underline e\}
$$

for a classical utility $u_C$, with $A$ compact and $u_C(\cdot, \theta)$ continuous. Then one of the following two policies is optimal: full information, $(1 - \mu)\delta_0 + \mu\delta_1$, or the policy supported on $\{\underline e, 1\}$ with mean $\mu$.

## Proof sketch

The ego term is convex on $[0, \underline e]$, where it is $0$ except for the value $1$ at the end point, and constant on $[\underline e, 1]$, and $\max_a \mathbb{E}_\nu u_C(a, \theta)$ is convex, so $\{[0, \underline e], [\underline e, 1]\}$ is a $U$-cover by the reduction part of [the method of posterior covers](method-of-posterior-covers.md), with outer points $\{0, \underline e, 1\}$. By the optimal-support part some optimal policy is supported there. The policies on $\{0, \underline e, 1\}$ with mean $\mu$ form a segment whose end points are the two policies named, and the value is affine along it.

The proof uses the optimal-support part of [the method of posterior covers](method-of-posterior-covers.md), linked under Proof depends on.

## Depends on

- [An agent with psychological preferences](agent-with-psychological-preferences.md)

## Proof depends on

- [The method of posterior covers](method-of-posterior-covers.md)

## Sources

- E. Lipnowski and L. Mathevet, "Disclosure to a psychological audience", *American Economic Journal: Microeconomics* 10(4) (2018), 67–93, <https://doi.org/10.1257/mic.20160247>: Appendix A, model (d) (a version of Kőszegi's ego utility with a step function) and prescription (d), which treats the case $\mu \ge \underline e$. Read in the published version.
