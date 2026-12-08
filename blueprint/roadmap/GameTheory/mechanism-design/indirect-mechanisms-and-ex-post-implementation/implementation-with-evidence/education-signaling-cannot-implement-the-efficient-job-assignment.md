# Education signaling cannot implement the efficient job assignment

In the [environment with evidence](mechanisms-with-evidence-and-nash-implementation.md), let $n \ge 2$ workers have abilities $\theta = (\theta_1, \dots, \theta_n) \in \Theta = \mathbb{R}^n_+$, let $A = \{1, \dots, n\} \times \mathbb{R}_+$ (a job assignment and a wage), and let $f(\theta) = (i^*(\theta), \theta_{i^*(\theta)})$ with $i^*(\theta) = \max(\arg\max_i \theta_i)$: the most able worker gets the job at his marginal product. Each worker chooses education $e_i \in \mathbb{R}_+$, with separable utility $U_i(a, e_i, \theta) = u_i(a) - c_i(e_i, \theta_i)$, where $c_i(0, \theta_i) = 0$ and $c_i$ is strictly increasing in $e_i$ and strictly decreasing in $\theta_i$. Then $f$ is not [evidence-monotonic](evidence-monotonicity.md), so it is not [implementable](implementable-social-choice-functions-are-evidence-monotonic.md).

## Proof sketch

Least-cost education is $0$ in every state, so the only candidate for $e^*$ is $e^*(\theta) = (0, \dots, 0)$. For $\theta' \le \theta$ componentwise, the hypothesis of part (ii) reads: for all $i$, $a$ and $e'_i$, $c_i(e'_i, \theta_i) \ge u_i(a) - u_i(f(\theta))$ implies $c_i(e'_i, \theta'_i) \ge u_i(a) - u_i(f(\theta))$, which holds since $c_i(e'_i, \theta'_i) \ge c_i(e'_i, \theta_i)$. Take $\theta = (1, \dots, 1)$ and $\theta'$ equal to $\theta$ with $\theta'_n = 1/2$; then $\theta' \le \theta$, but $f(\theta) = (n, 1)$ and $f(\theta') = (n-1, 1)$ differ, so part (ii) fails.

## Depends on

- [Mechanisms with evidence and Nash implementation](mechanisms-with-evidence-and-nash-implementation.md)
- [Evidence monotonicity](evidence-monotonicity.md)

## Proof depends on

- [Implementable social choice functions are evidence-monotonic](implementable-social-choice-functions-are-evidence-monotonic.md)

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 3, Example 3 and footnote 16 (p. 334).
