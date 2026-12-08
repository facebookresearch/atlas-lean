# Output shares are evidence-monotonic when output can be understated

A principal divides a sum $M > 0$ among $n$ agents: $A = \{a \in \mathbb{R}^n_+ : \sum_i a_i \le M\}$, the state is the output vector $\theta \in \Theta = \mathbb{R}^n_+$, each agent can show any output up to his own, $E_i = \mathbb{R}_+$ with $E^\ell_i(\theta) = [0, \theta_i]$, evidence is hard, and $u_i(a, \theta)$ is strictly increasing in $a_i$. Then every social choice function $f$ with $f_i(\theta) < M$ for all $i$ and $\theta$ is evidence-monotonic, verified by $e^*(\theta) = \theta$ in the [hard-evidence characterization](hard-evidence-characterization-of-evidence-monotonicity.md).

## Proof sketch

For $\theta' \neq \theta$ pick $i$ with $\theta'_i \neq \theta_i$. If $\theta'_i < \theta_i$, then $e^*_i(\theta) = \theta_i \notin [0, \theta'_i]$, so the first part of $(**)$ fails. If $\theta'_i > \theta_i$, then $E^\ell_i(\theta') \not\subseteq E^\ell_i(\theta)$, and $f(\theta)$ does not maximize $u_i(\cdot, \theta')$, since giving $i$ more of the remaining $M - f_i(\theta) > 0$ is better for him; so the second part fails.

## Depends on

- [Mechanisms with evidence and Nash implementation](../implementation-with-evidence/mechanisms-with-evidence-and-nash-implementation.md)
- [Evidence monotonicity](../implementation-with-evidence/evidence-monotonicity.md)

## Proof depends on

- [Hard-evidence characterization of evidence monotonicity](hard-evidence-characterization-of-evidence-monotonicity.md)

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 5.1, Example 6 (p. 343).
