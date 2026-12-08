# A necessary condition with state-independent preferences

In a hard-evidence setting (the [environment with evidence](../implementation-with-evidence/mechanisms-with-evidence-and-nash-implementation.md)), write $E^\ell_i(\theta)$ for player $i$'s costless evidence at $\theta$ and $E^\ell(\theta) = \prod_i E^\ell_i(\theta)$; preferences mean outcome preferences $u_i(a, \theta)$. Suppose outcome preferences are state-independent ($u_i(a, \theta) \ge u_i(b, \theta)$ implies $u_i(a, \theta') \ge u_i(b, \theta')$) and the evidence structure is [normal](normal-evidence-structures.md). If $f$ is implementable, then for all $\theta, \theta'$, if every player $i$ has $E^\ell_i(\theta) = E^\ell_i(\theta')$, or $f(\theta) \in \arg\max_a u_i(a, \theta')$ and $E^\ell_i(\theta) \subseteq E^\ell_i(\theta')$, then $f(\theta) = f(\theta')$. This implies the measurability condition, that $E^\ell(\theta) = E^\ell(\theta')$ implies $f(\theta) = f(\theta')$ for all $\theta, \theta'$, to which it is equivalent under [non-satiation](non-satiation.md). Without state-independent preferences measurability is not necessary: $f^*$ in the [four-state example](evidence-monotonicity-in-a-four-state-example.md) is implementable while $E^\ell(\theta_1) = E^\ell(\theta_2)$ and $f^*(\theta_1) \neq f^*(\theta_2)$.

## Proof sketch

State independence gives $(*)$ for all pairs. Under the stated condition, for every $e^*$ with $e^*(\theta) \in E^\ell(\theta)$, $E^\ell_i(\theta) \subseteq E^\ell_i(\theta')$ for all $i$ gives the first part of $(**)$, and each player either has $E^\ell_i(\theta') = E^\ell_i(\theta)$ or has $f(\theta)$ as a favorite at $\theta'$, which gives the second part. So an evidence-monotonic $f$, and hence an implementable one, has $f(\theta) = f(\theta')$. Under non-satiation the second alternative never holds, so the condition is measurability.

## Depends on

- [Normal evidence structures](normal-evidence-structures.md)
- [Non-satiation](non-satiation.md)
- [Evidence monotonicity in a four-state example](evidence-monotonicity-in-a-four-state-example.md)

## Proof depends on

- [Hard-evidence characterization of evidence monotonicity](hard-evidence-characterization-of-evidence-monotonicity.md)
- [Implementable social choice functions are evidence-monotonic](../implementation-with-evidence/implementable-social-choice-functions-are-evidence-monotonic.md)

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 5.2, Remark 3 and condition (7) (pp. 348–349).
