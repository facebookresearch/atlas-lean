# Measurable social choice functions are implementable with normal evidence

In a hard-evidence setting (the [environment with evidence](../implementation-with-evidence/mechanisms-with-evidence-and-nash-implementation.md)), write $E^\ell_i(\theta)$ for player $i$'s costless evidence at $\theta$ and $E^\ell(\theta) = \prod_i E^\ell_i(\theta)$; preferences mean outcome preferences $u_i(a, \theta)$. If $n \ge 3$, the evidence structure is [normal](normal-evidence-structures.md), and $f$ satisfies no veto power, [non-satiation](non-satiation.md) and the measurability condition that $E^\ell(\theta) = E^\ell(\theta')$ implies $f(\theta) = f(\theta')$, then $f$ is implementable.

## Proof sketch

For $\theta' \in T_f(\theta)$, $f(\theta) \neq f(\theta')$, so measurability gives $E^\ell(\theta) \neq E^\ell(\theta')$; hence $f$ is evidence-monotonic, and the sufficiency result with hard evidence applies.

## Depends on

- [Normal evidence structures](normal-evidence-structures.md)
- [Non-satiation](non-satiation.md)
- [No veto power with evidence](../implementation-with-evidence/no-veto-power-with-evidence.md)

## Proof depends on

- [With normal evidence evidence monotonicity is distinguishing problem pairs](with-normal-evidence-evidence-monotonicity-is-distinguishing-problem-pairs.md)
- [Evidence monotonicity and no veto power suffice with hard evidence](../implementation-with-evidence/evidence-monotonicity-and-no-veto-power-suffice-with-hard-evidence.md)

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 5.2, Corollary 5 (p. 348).
