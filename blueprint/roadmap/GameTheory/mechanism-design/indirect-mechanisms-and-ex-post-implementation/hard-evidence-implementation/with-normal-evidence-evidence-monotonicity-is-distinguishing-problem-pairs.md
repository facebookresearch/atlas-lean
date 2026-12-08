# With normal evidence evidence monotonicity is distinguishing problem pairs

In a hard-evidence setting (the [environment with evidence](../implementation-with-evidence/mechanisms-with-evidence-and-nash-implementation.md)), write $E^\ell_i(\theta)$ for player $i$'s costless evidence at $\theta$ and $E^\ell(\theta) = \prod_i E^\ell_i(\theta)$; preferences mean outcome preferences $u_i(a, \theta)$. If the evidence structure is [normal](normal-evidence-structures.md) and $f$ satisfies [non-satiation](non-satiation.md), then $f$ is evidence-monotonic if and only if $E^\ell(\theta) \neq E^\ell(\theta')$ for every $\theta$ and every $\theta' \in T_f(\theta)$.

## Proof sketch

Combine the characterization by distinguishability from $T_f(\theta)$ with the reduction of distinguishability to pairwise distinctness of evidence sets under normality.

## Depends on

- [Normal evidence structures](normal-evidence-structures.md)
- [Non-satiation](non-satiation.md)
- [Distinguishability of states and events](distinguishability-of-states-and-events.md)

## Proof depends on

- [Evidence monotonicity is distinguishability from problem states](evidence-monotonicity-is-distinguishability-from-problem-states.md)
- [With normal evidence distinguishability is pairwise](with-normal-evidence-distinguishability-is-pairwise.md)

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 5.2, condition (5) with the paragraph around it and Corollary 4 (p. 348).
