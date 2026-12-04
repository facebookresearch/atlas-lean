# With normal evidence equal evidence sets are the only obstruction

In a hard-evidence setting (the [environment with evidence](../implementation-with-evidence/mechanisms-with-evidence-and-nash-implementation.md)), write $E^\ell_i(\theta)$ for player $i$'s costless evidence at $\theta$ and $E^\ell(\theta) = \prod_i E^\ell_i(\theta)$; preferences mean outcome preferences $u_i(a, \theta)$. If the evidence structure is [normal](normal-evidence-structures.md) and $f$ satisfies [non-satiation](non-satiation.md), then $f$ is evidence-monotonic if and only if for all $\theta, \theta'$: if $(*)$: for all $i$ and $a$, $u_i(f(\theta), \theta) \ge u_i(a, \theta)$ implies $u_i(f(\theta), \theta') \ge u_i(a, \theta')$ and $E^\ell(\theta) = E^\ell(\theta')$, then $f(\theta) = f(\theta')$. No choice of $e^*$ is involved.

## Proof sketch

$E^\ell(\theta) = E^\ell(\theta')$ implies $(***)$ for every $e^*$ with $e^*(\theta) \in E^\ell(\theta)$, so evidence monotonicity implies the condition. Conversely, with $e^* = \bar e$, $(***)$ gives $\bar e_i(\theta) \in E^\ell_i(\theta')$, hence $E^\ell_i(\theta) \subseteq E^\ell_i(\theta')$ for all $i$, and with $E^\ell(\theta') \subseteq E^\ell(\theta)$ this is $E^\ell(\theta) = E^\ell(\theta')$; so the condition makes $\bar e$ verify the characterization with $(***)$.

## Depends on

- [Normal evidence structures](normal-evidence-structures.md)
- [Non-satiation](non-satiation.md)

## Proof depends on

- [Hard-evidence characterization of evidence monotonicity](hard-evidence-characterization-of-evidence-monotonicity.md)

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 5.2, condition (5) and the paragraph around it (p. 348).
