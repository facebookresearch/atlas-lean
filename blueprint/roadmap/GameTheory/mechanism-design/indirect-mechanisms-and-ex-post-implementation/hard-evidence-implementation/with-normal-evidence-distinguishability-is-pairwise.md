# With normal evidence distinguishability is pairwise

In a hard-evidence setting (the [environment with evidence](../implementation-with-evidence/mechanisms-with-evidence-and-nash-implementation.md)), write $E^\ell_i(\theta)$ for player $i$'s costless evidence at $\theta$ and $E^\ell(\theta) = \prod_i E^\ell_i(\theta)$; preferences mean outcome preferences $u_i(a, \theta)$. If the evidence structure is [normal](normal-evidence-structures.md), a state $\theta$ and a set $\Omega$ are [distinguishable](distinguishability-of-states-and-events.md) if and only if $E^\ell(\theta) \neq E^\ell(\theta')$ for every $\theta' \in \Omega$.

## Proof sketch

Distinguishability implies the pairwise condition by taking one-element subsets. Conversely, suppose $E^\ell(\theta) = \bigcup_{\theta' \in \Omega'} E^\ell(\theta')$ for some $\Omega' \subseteq \Omega$. Then $\bar e(\theta') \in E^\ell(\theta)$ for every $\theta' \in \Omega'$, so $E^\ell(\theta') \subseteq E^\ell(\theta)$ by normality, and $\bar e(\theta) \in E^\ell(\tilde\theta)$ for some $\tilde\theta \in \Omega'$, so $E^\ell(\theta) \subseteq E^\ell(\tilde\theta)$; hence $E^\ell(\tilde\theta) = E^\ell(\theta)$.

## Depends on

- [Normal evidence structures](normal-evidence-structures.md)
- [Distinguishability of states and events](distinguishability-of-states-and-events.md)

## Proof depends on

None.

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 5.2, footnote 32 (p. 348).
