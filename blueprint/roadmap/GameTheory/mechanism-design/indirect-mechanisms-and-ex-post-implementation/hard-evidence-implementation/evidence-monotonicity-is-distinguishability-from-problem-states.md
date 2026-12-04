# Evidence monotonicity is distinguishability from problem states

In a hard-evidence setting (the [environment with evidence](../implementation-with-evidence/mechanisms-with-evidence-and-nash-implementation.md)), write $E^\ell_i(\theta)$ for player $i$'s costless evidence at $\theta$ and $E^\ell(\theta) = \prod_i E^\ell_i(\theta)$; preferences mean outcome preferences $u_i(a, \theta)$. If $f$ satisfies [non-satiation](non-satiation.md), then $f$ is evidence-monotonic if and only if, for every $\theta$, $\theta$ and $T_f(\theta)$ are [distinguishable](distinguishability-of-states-and-events.md).

## Proof sketch

By the characterization with $(***)$, $f$ is evidence-monotonic if and only if for every $\theta$ there is $e^*(\theta) \in E^\ell(\theta)$ such that for each $\theta' \in T_f(\theta)$ some $i$ has $e^*_i(\theta) \notin E^\ell_i(\theta')$ or $E^\ell_i(\theta') \not\subseteq E^\ell_i(\theta)$. *If*: were this false at some $\theta$, every $e \in E^\ell(\theta)$ would have $\theta'(e) \in T_f(\theta)$ with $e \in E^\ell(\theta'(e)) \subseteq E^\ell(\theta)$, and $\Omega = \{\theta'(e)\}$ would give $E^\ell(\theta) = \bigcup_{\theta' \in \Omega} E^\ell(\theta')$. *Only if*: if $E^\ell(\theta) = \bigcup_{\theta' \in \Omega} E^\ell(\theta')$ for some $\Omega \subseteq T_f(\theta)$, then every candidate $e^*(\theta)$ lies in some $E^\ell(\theta')$ with $\theta' \in \Omega$ and $E^\ell(\theta') \subseteq E^\ell(\theta)$, so it fails the condition at $\theta'$.

## Depends on

- [Non-satiation](non-satiation.md)
- [Distinguishability of states and events](distinguishability-of-states-and-events.md)

## Proof depends on

- [Hard-evidence characterization of evidence monotonicity](hard-evidence-characterization-of-evidence-monotonicity.md)

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 5.2, Proposition 3 (p. 346), and its proof in the Appendix (p. 352).
