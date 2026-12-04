# Distinguishability of states and events

In a hard-evidence setting (the [environment with evidence](../implementation-with-evidence/mechanisms-with-evidence-and-nash-implementation.md)), write $E^\ell_i(\theta)$ for player $i$'s costless evidence at $\theta$ and $E^\ell(\theta) = \prod_i E^\ell_i(\theta)$; preferences mean outcome preferences $u_i(a, \theta)$. A pair of states $(\theta, \theta')$ *violates Maskin monotonicity* for $f$ if $f(\theta) \neq f(\theta')$ and $(*)$: for all $i$ and $a$, $u_i(f(\theta), \theta) \ge u_i(a, \theta)$ implies $u_i(f(\theta), \theta') \ge u_i(a, \theta')$; let $T_f(\theta)$ be the set of $\theta'$ for which $(\theta, \theta')$ violates it, the states that obstruct implementing $f(\theta)$ without evidence. A state $\theta$ and a set of states $\Omega$ are *distinguishable* if $E^\ell(\theta) \neq \bigcup_{\theta' \in \Omega'} E^\ell(\theta')$ for every $\Omega' \subseteq \Omega$: for each subset some player can disprove it at $\theta$ or disprove $\theta$ at one of its states. If $\theta$ and $\Omega$ are distinguishable, so are $\theta$ and every subset of $\Omega$, and $\theta \notin \Omega$.

## Depends on

- [Mechanisms with evidence and Nash implementation](../implementation-with-evidence/mechanisms-with-evidence-and-nash-implementation.md)

## Proof depends on

None.

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 5.2, the definition of $T_f$ and Definition 8 (p. 345).
