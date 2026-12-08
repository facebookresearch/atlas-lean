# Non-satiation

In a hard-evidence setting (the [environment with evidence](../implementation-with-evidence/mechanisms-with-evidence-and-nash-implementation.md)), write $E^\ell_i(\theta)$ for player $i$'s costless evidence at $\theta$ and $E^\ell(\theta) = \prod_i E^\ell_i(\theta)$; preferences mean outcome preferences $u_i(a, \theta)$. A social choice function $f$ satisfies *non-satiation* if for all $i$, $\theta$ and every outcome $a$ in the range of $f$ there is $\tilde a$ with $u_i(\tilde a, \theta) > u_i(a, \theta)$: players can always be rewarded. Under non-satiation, $f(\theta)$ never maximizes $u_i(\cdot, \theta')$, so in the [hard-evidence characterization](hard-evidence-characterization-of-evidence-monotonicity.md) condition $(**)$ can be replaced by

$$(***)\colon\quad e^*(\theta) \in E^\ell(\theta') \text{ and } E^\ell(\theta') \subseteq E^\ell(\theta),$$

which involves only the evidence structure. Non-satiation together with no veto power implies that the environment is economic when $n \ge 2$: an outcome top-ranked by $n - 1 \ge 1$ players would equal $f(\theta)$ and so be in the range of $f$, which no player top-ranks.

## Depends on

- [Mechanisms with evidence and Nash implementation](../implementation-with-evidence/mechanisms-with-evidence-and-nash-implementation.md)
- [Hard-evidence characterization of evidence monotonicity](hard-evidence-characterization-of-evidence-monotonicity.md)
- [No veto power with evidence](../implementation-with-evidence/no-veto-power-with-evidence.md)

## Proof depends on

None.

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 5.2, Definition 7, condition (***) and footnote 28 (p. 345).
