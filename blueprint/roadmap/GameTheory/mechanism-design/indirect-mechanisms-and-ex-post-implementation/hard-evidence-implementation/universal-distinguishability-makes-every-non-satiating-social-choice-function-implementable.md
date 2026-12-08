# Universal distinguishability makes every non-satiating social choice function implementable

In a hard-evidence setting (the [environment with evidence](../implementation-with-evidence/mechanisms-with-evidence-and-nash-implementation.md)), write $E^\ell_i(\theta)$ for player $i$'s costless evidence at $\theta$ and $E^\ell(\theta) = \prod_i E^\ell_i(\theta)$; preferences mean outcome preferences $u_i(a, \theta)$. Say the evidence structure satisfies *universal distinguishability* (UD) if every state $\theta$ is [distinguishable](distinguishability-of-states-and-events.md) from $\Theta \setminus \{\theta\}$. If $n \ge 3$ and (UD) holds, every social choice function that satisfies [no veto power](../implementation-with-evidence/no-veto-power-with-evidence.md) and [non-satiation](non-satiation.md) is implementable, whatever the preferences.

## Proof sketch

Since $\theta \notin T_f(\theta)$, (UD) makes $\theta$ distinguishable from $T_f(\theta)$, so $f$ is evidence-monotonic, and the sufficiency result with hard evidence applies.

## Depends on

- [Distinguishability of states and events](distinguishability-of-states-and-events.md)
- [Non-satiation](non-satiation.md)
- [No veto power with evidence](../implementation-with-evidence/no-veto-power-with-evidence.md)

## Proof depends on

- [Evidence monotonicity is distinguishability from problem states](evidence-monotonicity-is-distinguishability-from-problem-states.md)
- [Evidence monotonicity and no veto power suffice with hard evidence](../implementation-with-evidence/evidence-monotonicity-and-no-veto-power-suffice-with-hard-evidence.md)

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 5.2, condition (UD) and Corollary 3 with its proof (pp. 346–347).
