# A player who never misrepresents makes every social choice function implementable

In the [environment with evidence](mechanisms-with-evidence-and-nash-implementation.md), suppose preferences are separable, $E_1 = \Theta$, and player 1's cost is $c_1(\hat\theta, \theta) = 0$ if $\hat\theta = \theta$ and $c_1(\hat\theta, \theta) = k$ otherwise, where $k > \sup_{a,\theta} u_1(a,\theta) - \inf_{a,\theta} u_1(a,\theta)$. Then every social choice function $f$ is implemented by any mechanism with outcome function $g(m, e) = f(e_1)$, whatever the other players' preferences. In particular [Maskin monotonicity](evidence-monotonicity.md) is not necessary for implementation when evidence is available.

## Proof sketch

Fix a state $\theta$. Reporting $e_1 = \theta$ costs player 1 nothing, and any other report costs $k$, more than any change in his outcome utility, so in every Nash equilibrium $e_1 = \theta$ and the outcome is $f(\theta)$. The outcome does not depend on the other players' evidence, so each of them plays some least-cost evidence in every equilibrium; such evidence exists by assumption, and the profile with $e_1 = \theta$ and least-cost evidence for the others is an equilibrium. So the equilibrium outcomes at $\theta$ are exactly $\{f(\theta)\}$, and every equilibrium evidence profile lies in $E^\ell(\theta, f(\theta))$.

## Depends on

- [Mechanisms with evidence and Nash implementation](mechanisms-with-evidence-and-nash-implementation.md)
- [Evidence monotonicity](evidence-monotonicity.md)

## Proof depends on

None.

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 3, Example 1 (p. 331).
