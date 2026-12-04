# A preference for honesty makes every social choice function evidence-monotonic

In the [environment with evidence](mechanisms-with-evidence-and-nash-implementation.md) with separable preferences, suppose some player $i$ has $E_i = \Theta$ and cost $c_i(\hat\theta, \theta) = 0$ if $\hat\theta = \theta$ and $c_i(\hat\theta, \theta) = \varepsilon$ otherwise, for some $\varepsilon > 0$, which may be arbitrarily small. Then every social choice function is [evidence-monotonic](evidence-monotonicity.md): $e^*(\theta)$ with $e^*_i(\theta) = \theta$ and least-cost evidence for the other players verifies the definition. The source states this with every player having such a preference (Example 2), and remarks that it suffices that in each state some player does; the statement here needs one player with this preference in every state.

## Proof sketch

Part (i) holds because reporting the true state is $i$'s only least-cost evidence. For part (ii), take $\theta' \neq \theta$, the outcome $a = f(\theta)$ and the evidence $e'_i = \theta'$. At $\theta$, $U_i(f(\theta), \theta, \theta) = u_i(f(\theta), \theta)$ $> u_i(f(\theta), \theta) - \varepsilon$ $= U_i(f(\theta), \theta', \theta)$, while at $\theta'$, $U_i(f(\theta), \theta, \theta')$ $= u_i(f(\theta), \theta') - \varepsilon$ $< U_i(f(\theta), \theta', \theta')$. So the hypothesis of part (ii) fails for every $\theta' \neq \theta$, and the condition holds.

## Depends on

- [Mechanisms with evidence and Nash implementation](mechanisms-with-evidence-and-nash-implementation.md)
- [Evidence monotonicity](evidence-monotonicity.md)

## Proof depends on

None.

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 3, Example 2 and footnote 15 (p. 333).
