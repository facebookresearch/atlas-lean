# Evidence monotonicity in a four-state example

Let $n = 4$, $\Theta = \{\theta_1, \theta_2, \theta_3, \theta_4\}$, $A = \{w, x, y, z\}$, with hard evidence only for player 1: $E^\ell_1(\theta_1) = E^\ell_1(\theta_2) = \{\alpha, \beta\}$ and $E^\ell_1(\theta_3) = E^\ell_1(\theta_4) = \{\alpha\}$. Players 1 and 2 rank $w \succ x \succ y \succ z$ at $\theta_1, \theta_3, \theta_4$ and $w \succ y \succ x \succ z$ at $\theta_2$; players 3 and 4 rank $z \succ x \succ y \succ w$ at $\theta_1, \theta_3, \theta_4$ and $z \succ y \succ x \succ w$ at $\theta_2$. Then, by the [hard-evidence characterization](hard-evidence-characterization-of-evidence-monotonicity.md):

1. $f$ with $f(\theta_1) = f(\theta_4) = x$ and $f(\theta_2) = f(\theta_3) = y$ is not evidence-monotonic, so not implementable;
2. $f^*$ with $f^*(\theta_1) = x$ and $f^*(\theta_2) = f^*(\theta_3) = f^*(\theta_4) = y$ is evidence-monotonic, though not Maskin-monotonic, satisfies no veto power, and so is implementable;
3. $\tilde f$ with $\tilde f(\theta_1) = x$ and $\tilde f(\theta_2) = \tilde f(\theta_3) = \tilde f(\theta_4) = w$ is not evidence-monotonic, so not implementable: player 1 cannot be rewarded at $\theta_1$ for disproving $\theta_3$, because $w$ is his favorite outcome.

## Proof sketch

1. Any $e^*$ has $e^*(\theta_3) = e^*(\theta_4) = \alpha$, and nobody's preferences change from $\theta_3$ to $\theta_4$, so $(*)$ and $(**)$ hold for $(\theta_3, \theta_4)$ while $f(\theta_3) \neq f(\theta_4)$.
2. Take $e^*(\theta_1) = e^*(\theta_2) = \beta$ and $e^*(\theta_3) = e^*(\theta_4) = \alpha$. For pairs from $\{\theta_1, \theta_2\}$ to $\{\theta_3, \theta_4\}$, $\beta \notin E^\ell_1(\theta')$; for pairs from $\{\theta_3, \theta_4\}$ to $\theta_1$, $E^\ell_1(\theta_1) \not\subseteq E^\ell_1(\theta)$ and $y$ is nobody's favorite at $\theta_1$; between $\theta_1$ and $\theta_2$, preferences over $x$ and $y$ reverse, so $(*)$ fails; other pairs have equal outcomes. No outcome is top-ranked in any state by more than two players, fewer than $n - 1 = 3$, so no veto power holds vacuously, and the sufficiency result with hard evidence applies.
3. For $(\theta_3, \theta_1)$, $(*)$ holds, $e^*(\theta_3) = \alpha \in E^\ell_1(\theta_1)$, and $w = \tilde f(\theta_3)$ is player 1's favorite at $\theta_1$, so $(**)$ holds while $\tilde f(\theta_3) \neq \tilde f(\theta_1)$.

## Depends on

- [Mechanisms with evidence and Nash implementation](../implementation-with-evidence/mechanisms-with-evidence-and-nash-implementation.md)
- [No veto power with evidence](../implementation-with-evidence/no-veto-power-with-evidence.md)
- [Evidence monotonicity](../implementation-with-evidence/evidence-monotonicity.md)

## Proof depends on

- [Hard-evidence characterization of evidence monotonicity](hard-evidence-characterization-of-evidence-monotonicity.md)
- [Implementable social choice functions are evidence-monotonic](../implementation-with-evidence/implementable-social-choice-functions-are-evidence-monotonic.md)
- [Evidence monotonicity and no veto power suffice with hard evidence](../implementation-with-evidence/evidence-monotonicity-and-no-veto-power-suffice-with-hard-evidence.md)

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 5.1, Example 7 (pp. 343–344).
