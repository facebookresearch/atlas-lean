# Without an economic environment alienable evidence implements more

Let $\Theta = \{\theta_1, \theta_2\}$, $n = 3$, with only player 1 having evidence that is not cheap talk; evidence is hard, $E_1 = \{x, y_1, y_2\}$, $E^\ell_1(\theta_1) = \{x, y_1\}$ and $E^\ell_1(\theta_2) = \{x, y_2\}$; $A = \{a_1, a_2\}$, and all players strictly prefer $a_1$ at $\theta_1$ and $a_2$ at $\theta_2$. The social choice function $f(\theta_1) = a_2$, $f(\theta_2) = a_1$ is not implementable, but its [costless extension](extended-outcome-spaces-and-costless-extensions.md) $\hat f(\theta_1) = (a_2, y_1)$, $\hat f(\theta_2) = (a_1, y_2)$ is implementable with alienable evidence, by asking player 1 to report the state. No costless extension of $f$ satisfies standard no veto power on the extended outcome space. So the equivalence between inalienable and alienable evidence fails without an economic environment.

## Proof sketch

*Not implementable.* Given any mechanism, fix a message profile $m$. If $g(m, x) = a_1$, then $(m, x)$ is a Nash equilibrium at $\theta_1$, since every player's favorite outcome there is $a_1$ and $x$ is costless for player 1 at $\theta_1$; its outcome differs from $f(\theta_1) = a_2$. If $g(m, x) = a_2$, the same argument at $\theta_2$ gives an equilibrium with outcome $a_2 \neq f(\theta_2)$. Either way the mechanism does not implement $f$.

*Alienable evidence.* With the direct mechanism, reporting the true state gives player 1 the outcome-evidence pair with costless evidence, while the other report gives a pair with evidence that is prohibitively costly, so truthful reporting is player 1's unique best reply; players 2 and 3 do not affect the outcome.

*No veto power fails.* At $\theta_1$, players 2 and 3, whose evidence is cheap talk, top-rank $(a_1, e)$ for any $e$, so standard no veto power would require $(a_1, e) \in \hat f(\theta_1)$, while $f(\theta_1) = a_2$.

## Depends on

- [Extended outcome spaces and costless extensions](extended-outcome-spaces-and-costless-extensions.md)

## Proof depends on

None.

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 4, Example 5 and footnote 25 (p. 341).
