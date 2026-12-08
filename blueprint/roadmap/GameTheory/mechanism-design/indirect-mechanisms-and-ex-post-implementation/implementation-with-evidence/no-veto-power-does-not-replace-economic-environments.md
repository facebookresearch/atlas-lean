# No veto power does not replace economic environments

Let $n = 3$, $\Theta = \{X, Y\}$, $A = \{b, c, d_1, d_2, d_3\}$, with only player 1 having evidence that is not cheap talk, $E_1 = \{x, y\}$, and separable preferences. Player 3's outcome preferences are $b \prec c \prec d_1 \prec d_2 \prec d_3$ at $X$ and $c \succ b \succ d_1 \succ d_2 \succ d_3$ at $Y$; player 2's are $b \prec c \prec d_1 \prec d_3 \prec d_2$ at $X$ and $c \succ b \succ d_1 \succ d_3 \succ d_2$ at $Y$; player 1 ranks outcome-evidence pairs at $X$ as

$$(b,y) \prec (c,y) \prec (b,x) \prec (c,x) \prec (d_3,y) \prec (d_3,x) \prec (d_2,y) \prec (d_2,x) \prec (d_1,y) \prec (d_1,x)$$

and at $Y$ as

$$(c,x) \succ (c,y) \succ (b,x) \succ (b,y) \succ (d_3,x) \succ (d_3,y) \succ (d_2,x) \succ (d_2,y) \succ (d_1,x) \succ (d_1,y),$$

separable utilities with $E^\ell_1(X) = E^\ell_1(Y) = \{x\}$. The social choice function $f(X) = b$, $f(Y) = c$ satisfies [no veto power](no-veto-power-with-evidence.md) and is [evidence-monotonic](evidence-monotonicity.md), with $e^*_1 \equiv x$, but it is not implementable; the environment is not economic. So in the [sufficiency result](evidence-monotonicity-suffices-in-economic-environments.md), the economic-environment assumption cannot be weakened to no veto power.

## Proof sketch

*No veto power.* At $X$ no outcome is top-ranked by two players; at $Y$ every player top-ranks $c = f(Y)$ (player 1 with evidence $x$), which also shows that the environment is not economic.

*Evidence monotonicity.* With $e^*_1 \equiv x$, part (i) holds. For $(\theta, \theta') = (X, Y)$, player 1 ranks $(b, x)$ above $(c, y)$ at $X$ but below it at $Y$; for $(Y, X)$, player 2 top-ranks $c$ at $Y$ but ranks $d_1$ above $c$ at $X$. So the hypothesis of part (ii) fails for both pairs of distinct states.

*Not implementable.* Suppose $(M, g)$ implements $f$. Some $(m, x)$ is an equilibrium at $X$ with outcome $b$. As $b$ is bottom-ranked by players 2 and 3 at $X$, their deviations do not change the outcome; and no deviation of player 1 with evidence $x$ yields $c$, which he would prefer at $X$. Since $(m, x)$ is not an equilibrium at $Y$, where $f(Y) = c$, player 1 has a deviation with evidence $y$ to some $(m', y)$ with outcome $c$. That profile is an equilibrium at $Y$: $c$ is top-ranked by players 2 and 3, and player 1 cannot obtain $(c, x)$ by a unilateral deviation, since such a deviation from $(m', y)$ is also one from $(m, x)$, after which he would obtain $c$ with evidence $x$, contradicting the above. But $y \notin E^\ell_1(Y)$, contradicting implementation.

## Depends on

- [No veto power with evidence](no-veto-power-with-evidence.md)
- [Evidence monotonicity](evidence-monotonicity.md)
- [Evidence monotonicity suffices in economic environments](evidence-monotonicity-suffices-in-economic-environments.md)

## Proof depends on

None.

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 3, Example 4 and its argument (pp. 337–338).
