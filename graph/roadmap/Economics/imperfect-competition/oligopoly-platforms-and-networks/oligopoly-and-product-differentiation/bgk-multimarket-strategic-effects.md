# Bulow-Geanakoplos-Klemperer strategic substitutes and complements

Bulow, Geanakoplos and Klemperer show that with joint costs across markets, a shock in one market changes a firm's profit through a direct effect and a strategic effect whose sign is set by the slope of the rival's reaction function together with the signs of $\partial R_1/\partial z$ and of the firm's own response $dy^*/d\theta$.

**Setting.** Firm 1 is a monopolist in market $A$ and competes with firm 2 in market $B$. Firm 1 chooses $x$ in $A$ and $y$ in $B$; firm 2 chooses $z$ in $B$; choices are simultaneous. Firm 1's profit is

$$
\Pi_1=R_A(x,\theta)+R_1(y,z)-C(x+y),
$$

with $\theta$ a shock to market $A$, and firm 2's profit is $\pi_2(y,z)$; all functions are twice continuously differentiable. Let $(x^*(\theta),y^*(\theta),z^*(\theta))$ be a differentiable path of interior equilibria and $r_2$ firm 2's best response to $y$, assumed differentiable near the path. (A differentiable path of equilibria does not imply this.)

**Theorem (Bulow, Geanakoplos and Klemperer 1985).** Along the path,

$$
\frac{d\Pi_1^*}{d\theta}=\frac{\partial R_A}{\partial\theta}+\frac{\partial R_1}{\partial z}\,r_2'(y^*)\,\frac{dy^*}{d\theta},
$$

the sum of a direct and a strategic effect. If $\partial R_1/\partial z<0$, the shock lowers $y^*$, and choices are strategic substitutes ($r_2'<0$), the strategic effect is negative; with strategic complements ($r_2'>0$) it is positive. In particular, there are smooth specifications with joint diseconomies of scale, $C''>0$, in which a favorable shock with $\partial R_A/\partial\theta>0$ strictly lowers firm 1's total equilibrium profit.

## Expansion

- Apply the envelope theorem to firm 1's equilibrium profit: its own choices are optimal, leaving only the direct term and the effect through $z^*$.
- Write $dz^*/d\theta=r_2'(y^*)\,dy^*/d\theta$, since firm 2 best responds to firm 1's market-$B$ choice.
- Sign $dy^*/d\theta$ from the first-order conditions. With $y$ held fixed, a shock that raises marginal revenue in $A$ raises $x$ and, under joint diseconomies, firm 1's marginal cost in $B$. Along the equilibrium path the derivative of this marginal cost is $C''(x^*+y^*)\big(\frac{dx^*}{d\theta}+\frac{dy^*}{d\theta}\big)$, so it rises only if $\frac{dx^*}{d\theta}+\frac{dy^*}{d\theta}>0$; check this separately in an example, since $y^*$ can fall by more than $x^*$ rises. A shock that enters $R_A$ additively raises revenue but not marginal cost.
- Exhibit an explicit linear-demand, quadratic-cost example in which the strategic effect outweighs the direct effect.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Bulow, Geanakoplos and Klemperer (1985), Multimarket Oligopoly: Strategic Substitutes and Complements, Journal of Political Economy 93](https://doi.org/10.1086/261312)
