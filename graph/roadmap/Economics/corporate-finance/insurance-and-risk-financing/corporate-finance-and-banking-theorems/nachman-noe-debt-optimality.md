# Nachman-Noe optimality of debt under adverse selection

When privately informed firms must raise a fixed amount with monotone securities, all types pooling on standard debt is an equilibrium outcome for every prior, under the hypotheses cited below, exactly when cash-flow laws are ordered by conditional stochastic dominance. Uniqueness needs a strict form of the order.

**Setting.** Firm types $t$ in a finite ordered set have cash-flow distribution functions $F_t$ on $[0,\infty)$; each firm must raise $I>0$ from competitive risk-neutral investors by issuing a monotone security, and only the firm knows its type. The family is ordered by conditional stochastic dominance if, for $t<t'$ and every $z\ge0$ with $F_t(z),F_{t'}(z)<1$, the conditional law of $X$ given $X>z$ under $F_{t'}$ first-order stochastically dominates that under $F_t$:

$$
\frac{1-F_{t'}(x)}{1-F_{t'}(z)}\ge\frac{1-F_t(x)}{1-F_t(z)}\quad\text{for all }x\ge z.
$$

Dominance of the conditional laws given $X\le z$ is a different condition and is not enough. With probabilities $(0.5,0.3,0.2)$ and $(0.2,0.55,0.25)$ of the cash flows $1,2,3$ it holds, but the ratios of the upper tails are $1$, $1.6$ and $1.25$. For debt with face value in $(1,2]$ and a prior with positive weight on both types, moving a small tranche of debt from cash flows between $1$ and $2$ to those between $2$ and $3$ at the same pooled price lowers the cost to the high type.

**Theorem (Nachman and Noe 1994).** In the security-issuance signaling game, with the equilibrium refinement used by Nachman and Noe, pooling on the same standard debt contract $\min(X,D)$, with $D$ set by fair pricing, is an equilibrium outcome for every prior under the source's financing hypotheses if and only if the family is ordered by conditional stochastic dominance. Uniqueness needs the paper's strict conditional stochastic dominance and its other uniqueness hypotheses, which are not reproduced here.

## Expansion

- Show that under conditional stochastic dominance, that is, when the ratio of the upper tails is nondecreasing, debt minimizes the value transfer from high to low types among monotone securities raising $I$.
- Use the refinement and the cited hypotheses to show that pooling on debt is an equilibrium. Eliminating separating and non-debt pooling outcomes, that is, uniqueness, needs the strict order and its other conditions.
- For necessity, construct a prior and a non-debt security preferred by the highest type when the dominance order fails.

## Depends on

- [Monotone security](monotone-security.md)

## Proof depends on

None.

## Sources

- [C. Nachman, T. H. Noe, Optimal Design of Securities under Asymmetric Information, Review of Financial Studies 7 (1994) 1–44](https://doi.org/10.1093/rfs/7.1.1)
