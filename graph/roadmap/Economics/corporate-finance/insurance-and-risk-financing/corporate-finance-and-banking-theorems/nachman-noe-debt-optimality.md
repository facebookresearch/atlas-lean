# Nachman-Noe optimality of debt under adverse selection

When privately informed firms must raise a fixed amount with monotone securities, all types pooling on standard debt is the unique robust outcome for every prior exactly when cash-flow laws are ordered by conditional stochastic dominance.

**Setting.** Firm types $t$ in a finite ordered set have cash-flow distribution functions $F_t$ on $[0,\infty)$; each firm must raise $I>0$ from competitive risk-neutral investors by issuing a monotone security, and only the firm knows its type. The family is ordered by conditional stochastic dominance if, for $t<t'$ and every $z>0$ with $F_t(z),F_{t'}(z)>0$, the conditional law of $X$ given $X\le z$ under $F_{t'}$ first-order stochastically dominates that under $F_t$:

$$
\frac{F_{t'}(x)}{F_{t'}(z)}\le\frac{F_t(x)}{F_t(z)}\quad\text{for all }0\le x\le z.
$$

**Theorem (Nachman and Noe 1994).** In the security-issuance signaling game, with the equilibrium refinement used by Nachman and Noe, pooling on the same standard debt contract $\min(X,D)$, with $D$ set by fair pricing, is an equilibrium outcome for every prior under the source's financing hypotheses if and only if the family is ordered by conditional stochastic dominance. For uniqueness use the paper's strict conditional stochastic dominance condition, stated separately.

## Expansion

- Show that under conditional stochastic dominance debt minimizes the value transfer from high to low types among monotone securities raising $I$.
- Use the refinement to eliminate separating and non-debt pooling outcomes.
- For necessity, construct a prior and a non-debt security preferred by the highest type when the dominance order fails.

## Depends on

- [Monotone security](monotone-security.md)

## Proof depends on

None.

## Sources

- [C. Nachman, T. H. Noe, Optimal Design of Securities under Asymmetric Information, Review of Financial Studies 7 (1994) 1–44](https://doi.org/10.1093/rfs/7.1.1)
