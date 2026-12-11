# Three harvesting rates for a logistic equation with carrying capacity eight

Consider $x'=0.1x(8-x)-h$ starting at a positive state. In the population interpretation consider the trajectory only up to extinction if it reaches zero.

- For $h=1$ there are two equilibria $B<A$, approximately $1.55$ and $6.45$. An initial state above $B$ gives a solution tending to $A$ as $t\to\infty$; one below $B$ leads to extinction. Starting at $B$ gives the constant solution there.
- For $h=1.6$ the only equilibrium is $4$. A solution starting above $4$ tends to $4$, the state $4$ stays fixed, and a solution starting below $4$ leads to extinction. The equilibrium attracts from above but not from below.
- For $h=2$ there is no equilibrium. The state decreases to extinction from every positive initial value.

## Depends on

- [Logistic equation with a constant removal rate](constant-removal-equation.md): extinction refers to reaching zero, not to zero being an equilibrium.

## Proof depends on

- [Equilibrium threshold for constant logistic harvesting](equilibrium-threshold.md): the three rates have two, one and no equilibria respectively.
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-theorem.md): the sign of the rate between equilibrium levels gives the direction of motion there.
- [Intermediate value theorem](../../../../real-functions/continuity-and-functional-equations/intermediate-value-theorem.md): the continuous quadratic rate cannot change sign between consecutive equilibria without another zero.
- [Inward-pointing coordinate boxes are forward invariant](../maps-to-icc-of-inward.md): in one dimension the attracting cases are trapped between the starting state and the attracting equilibrium.
- [Forward solutions in an inward-pointing coordinate box](../exists-forward-solution-in-icc.md): on those trapping intervals the polynomial rate is Lipschitz, so the forward limiting statements have solutions for all positive time.

## Expansion

Attach the remaining scalar phase-line argument identifying the limiting equilibrium on the trapped branches and the first hit of zero on the declining branches of Lebl’s three examples (§1.6, pp. 52–54).

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §1.6, p. 53, example following Exercise 1.6.2, and p. 54, Figures 1.13–1.15, their accompanying text and the footnote on semistability.
