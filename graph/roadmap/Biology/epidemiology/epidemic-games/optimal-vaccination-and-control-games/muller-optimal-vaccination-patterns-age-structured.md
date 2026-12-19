# Müller's optimal vaccination patterns in age-structured populations

Among age-dependent vaccination patterns that eradicate an infection in an age-structured endemic model, the patterns minimizing total vaccination effort vaccinate at one or at most two specific ages.

Let an age-structured SIR model in a stationary population with survival function $\ell(a)$ and age-dependent transmission kernel have a vaccination profile $\psi$, a nonnegative finite measure on ages $[0,a_{\max}]$ specifying the vaccination rate, and let $R(\psi)$ be the reproduction number of the vaccinated population, so eradication holds if $R(\psi)\le 1$. The effort is $E(\psi)=\int\ell(a)\,\psi(da)$, the number vaccinated per unit time.

**Theorem (Müller, 1998).** Under the hypotheses above with a separable (or rank-two) transmission kernel, the problem of minimizing $E(\psi)$ subject to $R(\psi)\le 1$ has a solution supported on at most two ages:

$$
\psi^*=c_1\,\delta_{a_1}+c_2\,\delta_{a_2},\qquad c_1,c_2\ge 0,\ 0\le a_1\le a_2\le a_{\max},
$$

and for a rank-one kernel a single vaccination age suffices; the optimal ages are characterized by the extreme points of the feasible set of the linear constraint describing $R(\psi)\le 1$.

## Depends on

None.

## Proof depends on

- [Karush–Kuhn–Tucker conditions for inequality constraints](../../../../Analysis/convex-analysis-and-variations/karush-kuhn-tucker-inequality.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Age-structured SIR model with age-dependent vaccination and the reproduction number of the vaccinated population.
2. Reformulation of eradication as a constraint linear in the vaccination profile and the effort functional.
3. Extreme-point argument giving one- and two-age optimal strategies.

## Sources

- [J. Müller, *Optimal Vaccination Patterns in Age-Structured Populations*, SIAM Journal on Applied Mathematics 59 (1998), 222-241](https://doi.org/10.1137/s0036139995293270)
