# Shimer-Smith assortative matching with search frictions

With random search and Nash bargaining, matching sets are positively assortative in a symmetric steady state when output is strictly supermodular, its first and cross partial derivatives are log-supermodular, and the matching sets satisfy the regularity and endpoint conditions below; supermodularity alone does not suffice.

**Setting.** Agents on both sides have types in $[0,1]$ with a common continuous type density. Unmatched agents meet at a rate proportional to the mass of unmatched partners, matches dissolve at rate $\delta>0$, the discount rate is $r>0$, and matched pairs split surplus equally. Output $f:[0,1]^{2}\to\mathbb{R}$ is symmetric and $C^{2}$ with $f>0$, $f_x>0$ and $f_{xy}>0$. Type $x$ accepts $y$ when $f(x,y)\ge w(x)+w(y)$, where $w$ is the value of unmatched search scaled by $r$; the matching set of $x$ is the set of accepted $y$.

**Theorem (Shimer and Smith 2000).** Under the symmetric steady-state hypotheses of Proposition 5, strict supermodularity of $f$ and log-supermodularity of $f_x$ and $f_{xy}$ give convex matching sets. For positive assortativity additionally assume that the matching correspondence is upper hemicontinuous with nonempty sets and that the two extreme types accept their own type, $0\in M(0)$ and $1\in M(1)$. Then the convex matching sets have nondecreasing endpoints (Propositions 4–6). There exist supermodular $f$ for which equilibrium matching sets are not of this form.

## Expansion

- Show existence of a steady-state equilibrium by a fixed point in the value function and unmatched density.
- Use strict supermodularity of $f$ with $\log f_x$ and $\log f_{xy}$ supermodular, under the steady-state hypotheses, to prove matching sets are convex.
- Use the convexity result with upper hemicontinuity, nonempty matching sets, $0\in M(0)$ and $1\in M(1)$ to show the bounds are nondecreasing.
- Construct a supermodular counterexample where frictions make high types reject middling partners non-monotonically.

## Depends on

- [Becker supermodularity and positive assortative matching](becker-positive-assortative-matching.md)
- [Frictional labor market with a matching function](frictional-labor-market-with-matching.md)

## Proof depends on

None.

## Sources

- [Shimer and Smith (2000), Assortative Matching and Search, Econometrica 68, 343-369](https://doi.org/10.1111/1468-0262.00112)
