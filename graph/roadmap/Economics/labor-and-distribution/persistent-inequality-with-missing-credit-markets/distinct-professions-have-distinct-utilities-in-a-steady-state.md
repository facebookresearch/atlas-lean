
# Distinct professions have distinct utilities in a steady state

In a steady state $(\lambda, c, w, x)$ of the [economy with self-financed training](steady-state-of-an-economy-with-self-financed-training.md), let $h$ and $h'$ be professions with $x(h) > x(h')$. The page assumes that neither profession is dominated in the sense of the definition page and that each is occupied by a dynasty that stays in it at every date. Then $w(h) > w(h')$ and $w(h) - x(h) > w(h') - x(h')$, and at every date a dynasty that stays at $h$ has strictly higher consumption and lifetime utility than a dynasty that stays at $h'$. By [the no-mobility page](there-is-no-mobility-across-distinct-professions-in-a-steady-state.md), almost every dynasty stays in its profession.

## Depends on

- [Steady state of an economy where parents finance their children's training](steady-state-of-an-economy-with-self-financed-training.md)

## Proof depends on

The proof uses only the optimality of the staying dynasties' plans, which holds in any equilibrium, and that $u$ is strictly increasing; it cites no other page. A dynasty that stays at a profession $k$ has value $u(w(k) - x(k))/(1 - \delta)$.

Since $h$ is not dominated, $x(h) > x(h')$ forces $w(h) > w(h')$. For the dynasty that stays at $h$, staying is optimal, and choosing $h'$ for the child and staying there afterwards is feasible because $x(h') < x(h) \le w(h)$. So

$$\frac{u(w(h) - x(h))}{1 - \delta} \ge u(w(h) - x(h')) + \frac{\delta\, u(w(h') - x(h'))}{1 - \delta} > \frac{u(w(h') - x(h'))}{1 - \delta},$$

using $w(h) > w(h')$ and that $u$ is strictly increasing, which holds because $u$ is increasing and strictly concave. Hence $u(w(h) - x(h)) > u(w(h') - x(h'))$, that is, $w(h) - x(h) > w(h') - x(h')$. A dynasty that stays in its profession has constant consumption $w - x$, so the comparison holds at every date.

## Remarks

Mookherjee and Ray (2003), Section 3.1, Proposition 2 states: "Suppose that two dynasties inhabit two distinct professions in some steady state. Then they must enjoy different levels of consumption (and utility) at every date."

## Sources
- D. Mookherjee and D. Ray, "Persistent inequality", *Review of Economic Studies* 70(2):369–393, 2003, <https://doi.org/10.1111/1467-937X.00248> (version read: the typeset journal article): Section 3.1, Proposition 2, and its proof in the Appendix.
