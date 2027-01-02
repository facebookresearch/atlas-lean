# The equivalence fails without (SP) and differentiability

The game below satisfies all assumptions in [Evidence game](evidence-game.md) except (SP) and differentiability, and its conclusion differs from that of [Commitment does not help in evidence games](commitment-does-not-help-in-evidence-games.md). Unless stated otherwise, $h_t(x) = -(x - t)^2$ and the prior is uniform; reward vectors and strategies list types in increasing order. An *equilibrium* is defined by (A) and (P) as in [Equilibrium of an evidence game](equilibrium-of-an-evidence-game.md), with each type maximizing its own payoff where types differ; a reward scheme gives type $t$ its preferred reward among $\{\rho(s) : s \in L(t)\}$.

The peaks $v(q)$ of the page on equilibria are not defined without (SP). So here (P) asks that for every message $s$ with $\bar\sigma(s) > 0$ the reward $\rho(s)$ maximizes the expected payoff $\sum_{t \in T} q_t(s)\, h_t(x)$ over $x \in \mathbb R$ under the posterior $q(s)$.

*Without (SP) and differentiability.* $T = \{1, 2\}$, $L(1) = \{1, 2\}$, $L(2) = \{2\}$; $h_1$ and $h_2$ are strictly increasing on $(-\infty, 0]$, strictly decreasing on $[2, \infty)$, and affine on $[0, 1]$ and on $[1, 2]$, with values $-3, 0, -2$ for $h_1$ and $2, 0, 3$ for $h_2$ at $x = 0, 1, 2$. The unique optimal mechanism outcome is $(1, 0)$, while every equilibrium has outcome $(2, 2)$.

## Depends on

- [Evidence game](evidence-game.md)
- [Equilibrium of an evidence game](equilibrium-of-an-evidence-game.md)
- [Optimal mechanism outcome of an evidence game](optimal-mechanism-outcome-of-an-evidence-game.md)

## Proof depends on

None.

## Sources

- S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic Review* 107(3) (2017), 690–713: Appendix B.1–B.7, Examples 3–9, as on the page before the split; the subsection for this example is not located yet and is left for a comparison with the source. The payoffs are the source's piecewise-linear payoffs, which it notes may be smoothed.
