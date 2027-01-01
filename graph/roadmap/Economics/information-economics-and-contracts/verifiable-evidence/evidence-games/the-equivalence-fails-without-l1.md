# The equivalence fails without (L1)

The game below satisfies all assumptions in [Evidence game](evidence-game.md) except (L1), and its conclusion differs from that of [Commitment does not help in evidence games](commitment-does-not-help-in-evidence-games.md). Unless stated otherwise, $h_t(x) = -(x - t)^2$ and the prior is uniform; reward vectors and strategies list types in increasing order. An *equilibrium* is defined by (A) and (P) as in [Equilibrium of an evidence game](equilibrium-of-an-evidence-game.md), with each type maximizing its own payoff where types differ; a reward scheme gives type $t$ its preferred reward among $\{\rho(s) : s \in L(t)\}$.

*Without (L1).* $T = \{0, 2, 4\}$, $L(0) = \{0\}$, $L(2) = \{2\}$, $L(4) = \{0, 2\}$. The unique optimal mechanism outcome is $(0, 3, 3)$. No type can send message $4$, so (A) and (P) leave the reward $\rho(4)$ free. Up to the value of $\rho(4)$, there are exactly two equilibria, and so exactly two equilibrium outcomes: type $4$ sends $2$, with $\rho = (0, 3)$ on messages $0, 2$ and outcome $(0, 3, 3)$; or type $4$ sends $0$, with $\rho = (2, 2)$ and the strictly worse outcome $(2, 2, 2)$.

## Depends on

- [Evidence game](evidence-game.md)
- [Equilibrium of an evidence game](equilibrium-of-an-evidence-game.md)
- [Optimal mechanism outcome of an evidence game](optimal-mechanism-outcome-of-an-evidence-game.md)

## Proof depends on

None.

## Expansion

Compare the number of equilibria with the source. No type can send message $4$, so conditions (A) and (P) do not restrict the reward $\rho(4)$, and the statement counts equilibria up to the value of $\rho(4)$. The two equilibria of the statement are determined by the strategy and the rewards on the messages $0$ and $2$, and there are two equilibrium outcomes, but infinitely many pairs $(\sigma, \rho)$ on all three messages. Check whether the source, too, counts the rewards on the two available messages only.

## Sources

- S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic Review* 107(3) (2017), 690–713: Appendix B.1–B.7, Examples 3–9, as on the page before the split; the subsection for this example is not located yet and is left for a comparison with the source.
