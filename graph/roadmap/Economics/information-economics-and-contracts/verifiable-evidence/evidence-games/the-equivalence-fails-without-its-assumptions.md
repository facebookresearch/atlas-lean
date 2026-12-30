# Without (A0) the equivalence fails

The game below satisfies all assumptions in [Evidence game](evidence-game.md), and the conclusion of [Commitment does not help in evidence games](commitment-does-not-help-in-evidence-games.md) fails for an equilibrium that satisfies (P0) but not (A0). Unless stated otherwise, $h_t(x) = -(x - t)^2$ and the prior is uniform; reward vectors and strategies list types in increasing order. An *equilibrium* is defined by (A) and (P) as in [Equilibrium of an evidence game](equilibrium-of-an-evidence-game.md), with each type maximizing its own payoff where types differ; a reward scheme gives type $t$ its preferred reward among $\{\rho(s) : s \in L(t)\}$.

*Without (A0).* $T = \{0, 2, 4\}$, $L(0) = \{0\}$, $L(2) = \{0, 2, 4\}$, $L(4) = \{0, 4\}$. The unique optimal mechanism outcome is $(0, 3, 3)$, and in the unique equilibrium satisfying (A0) and (P0) types $2$ and $4$ send $4$ and $\rho = (0, 2, 3)$; the profile in which type $2$ sends $4$, type $4$ sends $0$ and $\rho = (2, 2, 2)$ is an equilibrium satisfying (P0) but not (A0), with the strictly worse outcome $(2, 2, 2)$.

## Depends on

- [Evidence game](evidence-game.md)
- [Equilibrium of an evidence game](equilibrium-of-an-evidence-game.md)
- [Condition (A0) in an evidence game](condition-a0-in-an-evidence-game.md)
- [Condition (P0) in an evidence game](condition-p0-in-an-evidence-game.md)
- [Optimal mechanism outcome of an evidence game](optimal-mechanism-outcome-of-an-evidence-game.md)

## Proof depends on

- The theorem `Domains.Economics.MechanismDesign.EvidenceGames.outcome_ne_of_not_satisfiesA0` of the library, which proves the example for every evidence game with these types, messages, prior and payoffs

## Sources

- S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic Review* 107(3) (2017), 690–713: Appendix B.4, Example 6, pp. 709–710. The source calls the second profile a sequential equilibrium.
