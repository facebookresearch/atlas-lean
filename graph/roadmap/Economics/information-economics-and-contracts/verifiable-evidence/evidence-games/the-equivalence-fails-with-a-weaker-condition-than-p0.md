# The equivalence fails with a weaker condition than (P0)

The game below satisfies all assumptions in [Evidence game](evidence-game.md), and the conclusion of [Commitment does not help in evidence games](commitment-does-not-help-in-evidence-games.md) fails for an equilibrium that satisfies (A0) and only the weaker condition below in place of (P0). Unless stated otherwise, $h_t(x) = -(x - t)^2$ and the prior is uniform; reward vectors and strategies list types in increasing order. An *equilibrium* is defined by (A) and (P) as in [Equilibrium of an evidence game](equilibrium-of-an-evidence-game.md), with each type maximizing its own payoff where types differ; a reward scheme gives type $t$ its preferred reward among $\{\rho(s) : s \in L(t)\}$.

*With a weaker condition than (P0).* $T = \{0, 3, 10, 11\}$, $L(0) = T$, $L(3) = \{3\}$, $L(10) = \{3, 10\}$, $L(11) = \{3, 11\}$. The unique equilibrium satisfying (A0) and (P0) has $\sigma(\cdot \mid 0) = (0, 0, \tfrac37, \tfrac47)$, every other type revealing itself, and $\rho = (0, 3, 7, 7)$, with outcome $(7, 3, 7, 7)$, the unique optimal mechanism outcome; the profile in which every type sends $3$ with $\rho = (0, 6, 5, 5.5)$ is an equilibrium satisfying (A0) and, at each unused message $t$, $\rho(t) = v(p \mid \{r : t \in L(r)\})$, with outcome $(6, 6, 6, 6)$.

## Depends on

- [Evidence game](evidence-game.md)
- [Equilibrium of an evidence game](equilibrium-of-an-evidence-game.md)
- [Condition (A0) in an evidence game](condition-a0-in-an-evidence-game.md)
- [Condition (P0) in an evidence game](condition-p0-in-an-evidence-game.md)
- [Optimal mechanism outcome of an evidence game](optimal-mechanism-outcome-of-an-evidence-game.md)

## Proof depends on

- The theorem `Domains.Economics.MechanismDesign.EvidenceGames.outcome_ne_of_conditionalValue` of the library, which proves the example for every evidence game with these types, messages, prior and payoffs

## Sources

- S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic Review* 107(3) (2017), 690–713: Appendix B.5, Example 7, p. 710.
