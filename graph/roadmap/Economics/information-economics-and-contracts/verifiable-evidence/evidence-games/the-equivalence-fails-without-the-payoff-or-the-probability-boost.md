# The equivalence fails without the payoff or the probability boost

The game below satisfies all assumptions in [Evidence game](evidence-game.md), and the conclusion of [Commitment does not help in evidence games](commitment-does-not-help-in-evidence-games.md) fails for limits of equilibria of perturbed games in which the payoff boost or the probability boost is dropped. Unless stated otherwise, $h_t(x) = -(x - t)^2$ and the prior is uniform; reward vectors and strategies list types in increasing order. An *equilibrium* is defined by (A) and (P) as in [Equilibrium of an evidence game](equilibrium-of-an-evidence-game.md), with each type maximizing its own payoff where types differ; a reward scheme gives type $t$ its preferred reward among $\{\rho(s) : s \in L(t)\}$.

*Without the payoff or the probability boost.* $T = \{0, 2, 4, 6\}$, $L(0) = \{0, 4\}$, $L(2) = T$, $L(4) = \{4\}$, $L(6) = \{4, 6\}$. The unique optimal mechanism outcome is $(2, 4, 2, 4)$; the outcome $(3, 3, 3, 3)$ is a limit of equilibria of the perturbed games $\Gamma^\varepsilon$ both when $\varepsilon_6 = 0$ and all other $\varepsilon_t, \varepsilon_{t|t}$ equal $\varepsilon \to 0$, and when $\varepsilon_{6|6} = 0$ and all others equal $\varepsilon \to 0$.

The perturbed games are those of the page on truth-leaning equilibria, with the value $0$ also allowed for the named boost. In the second case message $6$ may be sent by no type; it then has no posterior, and its reward is not restricted, as in (P).

## Depends on

- [Evidence game](evidence-game.md)
- [Equilibrium of an evidence game](equilibrium-of-an-evidence-game.md)
- [Truth-leaning equilibrium of an evidence game](truth-leaning-equilibrium-of-an-evidence-game.md)
- [Optimal mechanism outcome of an evidence game](optimal-mechanism-outcome-of-an-evidence-game.md)

## Proof depends on

- The theorem `Domains.Economics.MechanismDesign.EvidenceGames.isOptimalMechanismOutcome_iff_twoPieces` of the library, for the optimal mechanism outcome only; the two limits are proved in the description of this change

## Sources

- S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic Review* 107(3) (2017), 690–713: Appendix B.6, Example 8, pp. 710–711.
