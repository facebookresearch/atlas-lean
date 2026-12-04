# Obviously strategy-proof mechanisms without transfers are millipedes

In an environment without transfers with rich domains, as in [rich domains, payoffs and clinching](rich-domains-payoffs-and-clinching.md), every obviously strategy-proof mechanism is equivalent to a [millipede mechanism](millipede-games.md), and every millipede mechanism is obviously strategy-proof.

## Proof sketch

Greedy play in a millipede is obviously dominant: clinching the best possible payoff when available is optimal, and condition 3 guarantees that passing loses nothing otherwise. Conversely, an OSP game can be made one of [perfect information](simply-dominant-plans-survive-perfect-information-refinement.md) with Nature moving first; if an on-path history has two passing actions, obvious dominance gives a continuation strategy guaranteeing the top possible payoff after one of them, which can be offered as a clinching action already at that history; pruning unused actions and repeating leaves at most one passing action, and richness yields condition 3.

## Depends on

- [Rich domains, payoffs and clinching](rich-domains-payoffs-and-clinching.md)
- [Millipede games](millipede-games.md)
- [Planning horizons and simple dominance](planning-horizons-and-simple-dominance.md)

## Proof depends on

- [Simply dominant plans survive perfect-information refinement](simply-dominant-plans-survive-perfect-information-refinement.md)

## Sources

- Marek Pycia and Peter Troyan, "A Theory of Simplicity in Games and Mechanism Design", Econometrica 91(4) (2023), 1495–1526, doi:10.3982/ECTA16310, Section 4.1, Theorem 5 (p. 1510); proof in Appendix A.4, Lemmas A.3–A.7 (pp. 1520–1521).
- Marek Pycia and Peter Troyan, Supplement to "A Theory of Simplicity in Games and Mechanism Design", Econometrica Supplementary Material (2023), Appendix B.2, proofs of Lemmas A.3–A.7 (pp. 4–9).
