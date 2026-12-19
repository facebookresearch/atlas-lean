# Immediate counterfactual regrets bound overall regret

For any $T\ge 1$ behavior profiles in a finite extensive-form game with perfect recall, let $R_i^T$ be player $i$'s average overall regret. Write $\mathcal I_i$ for the player's information sets and $R_{i,\mathrm{imm}}^T(I)$ for the immediate counterfactual regret at $I$. Then

$$
R_i^T\le \sum_{I\in\mathcal I_i}\max\{R_{i,\mathrm{imm}}^T(I),0\}.
$$

If $i$ has no decision to make, both sides are zero.

## Depends on

- [Finite extensive-form game with information sets](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/finite-extensive-form-game-with-information-sets.md)
- [Perfect recall](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/perfect-recall.md)
- [Behavior Strategy](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/behavior-strategy.md)
- [Average overall regret in extensive-form games](average-overall-regret-in-extensive-games.md)
- [Immediate counterfactual regret](immediate-counterfactual-regret.md)

## Proof depends on

- The decomposition of full counterfactual regret for a fixed continuation into action regrets weighted by that continuation's own probabilities (Gibson, Lemma B.1), and its sum over the player's first information sets (Theorem 5.1).

## Sources

- M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, [*Regret Minimization in Games with Incomplete Information*](https://proceedings.neurips.cc/paper_files/paper/2007/file/08d98638c6fcd194a4b1e6992063e944-Paper.pdf), Advances in Neural Information Processing Systems 20 (2007), §3, Theorem 3, PDF p. 4, in the two-player zero-sum setting.
- R. Gibson, [*Regret Minimization in Games and the Development of Champion Multiplayer Computer Poker-Playing Agents*](https://doi.org/10.7939/R39P2WF2V), PhD thesis, University of Alberta (2014), deposited version, Theorem 2.3, p. 17, for perfect recall without the zero-sum restriction; Appendix B, (B.4) and Lemma B.1, pp. 125-126, §5.1, p. 56, and Appendix C, Theorem 5.1 and its proof, p. 133, for the underlying cumulative identity.
