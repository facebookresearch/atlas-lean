# Counterfactual regret matching rates and self-play

In a finite two-player zero-sum extensive-form game with perfect recall, let both players start with zero cumulative regrets. At each information set, apply unconditional regret matching to the cumulative counterfactual action regrets from previous rounds: normalize their positive parts if any are positive, and play uniformly otherwise. Both players update from the same behavior profile each round.

For every $\varepsilon>0$ there is an integer $T_0\ge 1$ such that for each $T\ge T_0$ the realization-weighted average strategies over rounds $1,\ldots,T$ form an $\varepsilon$-Nash equilibrium: neither player can gain more than $\varepsilon$ in expected payoff by changing strategy alone.

## Expansion

- Decompose the full counterfactual regret for a fixed continuation at an information set into action regrets at that set and its descendants, weighted by the continuation's own reach from the set and its action probabilities (Gibson, Lemma B.1).
- State the squared regret bound for unconditional regret matching: for a finite nonempty action set $A$ and round payoff ranges $\Delta_t$, the sum of squares of the positive average action regrets after $T\ge 1$ rounds is at most $|A|\sum_{t=1}^T\Delta_t^2/T^2$ (Lanctot, Theorem 2).
- For a player $i$ with nonempty set of information sets $\mathcal I_i$, terminal payoff range $\Delta_i$ and action sets $A(I)$, state the bounds against any opponent sequence after $T\ge 1$ rounds of this rule: at most $\Delta_i\sqrt{|A(I)|/T}$ for immediate counterfactual regret at $I$ and at most $\Delta_i|\mathcal I_i|\sqrt{\max_{I\in\mathcal I_i}|A(I)|/T}$ for average overall regret (Zinkevich et al., Theorem 4; Lanctot, pp. 134-135).
- State the self-play conclusion above for the average strategies, including a player with no decisions, whose overall regret is zero.

## Depends on

- [Finite extensive-form game with information sets](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/finite-extensive-form-game-with-information-sets.md)
- [Perfect recall](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/perfect-recall.md)
- [Behavior Strategy](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/behavior-strategy.md)
- [Expected Payoff](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/expected-payoff.md)
- [Immediate counterfactual regret](immediate-counterfactual-regret.md)
- [Unconditional regret matching](../../../../../GameTheory/noncooperative-games/no-regret-dynamics/urm.md)
- [Realization-weighted average behavior strategy](realization-weighted-average-strategy.md)
- [Behavioral Nash equilibrium](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/nash-equilibrium-in-behavioral-strategies/is-behavioral-nash.md)
- [Average overall regret in extensive-form games](average-overall-regret-in-extensive-games.md)
- [Counterfactual reach and utility](counterfactual-reach-and-utility.md)
- [Leaf Payoff](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/leaf-payoff.md)

## Proof depends on

- [Immediate counterfactual regrets bound overall regret](overall-regret-bound-by-immediate-regrets.md)
- [Low overall regret gives an approximate Nash equilibrium in extensive-form games](average-regret-and-approximate-nash-equilibrium.md)

## Sources

- M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, [*Regret Minimization in Games with Incomplete Information*](https://proceedings.neurips.cc/paper_files/paper/2007/file/08d98638c6fcd194a4b1e6992063e944-Paper.pdf), Advances in Neural Information Processing Systems 20 (2007), Definition 1, PDF p. 2, §2.3, Theorem 2, PDF p. 3, §3, (7)-(8), Theorem 4 and the following paragraph, PDF p. 4, and §4.2, PDF p. 5. Theorem 4 uses the maximum action count in both bounds.
- R. Gibson, [*Regret Minimization in Games and the Development of Champion Multiplayer Computer Poker-Playing Agents*](https://doi.org/10.7939/R39P2WF2V), PhD thesis, University of Alberta (2014), deposited version, §2.2.2, p. 17, for convergence of the average profile; Appendix B, p. 122 for descendants and reach between sets, (B.4) and Lemma B.1 with its induction, pp. 125-126.
- M. Lanctot, [*Monte Carlo Sampling and Regret Minimization for Equilibrium Computation and Decision-Making in Large Extensive Form Games*](https://doi.org/10.7939/R3K085), PhD thesis, University of Alberta (2013), deposited version, Algorithm 1 and Theorem 1, pp. 22-23; §4.5, Theorem 2, pp. 51-52, and its proof on pp. 132-133; Appendix A.2, proof of Lemma 10, p. 134, for the local factor $\sqrt{|A(I)|}$ before taking the maximum, and p. 135 for the perfect-recall case.
