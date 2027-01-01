# Regret bounds for counterfactual regret matching

In a finite two-player zero-sum extensive-form game with perfect recall, let $i$ be a player with a nonempty set $\mathcal I_i$ of information sets. Write $A(I)$ for the actions at $I\in\mathcal I_i$, and $\Delta_i$ for the difference between the largest and the smallest terminal payoff of $i$.

Over rounds $1,\ldots,T$ with $T\ge 1$, let $i$ start with zero cumulative regrets and at each information set apply unconditional regret matching to the cumulative counterfactual action regrets from previous rounds: normalize their positive parts if any are positive, and play uniformly otherwise. The opponent may use any behavior strategy in each round. Then the immediate counterfactual regret at each $I\in\mathcal I_i$ and the average overall regret of $i$ satisfy

$$
R_{i,\mathrm{imm}}^T(I)\le\Delta_i\sqrt{\frac{|A(I)|}{T}},\qquad
R_i^T\le\Delta_i\,|\mathcal I_i|\sqrt{\frac{\max_{I\in\mathcal I_i}|A(I)|}{T}}.
$$

## Depends on

- [Finite extensive-form game with information sets](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/finite-extensive-form-game-with-information-sets.md)
- [Perfect recall](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/perfect-recall.md)
- [Behavior Strategy](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/behavior-strategy.md)
- [Leaf Payoff](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/leaf-payoff.md)
- [Immediate counterfactual regret](immediate-counterfactual-regret.md)
- [Unconditional regret matching](../../../../../GameTheory/noncooperative-games/no-regret-dynamics/urm.md)
- [Average overall regret in extensive-form games](average-overall-regret-in-extensive-games.md)

## Proof depends on

- [Counterfactual reach and utility](counterfactual-reach-and-utility.md): at $I$, take the reach-weighted values of the actions as the payoffs of the round. Their range is at most $\pi_{-i}^{\sigma^t}(I)\,\Delta_i$, and perfect recall gives $\pi_{-i}^{\sigma^t}(I)\le 1$.
- [Squared regret bound for unconditional regret matching](squared-regret-bound-for-regret-matching.md): with these payoffs it bounds the immediate regret at $I$.
- [Immediate counterfactual regrets bound overall regret](overall-regret-bound-by-immediate-regrets.md): sum the local bounds over $\mathcal I_i$.

## Sources

- M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, [*Regret Minimization in Games with Incomplete Information*](https://proceedings.neurips.cc/paper_files/paper/2007/file/08d98638c6fcd194a4b1e6992063e944-Paper.pdf), Advances in Neural Information Processing Systems 20 (2007), §3, (7)-(8) and Theorem 4, PDF p. 4. Theorem 4 uses the maximum action count in both bounds.
- M. Lanctot, [*Monte Carlo Sampling and Regret Minimization for Equilibrium Computation and Decision-Making in Large Extensive Form Games*](https://doi.org/10.7939/R3K085), PhD thesis, University of Alberta (2013), deposited version, Appendix A.2, proof of Lemma 10, p. 134, for the local factor $\sqrt{|A(I)|}$ before taking the maximum, and p. 135 for the perfect-recall case.
