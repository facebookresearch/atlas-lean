# Low overall regret gives an approximate Nash equilibrium in extensive-form games

Let $\sigma^1,\ldots,\sigma^T$ be behavior profiles in a finite two-player extensive-form game with perfect recall and opposite payoffs at every terminal history. Suppose $T\ge 1$ and both players' average overall regrets satisfy $R_i^T\le\varepsilon$ for some $\varepsilon\ge 0$.

Then the profile $\bar\sigma^T$ of their realization-weighted average strategies is a $2\varepsilon$-Nash equilibrium: for each player $i$ and every alternative behavior strategy $\tau_i$,

$$
u_i(\tau_i,\bar\sigma_{-i}^T)\le u_i(\bar\sigma^T)+2\varepsilon,
$$

where $u_i$ is the expected terminal payoff and $\bar\sigma_{-i}^T$ is the other player's average strategy.

## Depends on

- [Finite extensive-form game with information sets](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/finite-extensive-form-game-with-information-sets.md)
- [Perfect recall](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/perfect-recall.md)
- [Behavior Strategy](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/behavior-strategy.md)
- [Leaf](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/leaf.md)
- [Leaf Payoff](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/leaf-payoff.md)
- [Expected Payoff](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/expected-payoff.md)
- [Average overall regret in extensive-form games](average-overall-regret-in-extensive-games.md)
- [Realization-weighted average behavior strategy](realization-weighted-average-strategy.md)
- [Behavioral Nash equilibrium](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/nash-equilibrium-in-behavioral-strategies/is-behavioral-nash.md)

## Proof depends on

- [Sequence form and realization plans](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/sequence-form-and-realization-plans.md)
- [Realization plans correspond to behavior strategies](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/realization-plans-correspond-to-behavior-strategies.md)
- [Sequence-form payoff matrices](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/sequence-form-payoff-matrices.md)

## Related topics

- [No-regret dynamics give approximate saddle points](../../no-regret-dynamics-give-approximate-saddle-point/no-regret-approx-saddle.md)

## Sources

- M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, [*Regret Minimization in Games with Incomplete Information*](https://proceedings.neurips.cc/paper_files/paper/2007/file/08d98638c6fcd194a4b1e6992063e944-Paper.pdf), Advances in Neural Information Processing Systems 20 (2007), §2.2, (2), and §2.3, Theorem 2, PDF p. 3, with strict regret hypotheses.
- R. Gibson, [*Regret Minimization in Games and the Development of Champion Multiplayer Computer Poker-Playing Agents*](https://doi.org/10.7939/R39P2WF2V), PhD thesis, University of Alberta (2014), deposited version, Definition 2.4, p. 13, and Theorem 2.1, p. 15, for the non-strict version; Theorem 4.4 and its proof with $\delta=0$, p. 47.
- K. Waugh, [*Abstraction in Large Extensive Games*](https://poker.cs.ualberta.ca/publications/waugh.msc.pdf), MSc thesis, University of Alberta (2009), pp. 9 and 11 for bilinear payoffs and the average-strategy argument.
