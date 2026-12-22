# Average overall regret in extensive-form games

Let $\sigma^1,\ldots,\sigma^T$ be behavior profiles in a finite extensive-form game with perfect recall, with $T\ge 1$. For player $i$ let $\Sigma_i$ be the set of behavior strategies, $\sigma_{-i}^t$ the other players' strategies at round $t$, and $u_i$ the expected terminal payoff under a profile.

Player $i$'s average overall regret compares play to a single strategy fixed across the rounds:

$$
R_i^T=\frac{1}{T}\max_{\tau_i\in\Sigma_i}
\sum_{t=1}^T\bigl(u_i(\tau_i,\sigma_{-i}^t)-u_i(\sigma^t)\bigr).
$$

## Depends on

- [Finite extensive-form game with information sets](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/finite-extensive-form-game-with-information-sets.md)
- [Perfect recall](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/perfect-recall.md)
- [Behavior Strategy](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/behavior-strategy.md)
- [Tree Semantics](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/tree-semantics.md)
- [Expected Payoff](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/expected-payoff.md)

## Proof depends on

None.

## Sources

- M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, [*Regret Minimization in Games with Incomplete Information*](https://proceedings.neurips.cc/paper_files/paper/2007/file/08d98638c6fcd194a4b1e6992063e944-Paper.pdf), Advances in Neural Information Processing Systems 20 (2007), §§2.1 and 2.3, PDF p. 3, (3).
- R. Gibson, [*Regret Minimization in Games and the Development of Champion Multiplayer Computer Poker-Playing Agents*](https://doi.org/10.7939/R39P2WF2V), PhD thesis, University of Alberta (2014), deposited version, §2.2, (2.2), p. 15, for cumulative regret in the general game.
