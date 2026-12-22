# Realization-weighted average behavior strategy

In a finite extensive-form game with perfect recall, take behavior profiles $\sigma^1,\ldots,\sigma^T$ with $T\ge 1$. For each player $i$, the average strategy $\bar\sigma_i^T$ is the behavior strategy defined as follows.

At an information set $I$ of $i$, let $w_t=\pi_i^{\sigma^t}(I)$ be the player's own reach and let $\sigma_i^t(I)(a)$ be the probability of action $a$ there. If $\sum_{t=1}^T w_t>0$, use

$$
\bar\sigma_i^T(I)(a)=
\frac{\sum_{t=1}^T w_t\,\sigma_i^t(I)(a)}{\sum_{t=1}^T w_t}.
$$

Otherwise any distribution on the actions at $I$ may be used.

## Depends on

- [Finite extensive-form game with information sets](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/finite-extensive-form-game-with-information-sets.md)
- [Perfect recall](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/perfect-recall.md)
- [Behavior Strategy](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/behavior-strategy.md)
- [Counterfactual reach and utility](counterfactual-reach-and-utility.md)

## Proof depends on

None.

## Sources

- M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, [*Regret Minimization in Games with Incomplete Information*](https://proceedings.neurips.cc/paper_files/paper/2007/file/08d98638c6fcd194a4b1e6992063e944-Paper.pdf), Advances in Neural Information Processing Systems 20 (2007), §2.3, (4), PDF p. 3, for the weighted ratio.
- K. Waugh, [*Abstraction in Large Extensive Games*](https://poker.cs.ualberta.ca/publications/waugh.msc.pdf), MSc thesis, University of Alberta (2009), p. 9, (2.11) and the zero-denominator case.
