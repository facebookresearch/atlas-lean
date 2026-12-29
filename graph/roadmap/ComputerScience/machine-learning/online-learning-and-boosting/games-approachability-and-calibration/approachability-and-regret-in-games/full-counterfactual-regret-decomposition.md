# Decomposition of full counterfactual regret

Fix a player $i$ in a finite extensive-form game with perfect recall. Let $\sigma^1,\ldots,\sigma^T$ be behavior profiles, with $T\ge 1$, and let $\tau_i$ be a fixed behavior strategy for $i$. Write $\sigma^t_{-i}$ for the other players' strategies and $v_i$ for the reach-weighted counterfactual value.

At an information set $I$ of $i$, the full cumulative counterfactual regret for $\tau_i$ is

$$
F_i^T(I,\tau_i)=\sum_{t=1}^T
\bigl(v_i((\tau_i,\sigma^t_{-i}),I)-v_i(\sigma^t,I)\bigr).
$$

Let $D(I)$ consist of the information sets $J$ of $i$ for which some history in $J$ extends a history in $I$, including $J=I$. Along such an extension, let $p_{\tau_i}(I,J)$ be the product of $i$'s action probabilities under $\tau_i$, starting at $I$ and stopping before the move at $J$. Perfect recall fixes the sequence of own moves, and $p_{\tau_i}(I,I)=1$.

For $a$ in the action set $A(J)$, let $\tau_i(J)(a)$ be its probability and $C_i^T(J,a)$ its cumulative counterfactual regret. Then

$$
F_i^T(I,\tau_i)=\sum_{J\in D(I)}p_{\tau_i}(I,J)
  \sum_{a\in A(J)}\tau_i(J)(a)C_i^T(J,a).
$$

## Depends on

- [Finite extensive-form game with information sets](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/finite-extensive-form-game-with-information-sets.md)
- [Perfect recall](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/perfect-recall.md)
- [Behavior Strategy](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/behavior-strategy.md)
- [Counterfactual reach and utility](counterfactual-reach-and-utility.md)
- [Immediate counterfactual regret](immediate-counterfactual-regret.md)

## Proof depends on

None.

## Sources

- R. Gibson, [*Regret Minimization in Games and the Development of Champion Multiplayer Computer Poker-Playing Agents*](https://doi.org/10.7939/R39P2WF2V), PhD thesis, University of Alberta (2014), [University of Alberta PDF](https://poker.cs.ualberta.ca/publications/gibson.phd.pdf), Appendix B, p. 122 for descendants and reach between information sets, (B.4) and Lemma B.1 with its proof, pp. 125-126.
