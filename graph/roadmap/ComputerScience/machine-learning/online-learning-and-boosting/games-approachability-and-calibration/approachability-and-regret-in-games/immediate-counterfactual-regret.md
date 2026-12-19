# Immediate counterfactual regret

Take $T\ge 1$ behavior profiles $\sigma^1,\ldots,\sigma^T$ in a finite extensive-form game with perfect recall. Fix an information set $I$ of player $i$ with nonempty action set $A(I)$. Write $\sigma^{t,I\to a}$ for $\sigma^t$ with only the distribution at $I$ changed, to play $a$ with certainty.

Using the reach-weighted value $v_i$, the cumulative counterfactual regret for action $a\in A(I)$ is

$$
C_i^T(I,a)=\sum_{t=1}^T\bigl(v_i(\sigma^{t,I\to a},I)-v_i(\sigma^t,I)\bigr).
$$

A round with zero counterfactual reach contributes zero. The immediate counterfactual regret at $I$ is

$$
R_{i,\mathrm{imm}}^T(I)=\frac{1}{T}\max_{a\in A(I)}C_i^T(I,a).
$$

## Depends on

- [Finite extensive-form game with information sets](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/finite-extensive-form-game-with-information-sets.md)
- [Perfect recall](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/perfect-recall.md)
- [Behavior Strategy](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/behavior-strategy.md)
- [Counterfactual reach and utility](counterfactual-reach-and-utility.md)

## Proof depends on

None.

## Sources

- M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, [*Regret Minimization in Games with Incomplete Information*](https://proceedings.neurips.cc/paper_files/paper/2007/file/08d98638c6fcd194a4b1e6992063e944-Paper.pdf), Advances in Neural Information Processing Systems 20 (2007), §3, PDF p. 4, (5)-(7); (7) uses the per-round average rather than the cumulative sum.
- M. Lanctot, [*Monte Carlo Sampling and Regret Minimization for Equilibrium Computation and Decision-Making in Large Extensive Form Games*](https://doi.org/10.7939/R3K085), PhD thesis, University of Alberta (2013), deposited version, pp. 20-21, (2.15)-(2.17) and the cumulative regret before (2.18).
