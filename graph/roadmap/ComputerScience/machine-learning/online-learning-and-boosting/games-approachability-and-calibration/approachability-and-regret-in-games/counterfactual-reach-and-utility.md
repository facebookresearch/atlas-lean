# Counterfactual reach and utility

Fix a finite extensive-form game with perfect recall, a behavior profile $\sigma$ and a player $i$.
Histories are paths from the root. The reach probability $\pi^\sigma(h)$ of a history $h$ is the product of the probabilities of the actions on that path, using the specified distributions at chance nodes. In the factorization $\pi^\sigma(h)=\pi_i^\sigma(h)\pi_{-i}^\sigma(h)$, the first factor uses only $i$'s moves and the second uses all other moves, including chance. An empty product is $1$.

At an information set $I$ of $i$, the own reach $\pi_i^\sigma(I)$ is the common value of $\pi_i^\sigma(h)$ for $h\in I$. The counterfactual reach is

$$
\pi_{-i}^\sigma(I)=\sum_{h\in I}\pi_{-i}^\sigma(h).
$$

Let $Z$ be the terminal histories, $u_i(z)$ the payoff at $z$, and $\pi^\sigma(h,z)$ the product of all move probabilities from $h$ to $z$ if $h$ is a prefix of $z$, and zero otherwise. The reach-weighted counterfactual value is

$$
v_i(\sigma,I)=\sum_{h\in I}\pi_{-i}^\sigma(h)
  \sum_{z\in Z}\pi^\sigma(h,z)u_i(z).
$$

For positive counterfactual reach the normalized counterfactual utility is $u_i(\sigma,I)=v_i(\sigma,I)/\pi_{-i}^\sigma(I)$. At zero counterfactual reach the weighted value is zero; no normalized utility is needed.

## Depends on

- [Finite extensive-form game with information sets](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/finite-extensive-form-game-with-information-sets.md)
- [Perfect recall](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/perfect-recall.md)
- [Behavior Strategy](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/behavior-strategy.md)
- [Leaf](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/leaf.md)
- [Leaf Payoff](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/leaf-payoff.md)
- [Tree Semantics](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/tree-semantics.md)

## Proof depends on

None.

## Sources

- M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, [*Regret Minimization in Games with Incomplete Information*](https://proceedings.neurips.cc/paper_files/paper/2007/file/08d98638c6fcd194a4b1e6992063e944-Paper.pdf), Advances in Neural Information Processing Systems 20 (2007), Definition 1 and §2.1, PDF pp. 2-3; §3, (5), PDF p. 4, for the normalized utility.
- R. Gibson, [*Regret Minimization in Games and the Development of Champion Multiplayer Computer Poker-Playing Agents*](https://doi.org/10.7939/R39P2WF2V), PhD thesis, University of Alberta (2014), deposited version, pp. 9-12, especially Definition 2.3 and the two reach conventions on p. 12; §2.2.2, p. 16, for the weighted value.
