# Bit complexity of finite-horizon backward induction

Consider a fully observable finite Markov decision process with explicitly tabulated rational rewards and transition probabilities, and an undiscounted horizon $H$ in unary. Backward induction computes the optimal expected sum of the next $H$ rewards, starting with zero reward at the terminal stage.

To expand the bit-complexity step, specify how to represent the rational Bellman values, bound the sizes of the intermediate numerators and denominators, and account for exact arithmetic and the final comparison with the input threshold. The bound needed is polynomial in the binary table and threshold lengths and in the unary horizon length, not merely a count of arithmetic operations. A binary horizon is outside this step.

## Depends on

- [Finite-horizon Bellman values](../finite-horizon-bellman-problems/finite-horizon-value.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

None.

## Sources

- C. H. Papadimitriou and J. N. Tsitsiklis, [*The Complexity of Markov Decision Processes*](https://www.mit.edu/~jnt/Papers/J016-87-mdp-complexity.pdf), Mathematics of Operations Research 12 (1987), pp. 444–445, Theorem 1 and the paragraph after the proof (finite-horizon dynamic programming and the size of the horizon versus the input).
- M. Mundhenk, J. Goldsmith, C. Lusena and E. Allender, [*Complexity of Finite-Horizon Markov Decision Process Problems*](https://doi.org/10.1145/347476.347480), Journal of the ACM 47 (2000), §4 and §4.2.1 (polynomially bounded horizons and the dynamic-programming upper bound).
