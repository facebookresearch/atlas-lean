# Gittins index theorem

Let a [rested Markov bandit](rested-markov-bandit.md) have arms $(S_i, P_i, r_i)$ for $i = 1, \dots, k$, let
$0 < \alpha < 1$ and fix a joint state $x \in S_1 \times \dots \times S_k$. If $\pi^*$ is a
[Gittins index policy](gittins-index-policy.md) from $x$ for the discount $\alpha$, with any rule for breaking ties,
then no policy has a larger [discounted value](discounted-value-of-a-policy.md) from $x$:

$$
V^{\pi^*}(x) = \sup_{\pi} V^{\pi}(x),
$$

with the supremum taken over all policies for the bandit, that is, over all history-dependent randomized policies.

## Remarks

The source's claims beyond the statement above. The source notes that the theorem depends on geometric discounting:
for a discount sequence that is not exponential, there are Markov chains whose optimal policies are not index
policies. It also notes that the theorem fails when several arms may be played in each round (§35.6, Note 6, p. 455).
The source states this without proof.

## Depends on

- [Rested Markov bandit](rested-markov-bandit.md)
- [Gittins index policy](gittins-index-policy.md)
- [Discounted value of a policy in a rested Markov bandit](discounted-value-of-a-policy.md)

## Proof depends on

- [Gittins index of a finite Markov arm](../../../../../heuristic-search-and-planning/markov-decision-processes/gittins-index.md)
- [Prevailing-charge bound for one arm of a rested Markov bandit](prevailing-charge-bound.md)
- [Greedy interleaving of nonincreasing sequences](greedy-interleaving-of-nonincreasing-sequences.md)
- [Independent-chain representation of a rested Markov bandit](independent-chain-representation.md)
- [Marginal consistency of the history laws](../../../../../heuristic-search-and-planning/markov-decision-processes/map-fst-law-succ.md)
- [Termwise comparison of finite sums](../../../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum.md)
- [Geometric series](../../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)
- [Comparison test for summable families](../../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/comparison-test-for-summable-families.md)
- [Partial sums of a summable sequence converge to its sum](../../../../../../Topology/infinite-sums/partial-sums-of-a-summable-sequence-converge-to-its-sum.md)
- [Limit of a finite sum](../../../../../../Topology/topological-groups/limit-of-a-finite-sum.md)
- [Limit of a constant multiple](../../../../../../Topology/topological-groups/limit-of-a-constant-multiple.md)
- [Powers of a nonnegative number below one tend to zero](../../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/powers-of-a-nonnegative-number-below-one-tend-to-zero.md)
- [Limits preserve non-strict inequalities](../../../../../../Topology/ordered-topological-spaces/limits-preserve-non-strict-inequalities.md)
- [Uniqueness of a Hausdorff limit](../../../../../../Analysis/sequences-and-series/limits-of-real-sequences/unique-limit.md)

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), §35.4.2:
  Theorem 35.9, p. 450, and its proof, pp. 451–453. The source takes Borel state spaces, one state space, transition
  kernel and reward function shared by all arms, Assumption 35.6 for every chain, the value as the expectation of the
  discounted reward series, and rounds numbered from $1$; the page takes a finite state space, a transition matrix and
  a reward function for each arm, the value as the series of discounted expected rewards, and rounds numbered from
  $0$. <https://tor-lattimore.com/downloads/book/book.pdf>
