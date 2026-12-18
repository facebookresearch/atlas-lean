# Greedy interleaving of nonincreasing sequences

Let $k \ge 1$, and let $(c_{i,u})_{u \ge 0}$ be a bounded nonincreasing sequence of real numbers for
$i = 1, \dots, k$. For a sequence $a = (a_t)_{t \ge 0}$ in $\{1, \dots, k\}$, let $n_i(a, t)$ be the number of
$s < t$ with $a_s = i$, and let

$$
I_t(c, a) = c_{a_t,\, n_{a_t}(a, t)},
$$

the first entry of the sequence of $a_t$ not taken by $a_0, \dots, a_{t-1}$. Call $a^*$ greedy if, for every
$t \ge 0$, the value $i = a^*_t$ maximizes $c_{i,\, n_i(a^*, t)}$ over $i \in \{1, \dots, k\}$. Then for every
$0 < \alpha < 1$ and every greedy $a^*$,

$$
\sum_{t=0}^{\infty} \alpha^t I_t(c, a^*) = \sup_{a} \sum_{t=0}^{\infty} \alpha^t I_t(c, a),
$$

with the supremum taken over all sequences $a \in \{1, \dots, k\}^{\mathbb{N}}$.

## Depends on

None.

## Proof depends on

- [Rearrangement inequality](../../../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/rearrangement-inequality.md)
- [Termwise comparison of finite sums](../../../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum.md)
- [Geometric series](../../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)
- [Comparison test for summable families](../../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/comparison-test-for-summable-families.md)
- [Partial sums of a summable sequence converge to its sum](../../../../../../Topology/infinite-sums/partial-sums-of-a-summable-sequence-converge-to-its-sum.md)
- [Limits preserve non-strict inequalities](../../../../../../Topology/ordered-topological-spaces/limits-preserve-non-strict-inequalities.md)

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), §35.4.2,
  Lemma 35.10, p. 451, whose proof is Exercise 35.9, pp. 458–459. The source states the lemma for all nonincreasing
  real sequences, with entries and rounds numbered from $1$; the page takes bounded sequences, with entries and rounds
  numbered from $0$. <https://tor-lattimore.com/downloads/book/book.pdf>
