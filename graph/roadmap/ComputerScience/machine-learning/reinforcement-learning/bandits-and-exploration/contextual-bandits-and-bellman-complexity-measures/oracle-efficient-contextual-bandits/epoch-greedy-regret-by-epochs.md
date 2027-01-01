# Epoch-greedy regret with sample-dependent exploitation counts

Run epoch-greedy $B$ on a contextual bandit with nonempty policy class $H$ and any exploitation count rule $s$. Let $T,L$ be positive integers and fix real numbers $n_1,\ldots,n_L$, thresholds for the numbers of exploitation rounds, such that

$$
T\le L+\sum_{\ell=1}^L n_\ell.
$$

Then the expected regret satisfies

$$
\Delta R(B,H,T)\le L+\sum_{\ell=1}^L\mu_\ell(H,s)
+T\sum_{\ell=1}^L\Pr\{s(Z_1^\ell)<n_\ell\}.
$$

Here $Z_1^\ell$ has the law of $\ell$ independent uniform exploration observations used to define the exploitation cost $\mu_\ell(H,s)$.

For a finite class with a fixed order for breaking ties, [Epoch-greedy regret decomposition](epoch-greedy-regret-decomposition.md) gives the bound with an outline of its proof.

## Depends on

- [Expected regret in contextual bandits with side information](expected-regret-with-side-information.md)
- [The epoch-greedy algorithm](epoch-greedy-algorithm.md)
- [Exploitation cost of an epoch](epoch-greedy-exploitation-cost.md)
- [Independent random variables](../../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Uniform distribution on a finite type](../../../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)
- [Probability measure](../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Countable subadditivity of a measure](../../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Strong Markov property (independence from the past)](../../../../../../Probability/random-walks/strong-markov-property-of-i-i-d-sequences/strong-markov-iid-indep-past.md)
- [Strong Markov property for i.i.d. sequences: the law after a stopping time](../../../../../../Probability/random-walks/strong-markov-property-of-i-i-d-sequences/strong-markov-iid-ident-distrib.md)

## Sources

- J. Langford and T. Zhang, [*The Epoch-Greedy Algorithm for Multi-armed Bandits with Side Information*](https://proceedings.neurips.cc/paper_files/paper/2007/file/4b04a686b0ad13dce35fa99fa4161c65-Paper.pdf), Advances in Neural Information Processing Systems 20 (2007), Theorem 3.1, PDF pp. 5-6, including equation (2).
