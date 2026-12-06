# Markov graphs of the Poisson Markov network

Let `V` be a finite linearly ordered set,
`θ : V → ℝ` and `Θ` a symmetric real `V × V` matrix whose weight is summable. The joint law
(`joint`) is pairwise Markov with respect to a simple graph `G` on `V` (`PairwiseMarkovMeasure`)
iff every pair of distinct nodes with `Θ s t ≠ 0` is adjacent in `G` (`markovGraph Θ ≤ G`). So
`markovGraph Θ`, whose edges are the pairs with `Θ s t ≠ 0`, is the least such graph.

## Sources

- E. Yang, P. Ravikumar, G. I. Allen and Z. Liu, "Graphical models via generalized linear models", *Advances in Neural Information Processing Systems* 25 (2012), Section 2, Eq. (9).
