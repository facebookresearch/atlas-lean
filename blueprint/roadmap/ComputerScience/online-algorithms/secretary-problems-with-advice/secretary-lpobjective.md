# LP objective of the classical secretary problem

For `x : Fin n → ℝ`, where `x i` is
the probability that the algorithm accepts the `i`-th candidate (1-based: `i.val + 1`) and
that candidate is the best so far, the win probability is `∑ i, ((i.val + 1) / n) * x i`,
since accepting a best-so-far candidate at position `i` wins with probability `i / n`.
