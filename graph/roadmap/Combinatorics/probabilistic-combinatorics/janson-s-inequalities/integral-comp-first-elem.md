# Expectation of a function of the least element of a random subset

Let a random subset $R$
of $\{0, \dots, n - 1\}$ contain each $i$ independently with probability $p_i \in [0, 1]$, and let
$F$ be a real function of the least element of $R$, given as `F (some i)` when the least element is
$i$ and `F none` when $R$ is empty. Then
$\mathbb{E}[F] = \sum_i p_i \prod_{j < i} (1 - p_j)\,F(\mathrm{some}\ i) +
\prod_j (1 - p_j)\,F(\mathrm{none})$.

## Sources

- derived here, from `randomSubsetLaw_real_firstElem`.
