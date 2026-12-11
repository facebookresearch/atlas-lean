# Incentive Kernel

The **incentive-process kernel** with reproduction weights `p` on the population states with
`N` individuals. From the state `a`, with `ā = a / N`, it gives the weight `p_α(ā) ā_β` to the
state `a + i_{αβ}`, with one more individual of type `α` and one fewer of type `β`, for each pair
`α ≠ β`, and the weight `1 - ∑_{α ≠ β} p_α(ā) ā_β` to `a` itself; every other state gets `0`. If
`a` has no individual of type `β`, the count of type `β` stays `0` in `a + i_{αβ}` (counts are
truncated at `0`), and this term has weight `0`. When `N > 0`, `a` has `N` individuals and `p(ā)` is
a probability vector, these are the transition probabilities for drawing the offspring type from
`p(ā)` and independently choosing an individual uniformly to die.

## Sources

- introduced here, for the incentive process of M. Harper and D. Fryer, "Stationary stability for evolutionary dynamics in finite populations", Entropy 18 (2016) 316, https://doi.org/10.3390/e18090316; numbering of arXiv:1311.0941v3 (the version read), Section 2.1, Eq. (2), stated there for the incentive-proportionate selection probabilities of Eq. (1).
