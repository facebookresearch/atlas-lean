# Rejection sampling

If each round draws `x` with probability `P x` (nonnegative, summing to
one) and keeps it when `A x` holds, with `P(A) > 0`, the probability that the first kept draw is
`x`, summed over the number `r` of rejected rounds before it, is `P x / P(A)` for `x ∈ A` and `0`
otherwise: the law of `P` conditioned on `A`.

## Sources

- S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Extension to multidimensional Boltzmann sampling" (rejection step).
