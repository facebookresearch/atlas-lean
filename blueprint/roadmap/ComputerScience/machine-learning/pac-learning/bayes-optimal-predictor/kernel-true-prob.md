# Kernel True Prob

The conditional true-label probability at `x` from a Markov label kernel:
the kernel mass of `{true}`, as a point of the unit interval. A chosen
conditional version gives a version of the conditional true-label probability:
for the regular conditional probability `D.condKernel` of a joint law `D`,
this is `P[y = 1 | x]`. If the kernel value at a point is a point mass at
`false` or at `true`, the value there is `0` or `1`. For a joint law with
deterministic labels, the endpoint assertion for an arbitrary disintegration
holds almost everywhere for the first marginal.
