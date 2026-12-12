# Constant-round non-malleable commitments from one-way functions

Goyal constructed commitment schemes with a constant number of rounds that are non-malleable in the plain model, assuming only one-way functions, settling the round complexity of non-malleable commitments from minimal assumptions.

**Theorem (Goyal, 2011).** Assume one-way functions exist. Then there is a commitment scheme with tags of length polynomial in the security parameter, using a constant number of rounds, statistically binding and computationally hiding, that is non-malleable with respect to commitment in the plain model (no setup, no common reference string): for every probabilistic polynomial-time man-in-the-middle adversary that receives a commitment to a value $v$ under tag $\mathrm{id}$ in a left execution and simultaneously gives a commitment under a tag $\widetilde{\mathrm{id}} \ne \mathrm{id}$ in a right execution, with arbitrary scheduling of the two executions, the value committed in the right execution (defined as the unique value consistent with it, by statistical binding, or a failure symbol if none) has a distribution whose joint distribution with the adversary's view is computationally indistinguishable when $v$ is replaced by any other value of the same length.

## Expansion

The construction encodes the tag into the protocol so that executions with different tags behave differently, and uses a non-black-box simulation technique together with a careful analysis of the man-in-the-middle's two executions to show that a commitment under one tag cannot be correlated with a commitment under another. Statistical binding makes the committed value of the right execution well defined, and non-malleability is proved by a reduction that extracts the right value without rewinding the left execution in a way that would break hiding. Lin and Pass independently obtained constant-round non-malleable commitments from one-way functions by a different method.

Key unstated prerequisites needed before this node is ready for formalization:

- Tag-based commitment schemes, statistical binding and computational hiding.
- Non-malleability with respect to commitment against man-in-the-middle adversaries with arbitrary scheduling.
- Non-black-box simulation and extraction techniques for constant-round protocols.

## Depends on

- [Naor's bit commitment from a pseudorandom generator](naor-bit-commitment.md)

## Proof depends on

- [Naor's bit commitment from a pseudorandom generator](naor-bit-commitment.md)

## Sources

- V. Goyal, "Constant round non-malleable protocols using one way functions", Proc. 43rd ACM STOC (2011), 695–704, [https://doi.org/10.1145/1993636.1993729](https://doi.org/10.1145/1993636.1993729) (the main theorem on constant-round non-malleable commitments from one-way functions).
