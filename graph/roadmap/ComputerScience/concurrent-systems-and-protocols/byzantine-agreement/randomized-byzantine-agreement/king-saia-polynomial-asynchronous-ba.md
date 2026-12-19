# King–Saia asynchronous Byzantine agreement in expected polynomial time against an adaptive full-information adversary

Against a computationally unbounded adversary with full information that schedules all messages and adaptively corrupts t < 1.14 × 10⁻⁹ n processors, asynchronous binary Byzantine agreement can be reached in expected polynomial communication and computation time, by detecting biased coin flips with spectral methods.

**Theorem (King and Saia, 2016; corrected constant).** Consider $n$ processors in an asynchronous message-passing system with reliable authenticated channels, each holding an input bit. The adversary is computationally unbounded, has full information about the states of all processors, chooses the delivery order and the finite delay of every message subject only to eventual delivery of messages between honest processors, and may adaptively corrupt processors, controlling their behaviour arbitrarily, up to $t$ corrupted processors, where

$$
t < 1.14 \times 10^{-9}\, n.
$$

Byzantine agreement requires that all honest processors that decide decide the same bit, that the decision is the common input whenever all honest processors have the same input, and that all honest processors decide with probability $1$. There is a randomized algorithm that solves Byzantine agreement in this model with expected polynomial communication time and expected polynomial local computation time. The constant above is the conservative one, with strict inequality: the 2016 paper's resilience constant was found to be in error, and its authors' correction replaces it, the final step of the corrected proof showing that $t$ is strictly less than an expression that is at most $1.14 \times 10^{-9} n$, so equality $t = 1.14 \times 10^{-9} n$ (possible for integers, e.g. $n = 5 \times 10^{10}$, $t = 57$) is not covered (the correction also contains a larger intermediate constant, which this statement does not use). The paper also has a variant with exponential local computation, which is not part of this statement.

## Expansion

The algorithm runs Bracha-style rounds in which the common coin is the sum of coin flips contributed by all processors. Coin flips are written to a blackboard, a matrix whose rows belong to processors, implemented with reliable broadcast; because of asynchrony, a round's blackboard is fixed once rows from $n - t$ processors are complete, so the adversary can stop up to $t$ honest rows early in addition to choosing the rows of corrupted processors after seeing others. Hence the honest contributions are not a fixed-length independent matrix, and the analysis must account for the adversary's choice of which honest rows to cut. When the adversary repeatedly biases the coin, the sums of the corrupted rows deviate in a direction that appears as a large eigenvalue of a matrix built from the blackboards of the failed rounds; a spectral test then identifies processors with large components in the corresponding eigenvector, and honest processors blacklist them. The corrected analysis bounds the weight that honest processors can lose to such blacklisting, and this is where the resilience constant enters; the strict bound $t < 1.14 \times 10^{-9} n$ is the one obtained from the corrected inequality.

Key unstated prerequisites needed before this node is ready for formalization:

- The asynchronous full-information model with an adaptive computationally unbounded adversary and eventual delivery.
- Bracha-style rounds driven by a common coin assembled from individual coin flips, and the blackboard abstraction implemented with reliable broadcast.
- Spectral detection of correlated deviations: the top eigenvector of the matrix of coin-flip sums over failed rounds, and blacklisting.
- The corrected inequality bounding the honest weight lost to blacklisting, which determines the resilience constant.

## Depends on

None.

## Proof depends on

- [Bracha's local-coin asynchronous Byzantine agreement for n > 3t](bracha-asynchronous-byzantine-agreement.md)
- [Bracha's Byzantine reliable broadcast](../../replication-and-consistency/bracha-s-byzantine-reliable-broadcast.md)
- [Ben-Or's randomized consensus](../../consensus-and-agreement/ben-or-s-randomized-consensus.md)

## Sources

- Valerie King and Jared Saia, "Byzantine Agreement in Expected Polynomial Time", *Journal of the ACM* 63(2), 2016, Article 13, 1–21, [https://doi.org/10.1145/2837019](https://doi.org/10.1145/2837019) (primary source: model, algorithm and expected polynomial time bounds; its resilience constant is superseded by the correction below).
- Valerie King and Jared Saia, "Correction to Byzantine Agreement in Expected Polynomial Time, JACM 2016", [arXiv:1812.10169v2](https://arxiv.org/abs/1812.10169v2) (supplemental: Section 3, the corrected analysis; the final proof inequality gives $t < 1.14 \times 10^{-9} n$).
