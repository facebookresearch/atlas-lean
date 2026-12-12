# The accessible score problem is NP-hard

**The problem.** A two-letter position weight matrix of length $m$ is a list of $m$ columns, each a pair of nonnegative integers: the coefficient of the first letter and the coefficient of the second ([two-letter matrix](two-letter-matrix.md)). The [score](../position-weight-matrices/score.md) of a word $w$ of length $m$ over the two letters is $\sum_{i=1}^{m} M(i, w_i)$, and a target $t$ is [accessible](accessible.md) for the matrix when some word of its width scores exactly $t$.

ACCESSIBLE SCORE is a decision problem on bit strings. An instance is the [binary encoding](encode-nat-table.md) of such a matrix together with a nonnegative integer target: one outer frame holding the target and the first row, each number in its own canonical binary frame, followed by the framed entries of the second row in the same order. The problem [accepts](nat-accessible-dec.md) a bit string exactly when the string [decodes](decode-nat-table.md) to a matrix and a target for which the target is accessible; a string that does not decode — unequal row widths, a noncanonical number, a missing target or a broken frame — is rejected.

**Theorem.** ACCESSIBLE SCORE is NP-hard under polynomial-time many-one reductions: every language in NP reduces to it by a polynomial-time computable map on bit strings.

## Remarks

The source's claims beyond the statement above.

> Instance: a finite alphabet Σ, a matrix M of length m whose coefficients are natural numbers, a natural number t
> Question: does there exist a string u of Σ^m such that Score(u, M) = t?
> **Theorem 1** ACCESSIBLE SCORE is NP-hard.

(H. Touzet and J.-S. Varré, "Complexity of the P-value problem".) The source poses the problem over an arbitrary finite alphabet; the statement above is its two-letter case, with the instances encoded in binary, and the two-letter case is what the source's own reduction produces (Lemma 1, same section).

> We show here that neither of them admits a polynomial algorithm, unless P = NP.

(Same section, of the score-to-P-value problem and the P-value-to-threshold problem.) That consequence is stated by [neither P-value problem has a polynomial-time algorithm](p-value-threshold-not-poly-time.md).

> In both cases, the time complexity is proportional to the product of the length of the matrix and the number of possible different scores.

> Theoretically, it can be as high as |Σ|^m.

(Both from "Background", of the generating-function and dynamic-programming algorithms for the P-value, and of the number of different scores of a matrix with real coefficients.)

## Sources

- H. Touzet and J.-S. Varré, "Efficient and accurate P-value computation for Position Weight Matrices", Algorithms for Molecular Biology 2 (2007) 15. <https://doi.org/10.1186/1748-7188-2-15>, PMCID PMC2238751. Theorem 1 and Lemma 1.
