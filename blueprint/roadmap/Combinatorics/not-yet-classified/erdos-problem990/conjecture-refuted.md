# Negation of Erdős Problem 990, as a statement

There is no constant `C > 0` such that, for every
complex polynomial `f` with nonzero constant and leading coefficients and all `0 ≤ a ≤ b ≤ 2π`, the
number `countArgsInInterval f a b` of nonzero roots of `f`, counted with multiplicity, whose
argument `normalizedArg` (taken in `[0, 2π)`) lies in the closed interval `[a, b]` differs from
`(b - a) / (2π) * natDegree f` by at most `C * √(n * log M)`, where `n = numNonZeroCoeffs f` is the
number of nonzero coefficients of `f`, not its degree, and `M = MParam f`.

This is the negation of Erdős Problem 990 in this form, with closed intervals `[a, b]`.

## Sources

- Alexeev, Putterman, Sawhney, Sellke, Valiant, Short proofs in combinatorics, probability and number theory II, Theorem 5.1, https://arxiv.org/abs/2604.06609v1; Erdos Problems #990, https://www.erdosproblems.com/990.
