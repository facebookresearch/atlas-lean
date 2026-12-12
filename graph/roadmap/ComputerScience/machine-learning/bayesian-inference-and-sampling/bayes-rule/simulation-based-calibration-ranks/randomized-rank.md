# Randomized rank with independent uniform keys

Let $n\ge 1$ be an integer and let $S_1,\ldots,S_n$ be real random variables. Take independent keys $U_1,\ldots,U_n$, each uniform on $(0,1)$, with the key vector independent of the score vector. The **zero-based randomized rank** of coordinate $i\in\{1,\ldots,n\}$ is

$$
R_i^*=\#\{j\in\{1,\ldots,n\}: (S_j,U_j)<_{\mathrm{lex}}(S_i,U_i)\}.
$$

The [lexicographic comparison](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Prod/Lex/Basic.lean#L62 "Prod.Lex.toLex_lt_toLex") is strict: a score counts if it is smaller than $S_i$, or if it equals $S_i$ and its key is smaller than $U_i$. The coordinate itself does not count.

## Depends on

- [Cardinality of a finite set](../../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)

## Proof depends on

None; this is a definition.

## Sources

- J.-M. Dufour, [*Monte Carlo tests with nuisance parameters*](https://doi.org/10.1016/j.jeconom.2005.06.007), *Journal of Econometrics* 133 (2006), §2.2, equations (2.21)–(2.25) (one-based ranks).
- F. A. Saad et al., [*A Family of Exact Goodness-of-Fit Tests for High-Dimensional Discrete Distributions*, supplement](https://proceedings.mlr.press/v89/saad19a/saad19a-supp.pdf), AISTATS (2019), §A.1, equations (13)–(17) (zero-based convention for discrete scores).
