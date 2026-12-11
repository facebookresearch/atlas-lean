# Properties of the modified centered log-ratio transform

Let `ι` be a finite set of parts,
and for `x : ι → ℝ` let `g̃ x = (∏ j ∈ N, x j) ^ (1 / #N)` be the geometric mean of its entries
in the non-zero set `N = {j | x j ≠ 0}`, so that `mclr ε x j = log (x j / g̃ x) + ε` for
`x j ≠ 0` and `mclr ε x j = 0` for `x j = 0`.

1. For `ε = 0` the transform is the ordinary centered log-ratio transform of the non-zero
   entries alone: for a nonnegative `x` and `x j ≠ 0`, `mclr 0 x j = log (x j / g̃ x)` is the
   coordinate at `j` of `clr` applied to the positive composition `(x k)` indexed by `N`.
2. Scale invariance: for every shift `ε`, every nonnegative `x` and every `a > 0`,
   `mclr ε (a • x) = mclr ε x`, so the transform applies to counts as well as to proportions.
3. The data-driven shift: let `X i : ι → ℝ`, for `i < n`, be nonnegative samples, let `c > 0`,
   and let `z_min` be the least value of `mclr 0 (X i) j = log (X i j / g̃ (X i))` over the
   non-zero entries `X i j ≠ 0` of all the samples. With `ε = |z_min| + c`, every non-zero entry
   is mapped to a value at least `c`: `X i j ≠ 0` implies `c ≤ mclr ε (X i) j`.
4. With the same `X`, `c`, `z_min` and `ε`, the zeros, all mapped to `0`, stay strictly below
   all non-zero values, in every sample and across the samples: `X i j = 0` and `X i' k ≠ 0`
   imply `mclr ε (X i) j < mclr ε (X i') k`. So the zeros are ties at the bottom.
5. With the same `X`, `c`, `z_min` and `ε`, each sample keeps the order of its entries:
   `X i j ≤ X i k` if and only if `mclr ε (X i) j ≤ mclr ε (X i) k`.

## Sources

- G. Yoon, I. Gaynanova and C. L. Müller, "Microbial Networks in SPRING - Semi-parametric Rank-Based Correlation and Partial Correlation Estimation for Quantitative Microbiome Data", *Frontiers in Genetics* 10 (2019), 516, §2.3, for items 1 and 3 to 5.
