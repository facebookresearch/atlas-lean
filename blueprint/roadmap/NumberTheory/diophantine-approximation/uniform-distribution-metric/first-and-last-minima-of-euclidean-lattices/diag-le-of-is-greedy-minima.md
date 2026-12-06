# The diagonal of a Minkowski-reduced form against the successive minima

Let `Y` be a real
positive definite `g × g` matrix, reduced in the sense of Minkowski (`Matrix.IsMinkowskiReduced`),
and `v` greedy successive minima vectors of `Q(x) = ᵗx Y x` on `ℤ^g` (`Matrix.IsGreedyMinima`),
with `λ_k = Q(v_k)`. Then, for every `k : Fin g`,

$$Y_{k,k} \le (9/4)^{k-1} \lambda_k,$$

with zero-based indices and truncated subtraction, so the factor is `1` for `k = 0, 1`. In
one-based indices: `y_{11} ≤ λ_1`, `y_{22} ≤ λ_2` and `y_{kk} ≤ (9/4)^(k-2) λ_k` for `k ≥ 2`.

The constant `(9/4)^(k-1)` and the following proof are derived here; the bound is weaker than
van der Waerden's `‖v_i‖ ≤ (5/4)^(i-4) λ_i` for `i ≥ 4` (one-based, Euclidean lengths), and than
`‖b_i‖ = λ_i(L)` for `i ≤ 4` (Nguyen–Stehlé, p. 7). With `‖x‖ = √Q(x)` and `s_k = (3/2)^(k-1)`,
by strong induction on `k`, `√Y_{k,k} ≤ s_k √λ_k`: some `v_i` with `i ≤ k` has a nonzero
coordinate of index at least `k` (`Matrix.IsGreedyMinima.exists_le_le_ne_zero`), and
`λ_i ≤ λ_k`. Let `d` be the gcd of its coordinates of index at least `k`. If `d = 1`,
reducedness gives `Y_{k,k} ≤ λ_i`. Otherwise `d ≥ 2`; round the coordinates of index `j < k`
of `x = v_i / d` to integers and keep the others, which are integers with gcd `1`. The result
`ξ` is `x` plus `∑_{j<k} t_j e_j` with `|t_j| ≤ 1/2`, so
`√Y_{k,k} ≤ ‖ξ‖ ≤ √λ_k / 2 + (1/2) ∑_{j<k} s_j √λ_k ≤ s_k √λ_k`, as
`∑_{j<k} s_j = 2 (3/2)^(k-1) - 1` for `k ≥ 1`.

## Sources

- P. Q. Nguyen and D. Stehlé, *Low-dimensional lattice basis reduction revisited*, ACM Trans. Algorithms 5 (2009), Lemma 2.2.1, p. 6 (the reduction condition) and p. 7 (a reduced basis reaches the first four minima); van der Waerden's theorem as cited by M. T. Damir and L. Fukshansky, *Canonical basis twists of ideal lattices from real quadratic number fields*, Houston J. Math. (to appear), read in arXiv:1808.09007v2, §2, p. 6, display (9).
