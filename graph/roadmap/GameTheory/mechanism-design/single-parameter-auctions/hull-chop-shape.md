# Raising and chopping keep the Lemma 2 shape

Let `r` be concave and continuous on `[0,
1]` with `r(0) ≥ 0`, knot `a ∈ (0, 1)`, nondecreasing on `[0, a]`, and `r(q) = r(a) (1 - q) / (1
- a)` on `[a, 1]`. If `r(0) ≤ c ≤ r(a)` and `d ≤ c`, then `g = hullChop r a c d` is concave and
continuous on `[0, 1]`, `g(0) = c - d ≥ 0`, nondecreasing on `[0, a]`, and linear from `(a,
g(a))` to `(1, 0)`.

## Sources

- Jin, Lu, Qi, Tang and Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3, Case I.1, and Lemma 6. The cited construction motivates this result; the statement for the affine-majorant hull is derived here.
