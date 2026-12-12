# The harmonic system (23) with the boundary conditions (52)

For `N`, `p` and a target
`(r, s)`, the function `h : ℕ → ℕ → ℝ` (with `h ℓ m` for `h^{(r,s)}_{(ℓ,m)}`) satisfies, on
`S_N = {(ℓ, m) | ℓ + m ≤ N}`:

* (23) `(ℓ + m)(1 + p) h_{(ℓ,m)}
  = ℓ h_{(ℓ+1,m)} + ℓ p h_{(ℓ-1,m)} + m h_{(ℓ,m+1)} + m p h_{(ℓ,m-1)}`
  for `ℓ, m ≥ 1` and `ℓ + m < N`;
* (52) on the axis `m = 0`, for `0 ≤ ℓ ≤ N`:
  `h^{(N,0)}_{(ℓ,0)} = 1 - h^{(0,0)}_{(ℓ,0)} = (1 - p^ℓ) / (1 - p^N)`, and
  `h^{(r,s)}_{(ℓ,0)} = 0` for `(r, s) ∉ {(0, 0), (N, 0)}`;
* (52) on the axis `ℓ = 0`, for `0 ≤ m ≤ N`:
  `h^{(0,N)}_{(0,m)} = 1 - h^{(0,0)}_{(0,m)} = (1 - p^m) / (1 - p^N)`, and
  `h^{(r,s)}_{(0,m)} = 0` for `(r, s) ∉ {(0, 0), (0, N)}`;
* (52) on the line `ℓ + m = N`, for `1 ≤ ℓ ≤ N - 1`: `h^{(r,s)}_{(ℓ,N-ℓ)} = 1` if
  `(r, s) = (ℓ, N - ℓ)` and `0` otherwise (`δ_{r,ℓ}` for the targets with `r + s = N`, and `0` for
  `(0, 0)`).

Values of `h` off `S_N` are not constrained. The source takes `N ≥ 2`, `p = p₀ ∈ [0, 1)` and
`(r, s) ∈ A`.

## Sources

- E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Proposition 2(2), eq. (23), and Appendix B, eq. (52).
