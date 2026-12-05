# The native sum of adjacent interval integrals

For a real normed E, measure μ on R, f:R→E, endpoints a:N→R and n:N, if f is interval-integrable on each a(k)..a(k+1), k<n, then sum_(k<n) integral_(a(k))^(a(k+1)) f dμ=integral_(a(0))^(a(n)) f dμ. No monotonicity of the endpoints is required.

## Sources

- Mathlib at fixed revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean), intervalIntegral.sum_integral_adjacent_intervals and its Ico induction proof, lines1104–1123.
