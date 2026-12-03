# Convergence of the shifted p-series

For real s, the series $sum_{n≥0}(n+1)^{-s}$ is summable if and only if s>1.

## Proof sketch

Apply the shifted p-series theorem at shift 1. Its proof reduces by asymptotic equivalence to the ordinary p-series, then applies Cauchy condensation and geometric summability.

## Depends on

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/PSeries.lean), Real.summable_one_div_nat_add_rpow, lines451–461, and the ordinary p-series proof.
