# Counting process of transformed points

For a scale `C : Ω → ℝ`, an index `α` and points
`X : ℕ → Ω → ℝ`, `pointCount C α X t ω` is the number `#{i | C ω · (X i ω)^{-α} ≤ t}` (with
`Real.rpow`); `Set.ncard` gives `0` when this set is infinite.

## Sources

- J. F. C. Kingman, *Poisson Processes*, Oxford University Press (1993), §2.3.
