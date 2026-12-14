# A nearby mutant that invades a non-singular resident cannot be invaded back

Let
`s : ℝ → ℝ → ℝ` be an invasion fitness, `s(x, y)` the per-capita growth rate of a rare mutant `y`
in a resident population `x`, that is differentiable at `(x, x)`, vanishes on the diagonal near `x`
(`s(t, t) = 0` for `t` near `x`) and has a nonzero selection gradient `∂s/∂y(x, x) ≠ 0`, so that
`x` is not a singular strategy. Then there is `δ > 0` such that `s(x, y) s(y, x) < 0` whenever
`0 < |y - x| < δ`: a nearby mutant that invades the resident cannot be invaded by it.

## Sources

- derived here. Yang, Ma and Zu, J. Math. Biol. 85 (2022) 15, as read in the open-access version (PMC9309463), Appendix B, eqs. (39)–(40), argue this way for the invasion fitnesses of a host–pathogen model.
