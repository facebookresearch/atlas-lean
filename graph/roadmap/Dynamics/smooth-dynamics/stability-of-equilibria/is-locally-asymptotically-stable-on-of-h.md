# Derivative test for a fixed point of a real function

Let `g : ℝ → ℝ` map `S` into
itself, fix `c` and have derivative `g'` at `c` with `|g'| < 1`. Then `c` is locally
asymptotically stable for `g` relative to `S`.

Teschl's version: if `f ∈ C¹(U, U)` with `U ⊆ ℝⁿ` and every eigenvalue of the derivative of `f` at
a fixed point `p` lies inside the unit circle, then `p` is attracting; his proof bounds
`|f(x) - p| ≤ θ |x - p|`, `θ < 1`, on a ball around `p`.

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, American Mathematical Society, read in the author's preliminary version (preface dated April 2012), numbering as there: §10.2, Theorem 10.1. Here the map is real, `g` is differentiable only at `c`, the initial states are those of `S`, and the contraction `|g y - c| ≤ ((1 + |g'|)/2) |y - c|` near `c` gives Lyapunov stability as well as attraction.
