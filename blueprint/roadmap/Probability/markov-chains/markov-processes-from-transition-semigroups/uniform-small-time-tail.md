# Uniform small-time kernel tails on a compact state space

Let `T t` be a family of
positive unital operators on `C(E, ℝ)` that converges strongly to the identity as `t → 0`.
For each `ε > 0` and `η > 0`, the representing kernels have mass at most `η` outside the
open `ε`-ball around their starting state for all sufficiently small times, uniformly in
that state. The limit uses the full neighborhood filter at zero, so it also forces
`T 0 f = f` for every `f`. No semigroup law is needed for this bound.

Use a finite cover by `ε / 4`-balls. For each center choose a continuous cutoff in `[0, 1]`
that is zero at distances at most `ε / 4` and one at distances at least `3 * ε / 4`.
The cutoff for a ball containing `x` dominates the indicator of `{y | ε ≤ dist x y}` and
vanishes at `x`. Its integral against the representing kernel equals its image under `T t`
evaluated at `x`, which is bounded above by the uniform norm of its change under `T t`.
Strong convergence controls the finitely many cutoffs simultaneously.
