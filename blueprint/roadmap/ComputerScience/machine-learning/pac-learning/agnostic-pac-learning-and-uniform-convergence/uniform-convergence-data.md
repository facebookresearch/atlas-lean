# Uniform Convergence Data

Specifications for representative samples and uniform convergence: `isRepresentative`
holds exactly when every hypothesis has integrable loss under `D` and absolute
empirical/expected risk deviation at most `ε`; `isUniformConvergenceBound` holds exactly
when, for all `ε, δ ∈ (0, 1)`, every probability law, and every positive sample size above
the threshold, the representative event is measurable and has i.i.d. product probability at
least `1 - δ`; `hasUniformConvergence` holds exactly when such a bound exists.
