# Stability of the equilibria of the threshold-delay COVID-19 model

**Stability of the equilibria of the threshold-delay COVID-19 model** (Qesmi and Hammoumi
2021; statement numbers of arXiv:2012.05998). Let the parameters `p` be admissible
(`Params.Admissible`: `π_S, d_S, α, N > 0`, `δ, δ₁, μ, d, η ≥ 0`, and `τ ≥ 0` continuously
differentiable), let `R_c` be the control reproduction number (`Params.controlReproductionNumber`)
and `W` the slope factor (`Params.W`). Stability is that of the model's solutions with continuous
histories on `(-∞, 0]` (`Params.IsStable`, `Params.IsLocallyAsymptoticallyStable`). Then:

1. (Theorem 3) If `R_c < 1`, the disease-free equilibrium `(π_S / d_S, 0, 0)` is locally
   asymptotically stable; if `R_c > 1`, it is unstable.
2. (Theorem 5 and its proof) Every endemic equilibrium `(S, A, I)` (an equilibrium with `A > 0`)
   with `W(A) < 0` is unstable. By `Params.hasDerivAt_chi`, `W(A) < 0` means that the endemic
   equilibrium function `Params.chi` has a positive derivative at `A`. Theorem 5 states the
   instability of one of two endemic equilibria, which its proof takes to be the smaller, at which
   `χ` crosses `κ` upward; that proof uses only the sign of this derivative.
3. (Theorem 4) If `R_c = 1` and `W(y) > 0` for every `y > 0`, then there is `ε > 0` such that for
   every transmission rate `a` with `α < a < α + ε`, every endemic equilibrium of the model with
   transmission rate `a` in place of `α` is locally asymptotically stable for that model. Its
   control reproduction number is `a / α > 1` (`Params.controlReproductionNumber_withα`), and for
   `ε` small enough it has exactly one endemic equilibrium
   (`Params.existsUnique_endemic_near_threshold`).
