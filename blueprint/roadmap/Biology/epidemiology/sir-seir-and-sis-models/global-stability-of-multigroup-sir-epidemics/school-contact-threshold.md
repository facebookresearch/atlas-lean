# School-contact threshold for the dominant growth rate of a two-group SIR outbreak

Take the two-group SIR model (`sirField`), with group `1` the schooling group (index `0` in Lean),
transmission rates `β_ij` and time in units of the infectious period, and its reproduction matrix
`A = (β_ij S_i(0))` (`reproductionMatrix`). For `a₁₂, a₂₁, a₂₂ > 0` and an in-school entry `a₁₁`,
let `A(a₁₁) = !![a₁₁, a₁₂; a₂₁, a₂₂]`, let `λmax(a₁₁)` be its leading eigenvalue
`(tr + √(tr² - 4 det)) / 2` (`leadingEigenvalue`), `λmin(a₁₁) = a₁₁ + a₂₂ - λmax(a₁₁)` and
`c = √(a₁₂ a₂₁)`. Then:

* for all `β`, `S₀` and `R₀`, the right-hand side of the infected equations has, at the
  disease-free state `(S₀, 0, R₀)`, the derivative `(δS, δI, δR) ↦ (A - Id) δI`, where
  `A = reproductionMatrix β S₀`: linearized there, the infected equations are `I' = (A - Id) I`;
* `A = !![β₁₁ S_1(0), β₁₂ S_1(0); β₂₁ S_2(0), β₂₂ S_2(0)]`, and if `S_1(0) > 0`, its entries
  `a₁₁ = β₁₁ S_1(0)` and `a₂₂ = β₂₂ S_2(0)` satisfy `a₁₁ < a₂₂` iff `β₁₁ < β₁₁*` and `a₁₁ = a₂₂`
  iff `β₁₁ = β₁₁*`, where `β₁₁* = β₂₂ S_2(0) / S_1(0)`;
* for every real `a₁₁`, the eigenvalues of `A(a₁₁)` (its complex spectrum) are exactly the real
  numbers `λmin(a₁₁) < λmax(a₁₁)`, and `λmax(a₁₁) = (a₁₁ + a₂₂)/2 + √(((a₁₁ - a₂₂)/2)² + a₁₂ a₂₁)`;
  for every `I₀` there are vectors `W` and `V` with `W + V = I₀`, `A(a₁₁) W = λmax W` and
  `A(a₁₁) V = λmin V`, both components of `W` positive if `I₀ ≥ 0` and `I₀ ≠ 0`, such that
  `t ↦ e^{-t} (e^{λmax t} W + e^{λmin t} V)` solves `I' = (A(a₁₁) - Id) I` for `t ≥ 0` with
  `I(0) = I₀` (`IsLinearizedSolution`), and every such solution equals it at every `t ≥ 0`;
* `λmax` is strictly increasing and strictly convex on `ℝ`, and at every `a₁₁` it has the
  derivative `λ'max(a₁₁) = 1/2 + (a₁₁ - a₂₂) / (2 √((a₁₁ - a₂₂)² + 4 a₁₂ a₂₁))`;
* the slope `λ'max` is a sigmoid: it is strictly increasing with values in `(0, 1)`, tends to `0`
  as `a₁₁ → -∞` and to `1` as `a₁₁ → ∞`, and on `a₁₁ ≥ 0` it rises from `λ'max(0) < a₁₂ a₂₁ / a₂₂²`
  to `λ'max(2 a₂₂) > 1 - a₁₂ a₂₁ / a₂₂²`; it is point-symmetric about `a₂₂`,
  `λ'max(a₂₂ + u) + λ'max(a₂₂ - u) = 1` for every `u`; and its inflection is at `a₂₂`: it is
  strictly convex for `a₁₁ ≤ a₂₂` and strictly concave for `a₁₁ ≥ a₂₂`, and its own derivative is
  strictly largest at `a₁₁ = a₂₂`;
* for every `α` with `0 < α < a₂₂ / c`, the differences `λ'max(a₂₂ - α c) - λ'max(0)` and
  `λ'max(2 a₂₂) - λ'max(a₂₂ + α c)` are positive, and dividing
  `λ'max(a₂₂ + α c) - λ'max(a₂₂ - α c)` by either gives at least `2α / (√(4 + α²) - α)`;
* for all `b, b'` with `0 ≤ b < b'` (for instance `b` just below and `b'` just above `a₂₂`),
  every `I₀ ≥ 0` with `I₀ ≠ 0`, all solutions `J₀`, `J₁`, `J₂` of the linearized systems for
  `a₁₁ = 0`, `b` and `b'` with initial value `I₀`, and every `k > 0`, for all sufficiently large
  `t` the deviation `J₂(t) - J₀(t)` exceeds `k` times the deviation `J₁(t) - J₀(t)`, in absolute
  value in each group and in the sup norm.

## Remarks

In the published version of its source (Sci. Rep. 12 (2022) 3012), A. Gandolfi, A. Aspri, E. Beretta, K. Jamshad and M. Jiang state the representation of the infected curve with $\vec W > 0$ for the linear approximation (11)–(12) of the initial phase of an outbreak or new strain upsurge (Lemma A.1, proved in Appendix A from the Perron–Frobenius theorem). They draw the slope of the leading eigenvalue for $a_{12} = a_{21} = 0.5$ and $a_{22} = 8$ (Fig. 4), take $\alpha = 2$ in the ratio bound, "as we will assume from now on", where its right-hand side is about $4.8$, and work where $a_{22}^2$ is much larger than $a_{12}a_{21}$ (Appendix D), which they say makes the range $0 < a_{11} \le a_{22} - \alpha\sqrt{a_{12}a_{21}}$ "realistic" (after Theorem A.2). They state the comparison of deviations for $a_{11}$ raised to $a_{22} - \alpha\sqrt{a_{12}a_{21}}$ and to $a_{22} + \alpha\sqrt{a_{12}a_{21}}$ (Corollary A.3) and prove it componentwise, group by group (Appendix C); this identifies $a_{22}$ as the critical point for the effect of $a_{11}$ on the leading eigenvalue, and $\beta_{11}^* = \beta_{22} S_2(0)/S_1(0)$ as the critical point for the effect of the in-school transmission rate on the overall epidemic. They read the ratio bound as a phase transition, and conclude that closing schools starting from a reproduction number $2a_{22}$ is much more effective than starting from one around $a_{22}$ (Appendix D); with their calibrated parameters $\beta_{22}$ is close to the overall reproduction number, so that the school transmission rate is almost irrelevant at those reference values (Methods, "Parameter calibration"). They find the phase transition also under lockdown, with a different critical point, and during vaccination (Results; Methods), and read several data-driven studies of school opening as showing it (Discussion).

## Sources

- A. Gandolfi, A. Aspri, E. Beretta, K. Jamshad and M. Jiang, *A new threshold reveals the uncertainty about the effect of school opening on diffusion of Covid-19*, arXiv:2104.04136v2 (2021), Methods: the linearized system (11) with the reproduction matrix (12), Lemma A.1 (the representation, with `W > 0`), Theorem A.2 and its proof in Appendix C (the derivative of `λmax`, the positivity of its first two derivatives, and the ratio bounds), Corollary A.3 (the deviation bound, there for `b = a₂₂ - α c` and `b' = a₂₂ + α c`), and the critical value `β₁₁*`; published in Sci. Rep. 12 (2022) 3012, with the same numbering and that proof in Appendix B.
