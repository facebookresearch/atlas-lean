# Log growth of constant behaviors over independent generations

Let `P` be a probability
measure on `Ω`, and let `ya t, yb t : Ω → ℝ` be the offspring numbers of the actions `a` and `b` in
generation `t`, measurable, positive almost surely, with `log (ya t)` and `log (yb t)`
square-integrable, independent over generations (`iIndepFun` of the pairs `(ya t, yb t)`), and with
the second moments of `log (ya t)` and `log (yb t)` at most one constant `C` for every `t`. Then:

* for every constant behavior `c ∈ [0, 1]` and `n₀ > 0`, almost surely the lineage size `n^c_N` is
  positive for every `N`, and `(1 / N) log n^c_N` minus the time-averaged expected log fitness
  `(1 / N) ∑_{t < N} E[log (c ya t + (1 - c) yb t)]` tends to `0`;
* if from some `N` on the time-averaged expected log fitness of `c' ∈ [0, 1]` is at least `δ > 0`
  below that of `c ∈ [0, 1]`, then almost surely `n^{c'}_N / n^c_N → 0`, for any initial sizes
  `n₀' > 0` of `c'` and `n₀ > 0` of `c`.

Derived here, not the source's: A. W. Lo and R. Zhang, "The evolutionary origin of Bayesian
heuristics and finite memory", iScience 24(8) (2021), 102853, main text, "Finite memory in
nonstationary environments", and STAR Methods, Proposition 3 and equations (23)–(28), state the
convergence of the log growth for α-mixing states whose moments are finite in each generation
(Assumptions 1–3 and 5), with no bound common to all generations; stated so, it fails: independent
generations with `x_b = 1`, and `x_a = e` with probability `1 - 1 / t²` and `e^{-t³}` with
probability `1 / t²`, satisfy those assumptions, yet the constant behavior `1` takes over while its
time-averaged expected log fitness tends to `-∞`.
