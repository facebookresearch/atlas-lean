# Convergence from a Volterra-type dissipation

Let `φ` be positive and strictly increasing
on `(0, ∞)`, `a > 0` and `k > 0`. Let `f, W : ℝ → ℝ` have derivatives `f'` and `W'`
within `[0, ∞)` at every `t ≥ 0`, with `f > 0`, `|f'| ≤ M`, `W ≥ 0` and
`W' ≤ -k (f - a) (1 - φ(a) / φ(f))` on `[0, ∞)`. Then `f(t) → a` and `W(t) → L` as `t → ∞`, for
some `L ≥ 0`.

The source's version: the asymptotic stability theorem, which the source attributes to Barbashin
(1970) and to La Salle and Lefschetz (1961), applied to the Lyapunov function (4.4), whose
derivative along the solutions is nonpositive, gives global asymptotic stability.

## Sources

- A. Korobeinikov and P. K. Maini, Math. Med. Biol. 22 (2005) 113–128 (the published version, read in the Oxford Research Archive's open copy): proof of Theorem 4.1, pp. 123–126, with the asymptotic stability theorem and its attribution on p. 124; this convergence step, for any `φ` positive and strictly increasing on `(0, ∞)`, is derived here, from `MathlibExt.Analysis.ODE.BarrierDissipation.tendsto_zero_of_dissipation`.
