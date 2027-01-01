# Higher coupled values earn at least as much

Let `X` and `Y` be value profiles on a
common measure space `(Ω, μ)` with `X ω ≤ Y ω` coordinatewise for `μ`-almost every `ω`, and let
`0 ≤ p` be a common price. If both receipts `ω ↦ anonymousReceipt p (X ω)` and
`ω ↦ anonymousReceipt p (Y ω)` are integrable, the integral of the first is at most the
integral of the second. Neither profile needs independent coordinates. The integrability
hypotheses are stated because `μ` is an arbitrary measure; on a finite measure they hold if the
two sale events are measurable (in particular, for finitely many bidders with measurable bids),
since the receipts are bounded.

## Remarks

In general, if $(\alpha, \mu)$ is a measure space, $f, g \colon \alpha \to E$ are integrable functions into an ordered real normed space with closed positive cone (with the Bochner integral taken to be zero when $E$ is incomplete), and $f(x) \le g(x)$ for $\mu$-almost every $x$, then $\int f \, d\mu \le \int g \, d\mu$.

## Sources

- Mathlib, [`MeasureTheory.integral_mono_ae`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L673 "MeasureTheory.integral_mono_ae"), for the remark.
