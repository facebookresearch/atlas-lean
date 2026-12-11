# Hoeffding's Lemma

For `f : Fin M → ℝ` with `|f i| ≤ 1` and `∑ f i = 0`:
    `∑ i, exp(t * f i) ≤ M * exp(t² / 2)`.

Proof sketch: By convexity of exp, for x ∈ [-1,1]:
      exp(t*x) ≤ (1+x)/2 * exp(t) + (1-x)/2 * exp(-t)
    Summing over i with ∑ f = 0:
      ∑ exp(t * f i) ≤ M/2 * (exp(t) + exp(-t)) = M * cosh(t) ≤ M * exp(t²/2)
