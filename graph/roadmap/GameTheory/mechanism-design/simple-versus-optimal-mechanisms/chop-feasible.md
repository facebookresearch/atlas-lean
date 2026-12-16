# Chop feasible

Let `r` be continuous and concave on `[0, 1]` with `r(0) ≥ 0`, nondecreasing on `[0, a]`
for some `0 < a < 1`, and equal to `r(a) (1 - q) / (1 - a)` on `[a, 1]`. Let `r₀ ≥ 0` and
`r(a) - r(0) ≤ a (1 + r₀)`. Then for every price `p > 1`,
`p / (p + r₀) · (1 - sellQuantile r p) ≤ p / (p + (r₀ + r(0))) · (1 - sellQuantile (chop r a) p)`:
moving `r(0)` from `r` to the equal-revenue buyer does not lower the product of the two refusal
probabilities at `p`. This is the feasibility half of the proof of Lemma 6 of Jin, Lu, Qi, Tang
and Xiao, arXiv:1811.00763 (Appendix C.1).
