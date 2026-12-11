# Value after lowering the potential

Let `p > 1`, `D ≥ 0`, `0 < F(p) ≤ 1`
and `0 < F'(p) ≤ 1`. Then `pricingPotential F' p = pricingPotential F p - D` if and only if
`F'(p) = p F(p) / (p exp (-D) + (p - 1) F(p) (1 - exp (-D)))`.
This is a pointwise equivalence, not an existence statement about a new distribution. In the
proof of Lemma 21 (arXiv:1811.00763, Appendix I) Jin, Lu, Qi, Tang and Xiao define the diminished
CDF `F̄_k` by lowering the potential of `F_k` by `Δ_k` on `(0, ū_k]`, and Lemma 38 uses this
closed form; here `F'` is any function with the stated value at `p`.
