# Lemma 15, tail bound

Let finitely many functions `Dᵢ` take values in `[0, 1]`, with
`1 - Dᵢ` integrable on `(u, ∞)` and `∫_u^∞ (1 - Dᵢ) ≤ aᵢ` for some `aᵢ ≥ 0`. If
`∑ ln(1 + aᵢ) ≤ ε` and `ε ≤ 1`, then `∫_u^∞ (1 - ∏ Dᵢ) ≤ 2ε`.

## Sources

- Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing” (arXiv:1811.00763v1), Lemma 15 (§5.2; proof in Appendix E.2). In a feasible input of (P1), `Dᵢ` is buyer `i`'s virtual-value CDF and `Fᵢ` its value CDF. For `u = u* = R⁻¹(ε)`, Lemma 30 supplies the allowance `aᵢ = cᵢ(u*)`, where `cᵢ(p) = p (1 - Fᵢ(p)) / Fᵢ(p)`. The log bound is (C2) at `u*`. Here any functions and allowances satisfying the stated hypotheses suffice.
