# The virtual CDF integrated from `1` to `γ`

Let `r` be continuous and concave on
`[0, 1]` with `r(0) = 0` and maximizer `q`, and let `r(q) = v q`. If `∂₊r(u) ≥ 1` for `0 < u < q`,
`1 ≤ γ` and `∂₊r(u) ≤ γ` for `0 < u < 1`, then `x ↦ Pr[Φ < x]` is integrable on `(1, γ]` and
`∫₁^γ Pr[Φ < x] dx = γ - 1 + q - v q`, where `Φ` has law `virtualLaw r`. In Analysis II of the
proof of Lemma 20 of Jin, Lu, Qi, Tang and Xiao (arXiv:1811.00763, §5.5) this is
`∫₁^{γ_k} D_k(x) dx = γ_k - 1 + q_k - v_k q_k` for a buyer with monopoly price `v_k` and
quantile `q_k` and the algorithm's cutoff `γ_k`. Here `v` need only satisfy `r(q) = v q`, so it
need not be a price when `q = 0`, and `γ` need only be an upper bound, at least `1`, on the
interior right slopes.
