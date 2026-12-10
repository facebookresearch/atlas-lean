# The new values are nondecreasing across prices

Let `S` be a set of positive prices with
`0 < F(p) ≤ 1` on `S`, let the potential `p ↦ Ψ(p, F)` be antitone on `S`, let `∆` be one number
with `∆ ≤ Ψ(p, F)` for every `p ∈ S`, and let
`F'(p) = p F(p) / (p e^{-∆} + (p - 1) F(p) (1 - e^{-∆}))` on `S`. Then `F'` is monotone on `S`.

In the normalized setting of Jin, Lu, Qi, Tang and Xiao, Lemma 5 describes a potential that is
constant on `(0, v_i]` and strictly decreasing on `[v_i, u_i]`. Here antitonicity on `S` is a
hypothesis. Algorithm 3 assigns a nonnegative decrement to the buyer; here `∆` may be negative.
The new values can then lie below the old ones while remaining nondecreasing across prices.
This is an order statement about values, not the construction of a CDF.

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Algorithm 3 (lines 4 and 8) and Eq. (3) (§5.5), rearranged as in the proof of Lemma 33 (Appendix H), with Lemma 5 (§3.3).
