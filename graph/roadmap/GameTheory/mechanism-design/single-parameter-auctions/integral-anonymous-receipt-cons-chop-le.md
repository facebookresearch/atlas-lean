# The chop comparison at one finite price

Let `n + 1` independent buyers have probability
laws: a special
buyer `μ₀` and buyers `i + 1` with `valueLaw (rr i)`, each `rr i` continuous and concave on
`[0, 1]` with `rr i 0 ≥ 0`. Let buyer `k`'s curve be nondecreasing on `[0, a]` and linear from
`(a, rr k a)` to `(1, 0)`, `0 < a < 1`, with `rr k a - rr k 0 ≤ a (1 + b)` for some `b ≥ 0`. Fix
one price `p > 1` and assume, at this price only, the left CDFs `μ₀((-∞, p)) = p / (p + b)` and
`ν₀((-∞, p)) = p / (p + (b + rr k 0))` of a second special law `ν₀`. Then the instance with `ν₀`
and buyer `k`'s curve replaced by `chop (rr k) a` (its endpoint revenue `rr k 0` removed) earns at
`p` at most what the original instance earns. The endpoint revenue `rr k 0` is a revenue scale of
the new special buyer's CDF in addition to `b`, not a probability mass. Both special laws
are probability measures.

## Sources

- Jin, Lu, Qi, Tang and Xiao, "Tight approximation ratio of anonymous pricing", arXiv:1811.00763v1, proof of Lemma 6 (the feasibility step, Appendix C.1). This theorem assumes the chord bound directly. Only this receipt comparison at one finite price is proved, not that the optimal auction's revenue is unchanged by the chop.
