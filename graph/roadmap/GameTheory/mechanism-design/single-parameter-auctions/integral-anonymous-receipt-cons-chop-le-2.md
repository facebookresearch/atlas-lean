# Feasibility after a chop at finite prices above one

Let `μ₀` and `ν₀` be probability laws
for the special buyer before and after the change. Its `n` independent companions have
laws `valueLaw (rr i)`, each `rr i` continuous and concave on
`[0, 1]` with `rr i 0 ≥ 0`; let buyer `k`'s curve be nondecreasing on `[0, a]` and linear from
`(a, rr k a)` to `(1, 0)`, `0 < a < 1`, with `rr k a - rr k 0 ≤ a (1 + b)`, `b ≥ 0`. Assume
`μ₀((-∞, p)) = p / (p + b)` and `ν₀((-∞, p)) = p / (p + (b + rr k 0))` at every price `p > 1`. If
the original instance earns at most `1` at every price `p > 1`, then so does the instance with `ν₀`
and the chopped curve `chop (rr k) a`.

## Sources

- Jin, Lu, Qi, Tang and Xiao, "Tight approximation ratio of anonymous pricing", arXiv:1811.00763v1, proof of Lemma 6, the feasibility step. Here the chord bound is a hypothesis and the conclusion covers only finite prices `p > 1`. Lemma 6 itself (a worst-case instance with `∂₊rᵢ(0) > 1 + r₀(0)` exists) is not proved here, nor that the optimal auction's revenue is unchanged, nor that a finite price attains or approaches `1`.
