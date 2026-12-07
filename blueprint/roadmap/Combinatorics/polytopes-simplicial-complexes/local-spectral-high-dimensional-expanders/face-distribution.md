# Induced face distribution (downward rule)

Given `probTop : Finset ℕ → ℝ`, the function on
finite sets that sends `τ ∈ facesOfCard K k` to
`(1 / C(d + 1, k)) * ∑ σ ∈ facesOfCard K (d + 1), τ ⊆ σ, probTop σ` and every other finite set to
`0`.

## Remarks

**The source's claims beyond the statement above.** Dinur and Kaufman (FOCS 2017, §3.1) start from a
pure complex of dimension `d` and "an arbitrary probability distribution" `D_d` on `X(d)`, choose
"s_d ∈ X(d) according to the distribution D_d, and then s_{d−1} ⊂ s_d by removing a random element
from s_d", inductively down to a vertex `s_0`, and note that the probability of `r ∈ X(i)` "is
directly proportional to the weight of top faces s ∈ X(d) that contain it". Oppenheim (Definition
2.1) calls a positive weight `m` balanced when, for `−1 ≤ j < n` and `τ ∈ X^(j)`,
`∑_{σ ∈ X^(j+1), σ ⊃ τ} m(σ) = m(τ)`; such weights are unnormalized, so they are not these
probabilities.

The source's chain stops at a vertex; the definition also allows `k = 0`.
