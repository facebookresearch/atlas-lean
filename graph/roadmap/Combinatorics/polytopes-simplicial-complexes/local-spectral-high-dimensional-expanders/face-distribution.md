# Induced face distribution (downward rule)

Given `probTop : Finset ℕ → ℝ`, the function on
finite sets that sends `τ ∈ facesOfCard K k` to
`(1 / C(d + 1, k)) * ∑ σ ∈ facesOfCard K (d + 1), τ ⊆ σ, probTop σ` and every other finite set to
`0`.

## Remarks

**The source's claims beyond the statement above.** Dinur and Kaufman (FOCS 2017, §3.1) start from a
pure complex of dimension `d` with any probability distribution `D_d` on `X(d)`: they draw
s_d ∈ X(d) from D_d, then obtain s_{d−1} ⊂ s_d by deleting a random element of s_d, and continue
down to a vertex `s_0`; the resulting probability of `r ∈ X(i)` is proportional to the total weight
of the top faces s ∈ X(d) containing it. Oppenheim (Definition
2.1) calls a positive weight `m` balanced when, for `−1 ≤ j < n` and `τ ∈ X^(j)`,
`∑_{σ ∈ X^(j+1), σ ⊃ τ} m(σ) = m(τ)`; such weights are unnormalized, so they are not these
probabilities.

The source's chain stops at a vertex; the definition also allows `k = 0`.
