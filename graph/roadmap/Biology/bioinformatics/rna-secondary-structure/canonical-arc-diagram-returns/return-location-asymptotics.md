# Return Location Asymptotics

Return-location asymptotics for a uniform sample. For `2 ≤ k` and `1 ≤ σ`, assume
`0 < c`, `0 < α < 1`, and `Tₖ,σ(n) ~ c * n^(-μ) * α^(-n)`, where `μ = exponent k`.

Let `Pₙ(i)` be the probability of a return at one-based position `i` and let `j = n - i`.
As `i` and `j` tend to infinity componentwise, `Pₙ(i)` is asymptotic to
`c * (1 - i/n)^(-μ) * (i^(-μ) - α * (i - 1)^(-μ))`, and the ratio
`Pₙ(i + 1) / Pₙ(i)` is asymptotic to `(j / (j - 1))^μ`.

## Sources

- E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784, §4, Proposition 2 and the proof's equation (7.7). The source's display omits the prefactor `c`: the present statement normalizes the same return count by `Tₖ,σ(n)` to give the uniform probability, rather than by the sum of counts over return positions. This does not state the largest-component distribution or stack-length rescaling.
