# Return Count eq mul sub

For `2 ≤ k`, `1 ≤ σ`, and `1 ≤ i ≤ n`, the number of canonical diagrams of length `n`
with a return at position `i` is `Tₖ,σ(n - i) * (Tₖ,σ(i) - Tₖ,σ(i - 1))`.

The prefix ending at `i` must not be obtained from a length-`i-1` diagram by appending an
isolated vertex. The suffix is an arbitrary length-`n-i` diagram.

## Sources

- E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784, proof of Proposition 2 (the count in the numerator of equation (7.7)).
