# Order-`d` Markov chain of letters

Let `P` be a measure on `Ω`, let `X i : Ω → α`,
`i ∈ ℕ`, be random letters over a finite alphabet `α`, the text `X₁ ⋯ X_ℓ` being made of
`X 1, …, X ℓ`, let `d` and `ℓ` be natural numbers, `μ` a function on the words of length `d` and
`π_j(c, b)` numbers indexed by a position `j`, a word `c` of length `d` and a letter `b`. The
letters form an order-`d` Markov chain of length `ℓ` with starting distribution `μ` and transition
probabilities `π` when, with `P(A)` the measure of an event `A` as a real number:

* each `X i` is measurable, for every `i ∈ ℕ`, `X 0` and the letters after `X ℓ` included;
* `P(X₁ ⋯ X_d = a) = μ(a)` for every word `a` of length `d`;
* `P(X₁ ⋯ X_{i+1} = x b) = P(X₁ ⋯ Xᵢ = x) π_{i+1}(c, b)` for `d ≤ i < ℓ`, every word `x` of
  length `i` and every letter `b`, where `c` is the word of the last `d` letters of `x`;
* for `d < j ≤ ℓ` and every context `c`, the numbers `π_j(c, b)` are nonnegative with sum `1`
  over the letters `b`.

The names "starting distribution" and "Markov chain" presume that `P` is a probability measure.

## Sources

- G. Nuel, L. Regad, J. Martin and A.-C. Camproux, Algorithms for Molecular Biology 5 (2010), 15, Methods, "Model and notations".
