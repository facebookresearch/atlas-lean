# Transition matrix of the pattern Markov chain

Let `M` be a deterministic automaton over
a finite alphabet `α`, with finitely many states and transition `δ`, let `d` be a natural number
and let `𝒬'` be the set of the states that `M` reaches from its start state on words of length at
least `d`. For weights `ρ(c, b)` indexed by a word `c` of length `d` and a letter `b`, with values
in an additive commutative monoid `R` (the real numbers, for the transition probabilities of a
Markov source), the transition matrix is the matrix `T` indexed by `𝒬' × 𝒬'` whose entry
`T(p, q)` is the sum of `ρ(c, b)` over the words `c` of length `d` that lead some state to `p` and
the letters `b` with `δ(p, b) = q`.

## Sources

- G. Nuel, L. Regad, J. Martin and A.-C. Camproux, Algorithms for Molecular Biology 5 (2010), 15, Methods, Theorem 1 (transition matrix of the embedding chain).
