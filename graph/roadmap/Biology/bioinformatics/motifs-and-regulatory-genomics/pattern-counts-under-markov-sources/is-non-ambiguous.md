# Non `d`-ambiguous automaton

A deterministic automaton `M` over an alphabet `α`, with
states `σ`, is non `d`-ambiguous, for a natural number `d`, when for every state `q` the set
`δ⁻ᵈ(q)` of the words `a` of length `d` that lead some state `p` to `q` (with
`M.evalFrom p a = q`) has at most one element.

## Sources

- G. Nuel, L. Regad, J. Martin and A.-C. Camproux, Algorithms for Molecular Biology 5 (2010), 15, Methods, "Overview of the Markov chain embedding" (non `d`-ambiguous automata).
