# Event rates

For mutation probabilities `p` and cell counts `z : V → ℕ`, the death of a
trait-`v` cell has rate `max 0 (z v β(v))` and the division of a trait-`v` cell with outcomes
`(a, b)` has rate `max 0 (z v α(v) q(a) q(b))`, where `q = L.daughterProb p v`; `max 0`
replaces a negative product by `0`.

## Sources

- V. Brouard, "Genetic composition of supercritical branching populations under power law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3, Section 1 (transition rates).
