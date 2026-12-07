# Transitive arc

An arc `(r, t, ℓ)` of the overlap graph of `R` (`IsSPM R r t ℓ`: reads
`r, t ∈ R` whose length-`ℓ` suffix and prefix agree, `1 ≤ ℓ < min |r| |t|`) is transitive when
another arc `(s, t, ℓ')` entering `t`, with `(s, ℓ') ≠ (r, ℓ)`, has a left extension
`lx(s, t, ℓ') = s.rdrop ℓ'` that is a suffix of the left extension `r.rdrop ℓ` of `(r, t, ℓ)`.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 2 (transitive arcs) and Section 3, Definition 2.
