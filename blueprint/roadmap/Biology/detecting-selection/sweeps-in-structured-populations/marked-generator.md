# Generator of the marked ancestral selection graph

The process `(L, M)` of
Proposition 3.1 on pairs `(ℓ, m)` of vectors in `ℕ^d`, with migration kernel `a`, jumps from
`(ℓ, m)` to `(ℓ + e_i, m + e_i)` at rate `α m_i`, to `(ℓ + e_i, m)` at rate `α (ℓ_i - m_i)`, to
`(ℓ - e_i, m - e_i)` at rate `C(m_i, 2) / ρ_i`, to `(ℓ - e_i, m)` at rate
`(ℓ_i - m_i) m_i / ρ_i + C(ℓ_i - m_i, 2) / ρ_i`, to `(ℓ - e_i + e_j, m - e_i + e_j)` at rate
`μ a(i, j) m_i` and to `(ℓ - e_i + e_j, m)` at rate `μ a(i, j) (ℓ_i - m_i)`; `markedGenerator`
is the corresponding generator, with truncated subtraction in `ℕ` and `ℕ^d` and migration sums
over all `j`.

## Sources

- Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769, Proposition 3.1.
