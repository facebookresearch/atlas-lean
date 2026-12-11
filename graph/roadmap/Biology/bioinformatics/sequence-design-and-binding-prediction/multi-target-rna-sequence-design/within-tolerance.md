# Within tolerance

A sequence `S` is accepted for the targets `E⋆` with tolerance `ε ≥ 0` if
every feature satisfies `|F_ℓ(S) − E⋆_ℓ| ≤ ε |E⋆_ℓ|`, that is, lies between `E⋆_ℓ (1 − ε)` and
`E⋆_ℓ (1 + ε)`. The source states the window for the energies `F₁, …, F_k` of the structures;
this predicate bounds `F₀` as well.

## Sources

- S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Extension to multidimensional Boltzmann sampling" (rejection step).
