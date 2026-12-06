# Element-specific Vietoris–Rips barcode

For a finite set of atoms `X` with element types
`element : X → E`, a dissimilarity `d : X → X → [0, ∞]`, a finite set `S` of element types,
scales `r : ℕ → ℝ≥0`, a last index `m` and a dimension `k`, the barcode
`barcode (ripsFiltration d_S r) (fun i => rᵢ) m k` of the Vietoris–Rips filtration of the atoms
`x` with `element x ∈ S`, where `d_S` is `d` restricted to those atoms.

## Sources

- Z. Cang, L. Mu, G.-W. Wei, *Representability of algebraic topology for biomolecules in machine learning based scoring and virtual screening*, PLoS Comput. Biol. 14 (2018) e1005929, Methods, "Element specific persistent homology" and "Simplicial complexes and filtration".
