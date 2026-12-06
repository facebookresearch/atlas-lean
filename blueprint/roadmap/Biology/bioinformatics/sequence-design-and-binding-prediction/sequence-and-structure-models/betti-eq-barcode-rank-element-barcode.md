# Element-specific Betti numbers are read off the element-specific barcode

Let `X` be a
finite set of atoms with element types `element : X → E`, let `d : X → X → [0, ∞]`, let `S` be a
finite set of element types, let `r : ℕ → ℝ≥0` be strictly increasing, and let `1 ≤ i ≤ m`.
Then the `k`-th Betti number over `ℤ₂` of the Vietoris–Rips complex at scale `rᵢ` of the atoms
with element type in `S` equals the number of bars `[b, d')` of degree `k` of
`elementBarcode d element S r m k` with `b ≤ rᵢ < d'`.

## Sources

- Z. Cang, L. Mu, G.-W. Wei, PLoS Comput. Biol. 14 (2018) e1005929, Methods, "Persistent homology" and "Element specific persistent homology", with the Fundamental Lemma of Persistent Homology of H. Edelsbrunner, J. Harer, *Computational Topology: An Introduction*, AMS 2010, Chapter VII, p. 152.
