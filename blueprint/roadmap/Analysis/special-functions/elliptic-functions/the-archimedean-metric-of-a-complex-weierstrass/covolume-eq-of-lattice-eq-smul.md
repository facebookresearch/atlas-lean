# Covolume of homothetic lattices

Let `L`, `L'` be period pairs whose lattices satisfy
`Λ' = cΛ` with `c ≠ 0`. Then `covol(L') = ‖c‖² covol(L)`: `Λ'` is the lattice of the scaled pair
`(cω₁, cω₂)` (`PeriodPair.lattice_scale`), whose covolume is `‖c‖² |Im(conj ω₁ · ω₂)|` by the
closed form `PeriodPair.covolume_eq`.
