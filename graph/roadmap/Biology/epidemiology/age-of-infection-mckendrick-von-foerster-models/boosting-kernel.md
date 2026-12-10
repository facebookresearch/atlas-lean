# Boosting kernel

**Boosting kernel** on `[zmin, zmax]`, read as in the module docstring: `0 ≤ p z v ≤ 1` for
`zmin ≤ v ≤ z ≤ zmax`; `(z, v) ↦ p z v` is continuous on `{zmin ≤ v ≤ z < zmax}` (the density of
the boosts below `zmax`); `v ↦ p zmax v` (the probability of a boost to `zmax`, the source's
`c_max`) is `C¹` on `[zmin, zmax]`; and `p zmax v + ∫_v^{zmax} p z v dz = 1` for
`v ∈ [zmin, zmax]`.
