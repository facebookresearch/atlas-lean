# Ion Flux

The molar flux of ion `i` on pathway `k`, oriented from side 1 to side 2 (eA: bath to A,
AB: A to B, eB: bath to B): `J_{i,k} = g_{i,k} / (F zᵢ) · (V₁ − V₂ − E)`, where `c₁, V₁` and
`c₂, V₂` are the ion's concentration and the potential on sides 1 and 2, the bath has
potential `0`, and `E = RT / (zᵢ F) · log (c₂ / c₁)` is the ion's Nernst potential
(`nernstPotential` with `cIn = c₁` and `cOut = c₂`), `zᵢ = ionValence i`.
