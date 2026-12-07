# Bc38 Arm Cut Geometry

Arm cut geometry: there is an arm-end map `b` such that every trifurcation `x` of the box `Λ_n`
has `b x ∈ Λ_n` joined to `x` by an open path, with an infinite cluster after every trifurcation of
`Λ_n` is removed; and for every trifurcation `t` of `Λ_n` and every `s` arm-adjacent to `t`, in the
configuration with `t` removed, `b t` is connected neither to `b s` nor to `s`, while `b x` is
connected to `s` for every site `x ≠ s`. Taking `x = t` contradicts the second clause, so the
condition fails whenever such a pair exists (`bc39_armCutGeometry_false_of_armAdjacent`).
