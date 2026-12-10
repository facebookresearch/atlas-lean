# Polynomial-time many-one reducibility

`L` reduces to `S` when there exist a word
function `f`, a machine `M` and natural constants `C` and `d` such that `M` computes `f` on
every word `w` within `C * (|w| + 1) ^ d` steps (`ComputesWithin`) and `w ∈ L` if and only if
`f w ∈ S`.
