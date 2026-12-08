# Breaks of a quotient filtration

Let `π : G →* Q` be a group homomorphism and let
`F : ℝ → Subgroup G` and `F' : ℝ → Subgroup Q` satisfy `π (F v) = F' v` for every `v`, as the
upper ramification groups of `G` and of a quotient `Q = G / H` do by Fontaine–Ouyang (2022
version), Proposition 1.73 (`IsDiscreteValuationRing.map_upperRamificationGroup_eq`). Then the
largest break of `F'` is the break of `F` relative to `ker π`:
`upperBreak F' ⊥ = upperBreak F (ker π)`, that is `v_{G / H} = upperBreak F H`.
