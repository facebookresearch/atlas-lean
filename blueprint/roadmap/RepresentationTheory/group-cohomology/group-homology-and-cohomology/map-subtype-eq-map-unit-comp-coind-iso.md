# Map subtype eq map unit comp coind Iso

Restriction through Shapiro's lemma: for a subgroup `H ≤ G` and a `G`-representation `A`,
the restriction `Hⁿ(G, A) ⟶ Hⁿ(H, Res_H A)` (`groupCohomology.map H.subtype (𝟙 _) n`) is the map
induced by the unit `A ⟶ Coind_H^G(Res_H A)`, `a ↦ (g ↦ g a)`, of `Res_H ⊣ Coind_H^G`,
followed by Shapiro's isomorphism `groupCohomology.coindIso (Res_H A) n`. Holds for every
`n` and every subgroup `H`.
