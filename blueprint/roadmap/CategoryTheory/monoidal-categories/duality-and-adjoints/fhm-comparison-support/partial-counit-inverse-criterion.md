# The partial-counit criterion for the comparison inverse

In F01/F02, fix X∈C and a morphism ξ_X:FL#X→X. For Y∈D let ξ_{FY}:FL#FY≅FY⊗FLd→FY be id⊗(ε_{1_C}∘F b⁻¹). Assume ξ_X∘F L#(ε_X)=ε_X∘ξ_{FRX} and L#(ξ_X)∘τ_{L#X}=id_{L#X}. Then ω_X is invertible, with inverse the F⊣R adjunct ψ_X:L#X→RX of ξ_X.

## Proof sketch

The partial-naturality equation and ξ_{FY}Fτ_Y=id imply ξ_XFω_X=ε_X. Taking adjuncts gives ψ_Xω_X=id. Naturality of τ and ω, the triangular identity for F⊣R, and the adjunct equation ε_XFψ_X=ξ_X show ω_Xψ_X=L#ξ_X τ_{L#X}=id. FHM's diagram(6.14) is the equivalent form of the second assumed equation used in the geometric application.

## Depends on

- [The closed-monoidal Wirthmuller comparison data](wirthmuller-context-data.md)
- [The canonical shifted-adjunction comparison map](wirthmuller-adjunction-comparison-map.md)

## Proof depends on

- [adjunction](../../../adjunctions-and-kan-extensions/adjunction.md)

## Sources

- H. Fausk, P. Hu and J. P. May, Isomorphisms between left and right adjoints, Theory and Applications of Categories 11, no. 4 (2003), 107–131, revised 21 May 2003 — [checked source](https://tac.mta.ca/tac/volumes/11/4/11-04.pdf), Proposition6.3, pp.122–123, formulas(6.12)–(6.14) and full proof.
