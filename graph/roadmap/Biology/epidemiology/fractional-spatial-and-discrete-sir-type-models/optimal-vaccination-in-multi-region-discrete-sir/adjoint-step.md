# One backward step of the costates

From the next costates `ζ = (ζ₁, ζ₂, ζ₃)`, the state
`x`, the vaccination fraction `v` and the force of infection `F` of region `j`, the costates are
`ζ₁' = (1 - F - d - v) ζ₁ + F ζ₂ + v ζ₃`,
`ζ₂' = αI - β_jj S / N ζ₁ + (1 + β_jj S / N - γ - d) ζ₂ + γ ζ₃` and
`ζ₃' = -αR + (1 - d) ζ₃`: the partial derivatives of the Hamiltonian in `S`, `I` and `R`.

## Sources

- O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930, Equations (9)–(11), doi:10.1007/s40435-016-0233-2.
