# Of Carrier Iso

In a braided Cartesian category with internal ring `R`, transport an `R`-module `M` along
`e : P ≅ M.X`. Its zero is `ζ[M.X] ≫ e.inv`, addition is
`(e.hom ⊗ₘ e.hom) ≫ σ[M.X] ≫ e.inv`, negation is `e.hom ≫ AddGrpObj.neg ≫ e.inv`, and
scalar action is `(R ◁ e.hom) ≫ γ[R,M.X] ≫ e.inv`. No prior group or action on `P` is required.
