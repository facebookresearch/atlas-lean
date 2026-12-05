# Typing judgment of `D_{<:}`

`Typing Γ t T` (`Γ ⊢ t : T`) and
`Subtyping Γ S U` (`Γ ⊢ S <: U`) are defined together as the least relations closed
under the following rules.

* Variables: if `Γ.lookup x` is `some A`, then `Γ ⊢ x : A` lifted to the current scope.
* Subsumption: if `Γ ⊢ t : S` and `Γ ⊢ S <: U`, then `Γ ⊢ t : U`.
* All-I: if `S :: Γ ⊢ t : U`, then `Γ ⊢ λ(x : S) t : ∀(x : S) U`.
* All-E: if `Γ ⊢ x : ∀(z : S) U` and `Γ ⊢ y : S`, then `Γ ⊢ x y : U_y`.
* Typ-I: `Γ ⊢ {A = T} : {A : T .. T}`.
* Let: if `Γ ⊢ t : S`, `0 ∉ Ty.fv U` and `S :: Γ ⊢ u : U`, then
  `Γ ⊢ let x = t in u : U` lowered to `Γ`.
