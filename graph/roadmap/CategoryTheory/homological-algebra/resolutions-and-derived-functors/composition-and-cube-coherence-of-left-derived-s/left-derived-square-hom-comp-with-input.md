# Left Derived Square Hom comp with input

Let `C,D,D′,E,E′,E″` be abelian, with projective resolutions
in `C,D,D′`. Let `U : D → C`, `U′ : D′ → D`, `U₀ : D′ → C`,
`V : E′ → E`, `V′ : E″ → E′`, `V₀ : E″ → E` be additive and
preserve homology, with `e_U : U′ ⋙ U ≅ U₀`, `e_V : V′ ⋙ V ≅ V₀`.
Let `F : C → E`, `G : D → E′`, `H : D′ → E″` be additive, with
`α : U ⋙ F → G ⋙ V`, `β : U′ ⋙ G → H ⋙ V′`. For input maps
`f : X → U(Y)`, `f′ : Y → U′(Z)`, the route is `L_nF(f)`, the derived square for `α` at `Y`,
then `V` of the composite of `L_nG(f′)` with the derived square for `β` at `Z`,
then the target identification `e_V`. This equals the derived square of their composite after
`L_nF(f ≫ U(f′) ≫ e_U,Z)`.
