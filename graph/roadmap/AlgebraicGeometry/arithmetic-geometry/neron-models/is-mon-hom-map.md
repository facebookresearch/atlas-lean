# The extension of a homomorphism to Néron models is a homomorphism

Let `M` and `N` be
Néron models over `R` of group objects `A` and `B` over `Spec K`, and let `gM`, `gN` be group
object structures on `M.model` and `N.model` for which `M.genericIso` and `N.genericIso` are
homomorphisms (for instance `NeronModel.grpObj`, by `NeronModel.isMonHom_genericIso_grpObj`).
For every homomorphism `u : A ⟶ B` of group objects, its extension `M.map N u` given by the Néron
mapping property is a homomorphism of group objects. This specializes
`NeronModel.isMonHom_of_isMonHom_map`.

This is the statement that the extension `u : 𝒜 → ℬ` of an isogeny `u_K` to Néron models is a
morphism of group schemes, Raynaud, *Hauteurs et isogénies*, §1.1, p. 201; here `R` is any domain
with fraction field `K`, the Néron models are locally of finite type (`NeronModel`), and `u` is
any homomorphism of group objects.
