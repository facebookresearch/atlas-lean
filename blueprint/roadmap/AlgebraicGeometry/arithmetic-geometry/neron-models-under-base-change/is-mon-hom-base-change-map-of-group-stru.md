# The canonical morphism of Néron models with their group laws

For a commutative group
object `A` over `Spec K` and Néron models `M` of `A` over `R`, `N` of `A ×_K K'` over `R'`, each
with a `NeronModel.GroupStructure` (for instance `NeronModel.groupStructure`, the only one up to
equality of group laws by `NeronModel.groupStructure_unique`), `baseChangeMap` is a homomorphism
from `M.model ×_R R'`, with the group law transported by pullback, to `N.model`
(Chai, *Néron models for semiabelian varieties: congruence and change of base field*, §1,
p. 715; see `NeronModel.isMonHom_baseChangeMap`).
