# Typing System

A bidirectional typing system: a checking relation `Γ ⊢ e ⇐ B` and a synthesis relation
`Γ ⊢ e ⇒ B` on a context `Γ`, a raw term `e` and a type `B`, satisfying exactly these rules.
A variable synthesizes its context type; an ascription `(e : A)` synthesizes `A` when `e` checks
against `A`; an application `f u` synthesizes `B` when `f` synthesizes `A → B` and `u` checks
against `A`. Unit checks against the unit type; an abstraction `λ. e` checks against `A → C`
when `e` checks against `C` in the context extended by `A`; and a term checks against `B` when it
synthesizes `B`. No other judgment holds: in particular unit and abstractions never synthesize.
Contexts list the types of distinct de Bruijn variables; index zero denotes the most recently
bound variable. Extending by `A :: Γ` introduces a fresh binder and shifts outer indices,
representing named terms up to renaming of bound variables.
