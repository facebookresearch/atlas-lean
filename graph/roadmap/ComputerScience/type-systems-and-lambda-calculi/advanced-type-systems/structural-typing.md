# F-sub typing has the structural properties

CSLib's F-sub typing judgment satisfies
`TypeSafety.StructuralTyping` when binding adds a term variable `x` of type `σ` at the head of the
context, instantiation is the substitution `t[x := s]`, a context `Γ` extends to every
well-formed context `Θ ++ Γ`, and weakening leaves terms unchanged.
