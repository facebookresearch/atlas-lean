# Sheaf Diagram Iso

For a site `J` on `C : Type u` with `[Category.{v} C]`, a value category
`A : Type a` with `[Category.{b} A]`, `D : GlueData (Sheaf J A)` and
`[HasWeakSheafify J A]`, sheafification of the underlying presheaf gluing diagram
is naturally isomorphic to `D.diagram.multispan`. At a chart or overlap `Z`, the
hom component is `(sheafificationNatIso J A).inv.app Z` and the inverse component
is `(sheafificationNatIso J A).hom.app Z`.
