# Types Relation

For `D : GlueData (Type w)`, chart points `a b : Σ i, D.U i` are related precisely
when there is `x : D.V (a.1, b.1)` with `D.f a.1 b.1 x = a.2` and
`D.f b.1 a.1 (D.t a.1 b.1 x) = b.2`.
