# Hp ind

Induction principle for `Hp α`: for `P : Hp α → Prop`, if
`step : ∀ (x : α) (hs : List (Hp α)), (∀ h ∈ hs, P h) → P (.mk x hs)`,
then `P h` for the given `h : Hp α`. The induction hypotheses are exactly
for the members of the child list; there is no ordering or invariant
premise.
