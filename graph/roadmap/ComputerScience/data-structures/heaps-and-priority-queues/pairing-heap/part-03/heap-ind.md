# Heap ind

Induction on heaps: for a predicate `P : Heap α → Prop`, if
`P .empty` and, for every `x` and `hs`,
`(∀ h' ∈ hs, P h') → P (.hp x hs)`, then `P h` for every heap `h`.
