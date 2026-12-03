# I.i.d. letters from index 1

The family `Z` carries letter `i` of the first sequence at
`Sum.inl i` and letter `j` of the second at `Sum.inr j`. The letters indexed from `1`, the family
`fun a => Z (Sum.map Nat.succ Nat.succ a)`, are measurable and independent, and each has the law
of the first letter `Z (Sum.inl 1)`. Nothing is assumed about the letters at index `0`, which no
score reads.
