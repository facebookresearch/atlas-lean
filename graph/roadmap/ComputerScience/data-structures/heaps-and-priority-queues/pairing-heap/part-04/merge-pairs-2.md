# Merge Pairs

Combine a child list by one recursion in steps of two, for
`[LinearOrder α]`: `mergePairs [] = none`, `mergePairs [h] = some h`, and
`mergePairs (h1 :: h2 :: hs)` is `some` of the following value. Let
`h12 := link h1 h2`; the value is `h12` if `mergePairs hs = none`, and
`link h12 h` if `mergePairs hs = some h`. There is no invariant premise.

Reference: T. Nipkow (ed.), *Functional Data Structures and Algorithms*,
ACM Books, 2025, Exercise 23.1.
