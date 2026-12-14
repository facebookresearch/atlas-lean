# Pass1

Link nonoverlapping adjacent pairs from the front of a child list, for
`[LinearOrder α]`: `pass1 (h1 :: h2 :: hs) = link h1 h2 :: pass1 hs`, while
the catch-all case returns a list of length less than two unchanged, so
`pass1 [] = []` and `pass1 [h] = [h]`. There is no invariant premise.
