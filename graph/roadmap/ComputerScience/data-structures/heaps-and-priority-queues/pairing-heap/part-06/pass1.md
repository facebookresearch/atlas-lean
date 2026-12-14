# Pass1

The adjacent-pair pass for a linearly ordered `α`, defined
by `pass1 [] = []`, `pass1 [h] = [h]`, and
`pass1 (h1 :: h2 :: hs) = merge h1 h2 :: pass1 hs`.
(T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `pass1`.)
