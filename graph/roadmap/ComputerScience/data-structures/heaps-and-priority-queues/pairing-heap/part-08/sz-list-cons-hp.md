# Sz List cons hp

For every `h : Hp α` and `hs : List (Hp α)`,
`szList (h :: hs) = szHp h + szList hs` in `ℕ`.
(`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `sz_hps_Cons`.)
