# Phi List cons hp

For every `h : Hp α` and `hs : List (Hp α)`,
`phiList (h :: hs) = phiList (hps h) + phiList hs +
Real.logb 2 ((szList (hps h) : ℝ) + (szList hs : ℝ) + 1)`.
(Proved here as an active Lean theorem; `Φ_Cons` is commented out in
`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`.)
