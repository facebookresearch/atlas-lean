# Delta Phi pass1

With `[LinearOrder α]`, for every `hs : List (Hp α)`,
`phiList (pass1 hs) - phiList hs ≤
2 * Real.logb 2 ((szList hs : ℝ) + 1) - (hs.length : ℝ) + 2`.
(Lemma 23.2 in T. Nipkow (ed.), *Functional Data Structures and
Algorithms*, §23.2; `Pairing_Heap_List2_Analysis.thy`, Archive of
Formal Proofs entry `Amortized Complexity`, `ΔΦ_pass1`.)
