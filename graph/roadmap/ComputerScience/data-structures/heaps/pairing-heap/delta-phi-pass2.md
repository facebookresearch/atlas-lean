# Delta Phi pass2

With `[LinearOrder α]`, for `hs : List (Hp α)` satisfying
`hs ≠ []`,
`phiHeap (pass2 hs) - phiList hs ≤ Real.logb 2 (szList hs : ℝ)`.
(Lemma 23.3 in T. Nipkow (ed.), *Functional Data Structures and
Algorithms*, §23.2; `Pairing_Heap_List2_Analysis.thy`, Archive of
Formal Proofs entry `Amortized Complexity`, `ΔΦ_pass2`.)
