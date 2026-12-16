# Delta Phi del Min

With `[LinearOrder α]`, for every `h : Hp α`,
`phiHeap (delMin (some h)) - phiHeap (some h) ≤
2 * Real.logb 2 ((szList (hps h) : ℝ) + 1) -
((hps h).length : ℝ) + 2`.
The child list in the bound is `hps h`.
(Theorem 23.1 in T. Nipkow (ed.), *Functional Data Structures and
Algorithms*, §23.2; `Pairing_Heap_List2_Analysis.thy`, Archive of
Formal Proofs entry `Amortized Complexity`.)
