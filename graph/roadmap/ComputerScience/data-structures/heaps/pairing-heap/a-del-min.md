# A del Min

With `[LinearOrder α]`, for every `ho : Heap α`,
`(TdelMin ho : ℝ) + phiHeap (delMin ho) - phiHeap ho ≤
2 * Real.logb 2 ((szHeap ho : ℝ) + 1) + 4`.
(`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `A_del_min`.)
