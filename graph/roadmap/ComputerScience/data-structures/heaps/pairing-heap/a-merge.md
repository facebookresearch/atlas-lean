# A merge

With `[LinearOrder α]`, for every `ho1 ho2 : Heap α`,
`(Tmerge ho1 ho2 : ℝ) + phiHeap (merge ho1 ho2) - phiHeap ho1 -
phiHeap ho2 ≤
2 * Real.logb 2 ((szHeap ho1 : ℝ) + (szHeap ho2 : ℝ) + 1)`.
(`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `A_merge`.)
