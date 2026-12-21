# A insert

With `[LinearOrder α]`, for every `x : α` and `ho : Heap α`,
`(Tinsert x ho : ℝ) + phiHeap (insert x ho) - phiHeap ho ≤
Real.logb 2 ((szHeap ho : ℝ) + 1)`.
(`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `A_insert`.)
