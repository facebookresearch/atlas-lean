# Value laws after updating one buyer of a family with a special buyer in front

For `f :
ℝ → ℝ`, `gs : Fin n → ℝ → ℝ`, `k : Fin n` and `H : ℝ → ℝ`, the value laws of `Function.update
(Fin.cons f gs) k.succ H` are `Fin.cons (valueLaw f) (fun i => valueLaw (Function.update gs k H
i))`.
