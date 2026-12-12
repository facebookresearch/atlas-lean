# Diff1

Exercise 10.2: `diff1` — pattern-match on `t₁`, split `t₂`. Unlike
`diff` (whose pivot comes from `t₂`, so it is always present), the pivot
`a` here comes from `t₁` and may or may not be in `t₂`: include it via
`join` when it is absent (`b = false`), exclude it via `join2` when
present (`b = true`). The exercise changes only the recursive equation of
Fig. 10.3, so both base cases stay: `diff1 Leaf t₂ = Leaf` and
`diff1 t₁ Leaf = t₁` (without the second, `diff1 t Leaf` would rebuild `t`
with `join`, which need not return `t`: red–black `join` repaints a red
root).
