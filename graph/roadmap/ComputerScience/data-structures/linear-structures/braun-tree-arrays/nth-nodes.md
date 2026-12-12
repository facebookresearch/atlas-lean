# Nth nodes

(11.16) `nth_nodes`. At position `i`, map `xs[i]?` to the node with
that root and children `nthOrLeaf ls i` and `nthOrLeaf rs i`. The
book/Isabelle statement uses `xs ! i` (total `nth`,
no `Inhabited` needed); the Lean statement is therefore given with `getElem?`
and `Option.map` instead of `getElem!`, so it needs neither `[Inhabited α]`
nor the `i < |xs|` hypothesis (both sides are `none` when `i ≥ |xs|`).
