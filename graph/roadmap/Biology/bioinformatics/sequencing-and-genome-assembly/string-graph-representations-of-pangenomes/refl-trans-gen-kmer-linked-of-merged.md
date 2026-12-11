# `k`-faithfulness: merged letter positions are chained by common `k`-mers

If `0 < k` and
`G` with string paths `π` is a variation-graph representation of the strings `S` that is
`k`-faithful (`IsKFaithful (vgExtension G) π k`), then any two merged letter positions `a` and `b`
(`Merged G π a b`) are joined by a chain of `k`-linked letter positions
(`Relation.ReflTransGen (KmerLinked S k) a b`).
