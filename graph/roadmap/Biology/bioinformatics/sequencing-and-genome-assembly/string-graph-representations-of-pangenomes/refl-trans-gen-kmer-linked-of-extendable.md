# `k`-extendable vertex occurrences give chains of `k`-linked letter positions

Let `G` with
string paths `π` be a variation-graph representation of the strings `S`, let `0 < k`, and let the
path positions `o` and `o'` be `k`-extendable (`Extendable (vgExtension G) π k o o'`), where `o`
is an occurrence of the vertex `v` (`(π o.1)[o.2]? = some v`). Then for every offset
`t < |l(v)|`, the letter positions `prefixLength G (π o.1) o.2 + t` of `S o.1` and
`prefixLength G (π o'.1) o'.2 + t` of `S o'.1` are joined by a chain of `k`-linked letter
positions (`Relation.ReflTransGen (KmerLinked S k)`).
