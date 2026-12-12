# `k`-completeness merges `k`-linked letter positions

If the string graph `G` with string
paths `π` is a variation-graph representation of the strings `S`
(`IsRepresentation G (vgExtension G) S π`) that is `k`-complete
(`IsKComplete (vgExtension G) S π k`), then any two `k`-linked letter positions `a` and `b` of `S`
(`KmerLinked S k a b`) are merged (`Merged G π a b`).
