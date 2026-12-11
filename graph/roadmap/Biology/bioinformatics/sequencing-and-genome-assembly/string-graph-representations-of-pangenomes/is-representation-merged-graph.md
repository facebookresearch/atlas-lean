# Is Representation merged Graph

The merged variation graph of the strings `S` at `k` with its string paths represents `S`
with the variation-graph extension, provided every string is non-empty:
`IsRepresentation (mergedGraph S k) (vgExtension (mergedGraph S k)) S (mergedPaths S k)` when
`S i ≠ []` for every `i`.
