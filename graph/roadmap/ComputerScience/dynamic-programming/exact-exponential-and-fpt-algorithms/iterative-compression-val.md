# Iterative compression as a fold

For the empty-graph, closure and oracle hypotheses of
`iterativeCompression`, its option value is the fold in vertex order starting at the empty prefix
and deletion set. Each step adds the vertex to both sets and invokes the oracle only when the new
set exceeds `k`; an oracle failure stops the fold.
