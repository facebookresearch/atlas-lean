# Truncated Sample

Resolve at most `d` events down each ancestral path. The outer `none` is unresolved;
`some none` is a resolved empty sample. A zero total rate gives an infinite waiting time.
Birth replaces the lineage by two independent daughters, death removes it, and a shift
restarts it in the fresh regime. Extant tips are independently sampled with fraction `f`.
