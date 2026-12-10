# In Tree

The truncated (`imm = false`) or immunised (`imm = true`) Galton–Watson tree with
offspring counts `ξ` and threshold `T`: `v` is a vertex when every strict ancestor has at
most `T` offspring and each child index is in range; under immunisation `v` itself must
also have at most `T` offspring (vertices with more are removed with their descendants),
while under truncation such vertices stay but have no children. The root `[]` is always a
vertex under truncation.
