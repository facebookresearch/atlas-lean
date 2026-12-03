# Genealogy

The **genealogy** `G_m^{(n,N)}` of a sample of `n` particles of generation `0` at generation `m`
(Koskela, Jenkins, Johansen and Spanò 2020, Section 2): for the parent maps `A`, the partition of
the sample in which `i` and `j` share a block iff they have a common ancestor in generation `m`
(`mem_part_genealogy`). The sample is the first `n` particles of generation `0`, `Fin.castLE`, so
`G_0` is the partition into singletons (`genealogy_zero`). When the sample does not fit in the
population (`N < n`) the value is the partition into singletons by convention; limit theorems as
`N → ∞` do not see it.
