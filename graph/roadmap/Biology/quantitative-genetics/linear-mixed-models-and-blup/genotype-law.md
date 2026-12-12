# Genotype law of an autopolyploid full-sib family

Two parents of ploidy `m` carry `2 * m`
distinctly labelled copies of a locus, `Sum.inl a` for copy `a : Fin m` of the first parent and
`Sum.inr b` for copy `b` of the second. Each parent transmits a gamete chosen uniformly among the
sets of `m / 2` of its `m` copies, independently of the other parent, and `genotypeLaw m` is the
law of the offspring genotype `s.disjSum t`, the set of the copies in the two gametes `s`
and `t`.
