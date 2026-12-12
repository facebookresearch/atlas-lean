# Constant Reduction

A reduction of the function field `F` over `L` modulo the valuation ring `A` of `L`, to the
function field `Fbar` over the residue field of `A`: a valuation ring `integers` of `F` lying over
`A`, a residue map from it onto `Fbar`, and the reduction `placeDivisor P` of each place `P` of `F`,
an effective divisor of `Fbar`. Two properties are assumed as fields, not derived: a place and its
reduction have the same degree (`degree_placeDivisor`), and the reduction of the divisor of a
function with nonzero residue is the divisor of that residue (`sum_smul_placeDivisor`). The field
`exists_smul_mem` restricts the structure to reductions with the value group of `A`.
