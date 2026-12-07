# Align Prob

The joint weight of an alignment `A` and the sequences it aligns: the weight of `A` read by
`toAutomaton` from the beginning, that is, the product over the columns of `A` of the path
weight of the column's state (`start` for the first column, `trans` from the previous column's
state otherwise) and of the column's emission weight `emit`.
