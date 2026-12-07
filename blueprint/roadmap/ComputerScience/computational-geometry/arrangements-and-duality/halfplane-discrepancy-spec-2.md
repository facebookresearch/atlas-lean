# Halfplane discrepancy with either boundary convention

For a nonempty finite sample in
the closed unit square, take the absolute difference between the Lebesgue area cut from the
square and the fraction of the sample on the closed side. Its supremum over all proper affine
halfplanes is also the supremum when one may include or omit the boundary: each open side is the
complement of an opposite closed side (`AffineHalfplane.closedSide_opposite`), and complementing
a measurable set keeps its discrepancy (`rangeDiscrepancy_compl`).
