# The matching polynomial as a sum over all edge counts

The defining sum of
`G.matchingPolynomial` may run over any range `range n` with `N / 2 < n`, where
`N = Fintype.card V`: the terms with `i > N / 2` vanish because there is no matching with
`i` edges.
