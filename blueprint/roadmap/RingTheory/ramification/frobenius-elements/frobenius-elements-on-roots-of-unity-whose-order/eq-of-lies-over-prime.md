# A valuation subring lies over at most one rational prime

Let `L` be a field, `A` a
valuation subring of `L`, and `p` and `q` primes such that `A` lies over both
(`A.LiesOverPrime p` and `A.LiesOverPrime q`: `(p : L)` and `(q : L)` are nonunits of `A`). Then
`p = q`: the residue field of `A` has characteristic `p` and characteristic `q`
(`ValuationSubring.charP_residueField_of_liesOverPrime`).
