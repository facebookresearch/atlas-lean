# An element of a valuation subring that is a root of unity of order a unit of the subring and is `1` modulo its maximal ideal is `1`

**An element of a valuation subring that is a root of unity of order a unit of the subring and
is `1` modulo its maximal ideal is `1`.** Let `L` be a field, `A` a valuation subring of `L`, and
`n` a natural number that is a unit of `A` (`(n : L) ∉ A.nonunits`). If `e : A` satisfies
`e ^ n = 1` and its residue is `1`, then `e = 1`. This is the step shared by the action of inertia
(`ValuationSubring.apply_eq_self_of_pow_eq_one_of_mem_inertiaSubgroupIn_of_not_mem_nonunits`) and of
Frobenius elements on roots of unity.
