# History Matrix

A **history matrix** of a copy-number gain region reached by `K` gains, with allele states
indexed by the finite type `ι`: `copies j k = A_{jk}` is the number of copies present in stage
`k` whose point mutations end in allele state `j` in the founder cell, and every stage has a
positive column sum `s_k = ∑_j A_{jk}`. Any such matrix is admitted; the biologically realizable
ones are those of the gain orderings that reach the region's copy-number state.
