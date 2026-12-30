# SAT reduces to sorting at the breakpoint bound

There is a polynomial-time many-one reduction from binary-index CNF-SAT to the decision problem of attaining the breakpoint bound with the following restriction on its range.

For every bitstring $x$, even one that encodes no formula, the output is the canonical list encoding of a permutation $\pi$ of $\{0,\ldots,n\}$ fixing both endpoints. Here $n$ is a positive multiple of three and all $n$ adjacent pairs are breakpoints. The test accepts this output if and only if $x$ encodes a satisfiable formula. The polynomial time bound is in the bit length of $x$ and includes writing the output.

## Depends on

- [SAT as a decision problem](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/sat-dec.md): the input language.
- [Attaining the breakpoint bound as a decision problem](attaining-the-breakpoint-bound-as-a-decision-problem.md): the output language and encoding.
- [Breakpoints of a framed permutation](breakpoints-of-a-framed-permutation.md): the restriction on the output.
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md): correctness on all strings and the time bound.

## Proof depends on

- [SAT reduces to Karp's HITTING SET](../../../../TheoryOfComputation/np-completeness/set-systems-and-location/covering-packing-and-exact-cover-of-set-systems/exact-hitting-set/sat-dec-poly-many-one-red-exact-hitting.md): the reduction to exact hitting set.
- [SAT reduces to SORTING BY TRANSPOSITIONS](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/rearrangement-and-tree-distances/sat-dec-poly-many-one-red-sorting-by-tra.md): the construction for the budgeted problem.
- [Breakpoints under one block transposition](breakpoints-under-one-block-transposition.md): the limit on the change in the breakpoint count.
- [Decoding inverts bitstring encoding](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/bit-decode-bit-encode.md): recovery of the encoded instances.
- [Polynomial-time functions are closed under composition](../../../../TheoryOfComputation/turing-machines/multi-tape-and-multi-stack/composition-of-multi-stack-machines/comp-2.md): the time bound for the composite map.

## Expansion

- The breakpoint count and budget of every well-formed ranked output of the exact hitting set construction.
- A polynomial-time map to the restricted range that preserves both answers, including rejection of malformed instances.

## Sources

- The restriction on every output is derived here. The budgeted construction is in `CSLibExt/Complexity/NPComplete/SortingByTranspositionsHardness.lean`, `ranked`, `initial_gaps`, `matrix_iff`, `rawOutput` and the proof of `satDec_polyManyOneRed_sortingByTranspositions`.
- For the underlying NP-hardness result: Bulteau, Fertin and Rusu (2012).
