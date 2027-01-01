# Attaining the breakpoint bound as a decision problem

The input is a bitstring encoding just the list $[\pi(0),\ldots,\pi(n)]$, with no move budget. Encode each entry in binary, least significant bit first, with the empty word for zero and no redundant high bits. Concatenate the self-delimiting forms of these words in list order.

Reject any string that is not exactly such an encoding of a permutation of $\{0,\ldots,n\}$ with $n\ge 1$, $\pi(0)=0$ and $\pi(n)=n$. For a valid input let $d_b(\pi)$ count the adjacent pairs that are not consecutive in increasing order. Accept exactly when there is an integer $k\ge 0$ such that $3k=d_b(\pi)$ and SORTING BY TRANSPOSITIONS accepts the canonical encoding of the pair $(\pi,k)$.

## Depends on

- [Decision problems](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/decision-problem.md): the Boolean test on bitstrings.
- [Encoding function of a bitstring encoding](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/bit-encode.md): the list and pair encodings.
- [Self-delimiting form of a bitstring](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/delimit.md): the framing of each entry.
- [Well-formed instances of SORTING BY TRANSPOSITIONS](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/rearrangement-and-tree-distances/well-formed-8.md): the conditions on the list.
- [Breakpoints of a framed permutation](breakpoints-of-a-framed-permutation.md): the count defining the budget.
- [SORTING BY TRANSPOSITIONS as a decision problem](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/rearrangement-and-tree-distances/sorting-by-transpositions-dec.md): the test at a given budget.

## Proof depends on

None.

## Expansion

- A characterisation of this test by the minimum number of moves, including zero breakpoints and counts not divisible by three.

## Sources

- The list-only test is defined here. Its encoding conventions are those of `MathlibExt/Computability/Complexity.lean` (the list and pair instances of `BitstringEncoding`) and `MathlibExt/Computability/BinaryNatEncoding.lean` (`bitEncode_nat`), with `Computability.encodeNat` in Mathlib's `Computability/Encoding.lean`.
- For the budgeted problem: `CSLibExt/Complexity/NPComplete/SortingByTranspositionsDefs.lean`, `WellFormed`, `SortingByTranspositionsFeasible` and `sortingByTranspositionsDec`.
