# NP-hardness of attaining the breakpoint bound

The input is a permutation $\pi$ of $\{0,\ldots,n\}$, with $n\ge 1$, $\pi(0)=0$ and $\pi(n)=n$. Let $d_b(\pi)$ count the adjacent pairs of entries that are not consecutive in increasing order. Let $d_t(\pi)$ be the fewest exchanges of consecutive blocks $[i,j)$ and $[j,k)$ with $0<i<j<k\le n$ that sort $\pi$.

It is NP-hard to decide whether

$$
d_t(\pi)=\frac{d_b(\pi)}{3}.
$$

## Depends on

- [Breakpoints of a framed permutation](breakpoints-of-a-framed-permutation.md): the breakpoint count.
- [Transposition of adjacent factors](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/rearrangement-and-tree-distances/transposition.md): the block exchange.
- [Feasible instances of SORTING BY TRANSPOSITIONS](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/rearrangement-and-tree-distances/sorting-by-transpositions-feasible.md): the feasible budgets defining the distance.
- [Attaining the breakpoint bound as a decision problem](attaining-the-breakpoint-bound-as-a-decision-problem.md): the list encoding, rejection convention and exact budget.
- [NP-hardness](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/nphard.md): the complexity property of the equality test.

## Proof depends on

- [Breakpoint lower bound on transposition distance](breakpoint-lower-bound-on-transposition-distance.md): the exact threshold.
- [Every NP problem reduces to binary-index CNF-SAT](../../../../TheoryOfComputation/np-completeness/cook-levin/np-hardness-of-binary-index-sat/sat-dec-np-hard.md): hardness of the source problem.
- [Decoding inverts bitstring encoding](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/bit-decode-bit-encode.md): the list and budget recovered by the sorting test.
- [SAT reduces to sorting at the breakpoint bound](sat-reduces-to-sorting-at-the-breakpoint-bound.md): the polynomial-time reduction to the encoded test.
- [NP-hardness transfers along reductions](../../../../TheoryOfComputation/np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md): hardness of the target problem.

## Sources

- [Laurent Bulteau, Guillaume Fertin and Irena Rusu, *Sorting by Transpositions is Difficult*, author-hosted manuscript for *SIAM Journal on Discrete Mathematics* (2012)][bulteau2012sidmaManuscript], §1.1, Definitions 1.1 and 1.4, §1.2, Definition 1.6, and §4, proof of Theorem 4.2 and Corollary 4.3.
- Earlier preprint: [Laurent Bulteau, Guillaume Fertin and Irena Rusu, *Sorting by Transpositions is Difficult*, arXiv:1011.1157v1 (2010)][bulteau2010sorting], §§1.1–1.2, Definitions 1–3 on pp. 2–3, proof of Theorem 21 on p. 34, and Corollary 22, first item, on p. 35.
- Publisher’s edition: [Laurent Bulteau, Guillaume Fertin and Irena Rusu, *Sorting by Transpositions is Difficult*, *SIAM Journal on Discrete Mathematics* 26(3) (2012)][bulteau2012sorting] (not read; unverified).

[bulteau2012sidmaManuscript]: https://pagesperso.ls2n.fr/~fertin-g/PAPERS/TRANSPOSITIONS-SIDMA2012.pdf
[bulteau2010sorting]: https://arxiv.org/abs/1011.1157v1
[bulteau2012sorting]: https://doi.org/10.1137/110851390
