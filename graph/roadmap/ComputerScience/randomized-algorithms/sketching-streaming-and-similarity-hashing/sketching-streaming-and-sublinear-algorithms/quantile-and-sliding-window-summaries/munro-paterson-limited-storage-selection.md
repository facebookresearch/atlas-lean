# Munro–Paterson: selection with limited storage

Munro and Paterson determined the storage needed to select the element of a given rank from $n$ elements read in $p$ sequential passes: on the order of $n^{1/p}$, up to polylogarithmic factors, founding the study of multi-pass streaming selection.

**Theorem (Munro–Paterson, 1980).** Consider comparison-based algorithms that read a sequence of $n$ elements of a totally ordered set in $p \ge 1$ sequential passes, may store a limited number $s$ of elements in working memory, and must output the element of a given rank $k$. (a) For every fixed $p \ge 1$ and all $n \ge 2$, selection of any rank is possible in $p$ passes with $s = O\bigl(n^{1/p} \log^{2 - 2/p} n\bigr)$ stored elements. (b) Every such algorithm that selects the median in $p$ passes must store $s = \Omega(n^{1/p})$ elements in the worst case. Consequently, the storage needed for $p$-pass selection is $n^{1/p}$ up to polylogarithmic factors.

## Expansion

The upper bound processes the stream in blocks, maintaining a compact summary by repeatedly merging sorted samples and keeping every other element, which yields elements whose ranks are known up to bounded error; after each pass, two such elements bracketing the target rank are chosen, and the next pass restricts attention to the elements between them, shrinking the candidate set by a factor about $n^{1/p}$ per pass. The lower bound is an adversary argument showing that with too little storage, the algorithm cannot narrow the candidates enough in each pass.

Key unstated prerequisites needed before this node is ready for formalization:

- Streaming algorithms with multiple passes and working storage.
- Comparison-based selection and median-of-medians.
- Approximate quantile summaries by recursive sampling and adversary lower bounds.

## Depends on

None.

## Proof depends on

- [Correctness of median-of-medians selection](../../../../sorting-and-searching/median-of-medians/median-of-medians-correct.md)

## Sources

- J. I. Munro and M. S. Paterson, “Selection and sorting with limited storage”, *Theoretical Computer Science* 12(3) (1980), 315–323, [doi:10.1016/0304-3975(80)90061-4](https://doi.org/10.1016/0304-3975(80)90061-4) (main theorems).
