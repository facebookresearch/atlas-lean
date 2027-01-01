# Rank distances on permutations

A ranking of a finite set $D$ of $n$ items assigns the ranks $1,\ldots,n$
bijectively, with smaller ranks first. For two such rankings $\sigma,\pi$,
Kendall's distance $K$ counts unordered pairs of distinct items in opposite
orders, as in [Kendall tau for strict orders](../../../../GameTheory/social-choice/voting-rules-and-majority-relations/voting-rules/kendall-tau.md).
For two rearrangements of the same list without duplicates, this is the
[number of inversions](../../../online-algorithms/list-update-problem/inv.md);
see also the [triangle inequality for inversions](../../../online-algorithms/list-update-problem/inv-triangle.md).
Spearman's footrule is $F(\sigma,\pi)=\sum_{i\in D}|\sigma(i)-\pi(i)|$.

The [metric laws for both distances](https://github.com/facebookresearch/atlas-lean/blob/3dd93bb2eb13b1b216ab0858c269de502623345e/MathlibExt/Combinatorics/Enumerative/RankDistances.lean#L121-L274)
and the [two Diaconis-Graham bounds](https://github.com/facebookresearch/atlas-lean/blob/3dd93bb2eb13b1b216ab0858c269de502623345e/MathlibExt/Combinatorics/Enumerative/RankDistances.lean#L775-L787)
use permutations of $0,\ldots,n-1$ with ranks starting at zero, including the
empty permutation for $n=0$. The bounds compare the unnormalized distances:

$$
K(\sigma,\pi)\le F(\sigma,\pi)\le 2K(\sigma,\pi).
$$

## Depends on

- [Kendall tau for strict orders](../../../../GameTheory/social-choice/voting-rules-and-majority-relations/voting-rules/kendall-tau.md)
- [Number of inversions between two lists](../../../online-algorithms/list-update-problem/inv.md)
- [Triangle inequality for inversions](../../../online-algorithms/list-update-problem/inv-triangle.md)

## Sources

- R. Fagin, R. Kumar and D. Sivakumar, [*Comparing Top $k$ Lists*](https://www.biz.uiowa.edu/faculty/nstreet/Fagin03.pdf), SIAM Journal on Discrete Mathematics 17(1), 2003, §2, p. 138 and (17), p. 148, which credits the bounds to Diaconis and Graham.
