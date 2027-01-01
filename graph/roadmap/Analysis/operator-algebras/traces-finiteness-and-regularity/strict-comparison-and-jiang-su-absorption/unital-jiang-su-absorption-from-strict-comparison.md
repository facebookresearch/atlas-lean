# Jiang–Su absorption for unital algebras with strict comparison, as a statement

Let $A$ be a nonzero, separable, unital complex $C^*$-algebra in the small universe, with a compatible star order. Suppose it has no nontrivial norm-closed two-sided ideals, is infinite-dimensional over $\mathbb C$, and is nuclear in the sense that for every small-universe unital complex $C^*$-algebra $B$, there is at most one $C^*$-norm on $A\odot B$. Assume the [strict comparison condition on the stabilization](strict-comparison-of-tracial-ranks.md) for the unital model.

This is the statement that there is a complex star-algebra isomorphism from $A$ onto the [source spatial tensor product with the specified Jiang–Su limit](specified-jiang-su-limit-and-spatial-tensor.md). No trace-state existence assumption is imposed for this absorption assertion. In particular it includes the case of an empty tracial state space; the comparison condition is still the stated implication on positive elements of the stabilization.

Castillejos, Evington, Tikuisis and White (2022) showed that "for C*-algebras as in the Toms-Winter conjecture, the combination of strict comparison and uniform property Gamma is equivalent to Jiang-Su stability", and wrote that this "sheds light on the remaining open implication in the Toms-Winter conjecture: the missing piece is uniform property Γ". Thiel (2026) claims, in a preprint, that strict comparison implies $\mathcal Z$-stability "for separable, simple, nonelementary C*-algebras with locally finite nuclear dimension". A proof for simple, separable, unital, infinite-dimensional nuclear algebras has been claimed in an OpenAI preprint, "Tracial projection methods and uniform property Γ" (23 September 2026).

## Depends on

- [Strict comparison of tracial ranks in the matrix stabilization](strict-comparison-of-tracial-ranks.md).
- [Specified Jiang–Su inductive limit and spatial tensor models](specified-jiang-su-limit-and-spatial-tensor.md).

## Expansion


- In the case with a tracial state, the [single-projection criterion for uniform property Gamma](single-fixed-fraction-projection-gives-all-order-trace-splitting.md) isolates one way to supply the extra hypothesis in the settled tracial absorption criterion. Add the arguments from the cited OpenAI preprint for the isomorphism onto the specified spatial tensor product, treating the cases with and without tracial states separately. If the tracial argument uses this criterion, identify the step that supplies its trace-scaling projection.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the theorem `OAI.OriginalJiangSu.Main.unital_main` in [lean/OAI/Analysis/JiangSu/Main.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/JiangSu/Main.lean#L107-L115), a module of the repository's formal development outside its Comparator challenges; this page states its first conjunct.
- J. Castillejos, S. Evington, A. Tikuisis and S. White, *Uniform property Gamma*, Int. Math. Res. Not. IMRN 2022, no. 13, 9864–9908, <https://doi.org/10.1093/imrn/rnaa282>: abstract and Section 1; read in [arXiv:1912.04207v3](https://arxiv.org/abs/1912.04207v3).
- H. Thiel, *Ranks of operators and pureness of C\*-algebras*, [arXiv:2610.06761](https://arxiv.org/abs/2610.06761) (5 October 2026): abstract. The source is a preprint; no published version is listed.
- OpenAI, *Tracial projection methods and uniform property Γ* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Tracial-projection-methods-and-uniform-property-Gamma-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
