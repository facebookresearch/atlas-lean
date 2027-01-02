# Uniform property Gamma for unital algebras with strict comparison, as a statement

Let $A$ be a nonzero, separable, unital complex $C^*$-algebra in the small universe, with a compatible star order. Suppose it has no nontrivial norm-closed two-sided ideals, is infinite-dimensional over $\mathbb C$, and is nuclear in the sense that for every small-universe unital complex $C^*$-algebra $B$, there is at most one $C^*$-norm on $A\odot B$. Assume the [strict comparison condition on the stabilization](strict-comparison-of-tracial-ranks.md) for the unital model.

This is the statement that, if its tracial state space is nonempty, then for each specified free ultrafilter $\omega$ on $\mathbb N$, $A$ has the [uniform trace-splitting property](uniform-tracial-quotient-and-trace-splitting.md) in its uniform tracial ultrapower. In particular it splits into $m$ projections for **every** positive integer $m$ and the identities are tested on each constant image from $A$ against every trace coming from a sequence of tracial states. This clause is conditional on having a tracial state; the accompanying absorption clause is not.

Castillejos, Evington, Tikuisis and White (2022) showed that "for C*-algebras as in the Toms-Winter conjecture, the combination of strict comparison and uniform property Gamma is equivalent to Jiang-Su stability", and wrote that this "sheds light on the remaining open implication in the Toms-Winter conjecture: the missing piece is uniform property Γ". Thiel (2026) claims, in a preprint, that strict comparison implies $\mathcal Z$-stability "for separable, simple, nonelementary C*-algebras with locally finite nuclear dimension". A proof for simple, separable, unital, infinite-dimensional nuclear algebras has been claimed in an OpenAI preprint, "Tracial projection methods and uniform property Γ" (23 September 2026).

## Depends on

- [Strict comparison of tracial ranks in the matrix stabilization](strict-comparison-of-tracial-ranks.md).
- [Uniform tracial quotient and all-order trace splitting](uniform-tracial-quotient-and-trace-splitting.md).

## Proof depends on

- [Finite-set criteria for uniform property Gamma](finite-set-criteria-for-uniform-gamma.md).
- [Single-projection criterion for uniform property Gamma](single-projection-criterion-for-uniform-gamma.md).

## Expansion


The [finite-set criteria](finite-set-criteria-for-uniform-gamma.md) identify the uniform trace estimates on orthogonal positive contractions that are equivalent to all-order splitting in the quotient. The [single-projection criterion](single-projection-criterion-for-uniform-gamma.md) gives a second route: one nontrivial scalar split on constant elements against every limit trace suffices, by reindexing and iteration. It remains to derive either form of splitting data from strict comparison under the stated hypotheses.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the theorem `OAI.OriginalJiangSu.Main.unital_main` in [lean/OAI/Analysis/JiangSu/Main.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/JiangSu/Main.lean#L107-L115), a module of the repository's formal development outside its Comparator challenges; this page states its second conjunct.
- J. Castillejos, S. Evington, A. Tikuisis and S. White, *Uniform property Gamma*, Int. Math. Res. Not. IMRN 2022, no. 13, 9864–9908, <https://doi.org/10.1093/imrn/rnaa282>: abstract and Section 1; read in [arXiv:1912.04207v3](https://arxiv.org/abs/1912.04207v3).
- H. Thiel, *Ranks of operators and pureness of C\*-algebras*, [arXiv:2610.06761](https://arxiv.org/abs/2610.06761) (5 October 2026): abstract. The source is a preprint; no published version is listed.
- OpenAI, *Tracial projection methods and uniform property Γ* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Tracial-projection-methods-and-uniform-property-Gamma-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
