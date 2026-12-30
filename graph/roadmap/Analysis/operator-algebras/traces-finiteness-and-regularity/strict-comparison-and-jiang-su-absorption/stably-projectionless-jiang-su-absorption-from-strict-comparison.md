# Jiang–Su absorption for stably projectionless algebras with strict comparison, as a statement

Let $A$ be a nonzero separable complex $C^*$-algebra in the small universe, not necessarily unital, with a compatible star order and no nontrivial norm-closed two-sided ideals. Its stabilization in the [finite-matrix model](strict-comparison-of-tracial-ranks.md) has no nonzero self-adjoint projections. Assume the space of positive linear norm-one tracial functionals on $A$ is nonempty and compact in the weak-* topology induced by their underlying continuous functionals. Assume every densely finite lower-semicontinuous extended trace is bounded on positive contractions, and the [finite-target-rank strict comparison condition](strict-comparison-of-tracial-ranks.md) holds. Assume that for every small-universe unital complex $C^*$-algebra $B$, there is at most one nonunital $C^*$-norm on $A\odot B$.

This is the statement that there is a complex star-algebra isomorphism from $A$ onto the [source nonunital spatial tensor product with its specified Jiang–Su limit](specified-jiang-su-limit-and-spatial-tensor.md). This means the closed tensor ideal inside the spatial product formed using the unitization of $A$, not absorption of the unitization itself. It does not compare two algebras via a trace-cone equivalence.

Castillejos, Evington, Tikuisis and White (2022) showed that "for C*-algebras as in the Toms-Winter conjecture, the combination of strict comparison and uniform property Gamma is equivalent to Jiang-Su stability", and wrote that this "sheds light on the remaining open implication in the Toms-Winter conjecture: the missing piece is uniform property Γ". Thiel (2026) claims, in a preprint, that strict comparison implies $\mathcal Z$-stability "for separable, simple, nonelementary C*-algebras with locally finite nuclear dimension". The statement here, for the stated stably projectionless algebras, has been claimed in an OpenAI preprint, "Tracial projection methods and uniform property Γ" (23 September 2026).

## Depends on

- [Strict comparison of tracial ranks in the matrix stabilization](strict-comparison-of-tracial-ranks.md).
- [Specified Jiang–Su inductive limit and spatial tensor models](specified-jiang-su-limit-and-spatial-tensor.md).

## Proof depends on

- [Single-contraction criterion for uniform property Gamma](single-contraction-criterion-for-uniform-property-gamma.md)

## Expansion


- The [single-contraction criterion](single-contraction-criterion-for-uniform-property-gamma.md) gives a local way to establish the [uniform property Gamma assertion](stably-projectionless-uniform-gamma-from-strict-comparison.md) without requiring a projection in $A$ itself. It remains to produce the contractions under the stated hypotheses and to establish, from the preprint cited below, the star-algebra isomorphism onto the specified nonunital spatial tensor product.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the theorem `OAI.OriginalJiangSu.Main.stably_projectionless_main` in [lean/OAI/Analysis/JiangSu/Main.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/JiangSu/Main.lean#L140-L158), a module of the repository's formal development outside its Comparator challenges; this page states its second conjunct.
- J. Castillejos, S. Evington, A. Tikuisis and S. White, *Uniform property Gamma*, Int. Math. Res. Not. IMRN 2022, no. 13, 9864–9908, <https://doi.org/10.1093/imrn/rnaa282>: abstract and Section 1; read in [arXiv:1912.04207v3](https://arxiv.org/abs/1912.04207v3).
- H. Thiel, *Ranks of operators and pureness of C\*-algebras*, [arXiv:2610.06761](https://arxiv.org/abs/2610.06761) (5 October 2026): abstract. The source is a preprint; no published version is listed.
- OpenAI, *Tracial projection methods and uniform property Γ* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Tracial-projection-methods-and-uniform-property-Gamma-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
