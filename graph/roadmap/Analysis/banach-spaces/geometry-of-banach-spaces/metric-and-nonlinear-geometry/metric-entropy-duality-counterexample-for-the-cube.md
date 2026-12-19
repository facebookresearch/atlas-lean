# A metric-entropy duality counterexample for the cube, as a statement

This is the statement that for every $a,b\ge1$ there exist a positive integer $n$ and a compact origin-symmetric convex set $K\subset\mathbb R^n$ with nonempty interior. Put $Q=[-1,1]^n$ and $A^\circ=\{y:x\cdot y\le1\text{ for all }x\in A\}$. For sets $A,B$ let $N(A,B)$ be the least number of translates of $B$ covering $A$, with centers arbitrary in $\mathbb R^n$. Require actual finite covers of $K$ by translates of $Q$ and of $Q^\circ$ by translates of $a^{-1}K^\circ$. Then

$$b\log N(Q^\circ,a^{-1}K^\circ)<\log N(K,Q).$$

No asymptotic sequence of witnesses or limit is asserted in this endpoint.

Artstein, Milman and Szarek (2004) state as their Conjecture 2 (Duality Conjecture): "Do there exist two numerical constants $a,b\ge1$ such that for any dimension $n$, and for any two symmetric convex bodies $K$ and $T$ in $\mathbb R^n$ one has" $\log N(T^\circ,aK^\circ)\le b\log N(K,T)$, "where $A^\circ$ denotes the polar body of $A$?", and their Theorem 1 "verifies this conjecture in the case where one of the two bodies is a euclidean ball or, more generally, by affine invariance of the problem, when one of the two bodies is an ellipsoid" (Section 1). A counterexample to that conjecture, with the cube as covering body, has been claimed in an OpenAI preprint, "Counterexamples to the duality conjecture for metric entropy" (24 September 2026).

## Depends on

- [Translate covering number](../../../../Geometry/discrete-geometry/packings-and-coverings/coverings-of-bodies-and-spaces/hadwiger-covering-and-illumination-problem/translate-covers-and-covering-numbers/translate-covering-number.md)
- [Polar body](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/polar-body.md)

## Expansion


The linked definitions specify the covering number with arbitrary centers and the polar body. Add pages for the preprint's proof of the cube case: the construction of the witness body, the existence of the two required finite covers, and the estimates that yield the strict inequality.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.MetricEntropyDuality.exists_entropy_duality_counterexample_with_covers` in the challenge file [lean/ComparatorChallenges/MetricEntropyDuality.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MetricEntropyDuality.lean#L45-L53), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MetricEntropyDuality.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/329.md)
- S. Artstein, V. Milman and S. J. Szarek, *Duality of metric entropy*, Ann. of Math. (2) 159 (2004), 1313–1328, <https://doi.org/10.4007/annals.2004.159.1313>: abstract and Section 1 (Conjecture 2); read in [arXiv:math/0407236](https://arxiv.org/abs/math/0407236).
- OpenAI, *Counterexamples to the duality conjecture for metric entropy* (24 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Counterexamples-to-the-duality-conjecture-for-metric-entropy-September-24-2026/main.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
