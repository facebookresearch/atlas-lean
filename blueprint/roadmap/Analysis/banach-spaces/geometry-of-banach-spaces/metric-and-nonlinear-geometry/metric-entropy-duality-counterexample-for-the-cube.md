# A metric-entropy duality counterexample for the cube, as a statement

This is the statement that for every $a,b\ge1$ there exist a positive integer $n$ and a compact origin-symmetric convex set $K\subset\mathbb R^n$ with nonempty interior. Put $Q=[-1,1]^n$ and $A^\circ=\{y:x\cdot y\le1\text{ for all }x\in A\}$. For sets $A,B$ let $N(A,B)$ be the least number of translates of $B$ covering $A$, with centers arbitrary in $\mathbb R^n$. Require actual finite covers of $K$ by translates of $Q$ and of $Q^\circ$ by translates of $a^{-1}K^\circ$. Then

$$b\log N(Q^\circ,a^{-1}K^\circ)<\log N(K,Q).$$

No asymptotic sequence of witnesses or limit is asserted in this endpoint.

Artstein, Milman and Szarek (2004) verified "the duality conjecture for entropy numbers of linear operators, posed by Pietsch in 1972, in the central case when either the domain or the range of the operator is a Hilbert space". A counterexample to the general dimension-free conjecture, with the cube as covering body, has been claimed in an OpenAI preprint, "Counterexamples to the duality conjecture for metric entropy" (24 September 2026).

## Expansion

- Add pages, each with its source (the challenge file and the OpenAI preprint cited below), for the definitions this statement uses and for the intermediate results of the preprint's proof.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.MetricEntropyDuality.exists_entropy_duality_counterexample_with_covers` in the challenge file [lean/ComparatorChallenges/MetricEntropyDuality.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MetricEntropyDuality.lean#L45-L53), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MetricEntropyDuality.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- S. Artstein, V. Milman and S. J. Szarek, *Duality of metric entropy*, Ann. of Math. (2) 159 (2004), 1313–1328, <https://doi.org/10.4007/annals.2004.159.1313>: abstract; read in [arXiv:math/0407236](https://arxiv.org/abs/math/0407236).
- OpenAI, *Counterexamples to the duality conjecture for metric entropy* (24 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Counterexamples-to-the-duality-conjecture-for-metric-entropy-September-24-2026/main.pdf). The source is a preprint; no published version is listed.
