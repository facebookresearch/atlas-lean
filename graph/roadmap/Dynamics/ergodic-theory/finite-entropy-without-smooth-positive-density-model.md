# A finite-entropy system with no smooth positive-density model, as a statement

Let $X$ be a measurable space, $\mu$ a probability measure and $T:X\to X$ a bimeasurable bijection. For each measurable $P:X\to\{0,\dots,q\}$, for every $q\ge0$, define $p_w=\mu\{x:P(T^j x)=w_j\text{ for }0\le j<n\}$ for length-$n$ words. Say that $T$ has finite entropy if every such partition has a real limit of $-\sum_w p_w\log_2(p_w)/n$ as $n\to\infty$, with $0\log_2 0=0$, and one finite real number bounds all those limits.

A smooth positive-density model of $T$ is a compact Hausdorff second-countable smooth manifold, either of any finite dimension without boundary (including dimension zero) or of any positive finite dimension with smooth boundary, with a smooth diffeomorphism $S$ preserving a probability $\nu$ with a strictly positive smooth density in every extended chart, such that $S$ is conjugate to $T$ modulo null sets. In an extended chart the pushforward of the restricted measure is that smooth density times Lebesgue measure on the chart target; use absolute densities, not oriented forms, and require smoothness up to boundary. Conjugacy means a measure-preserving bimeasurable bijection $e:A\to B$ between measurable conull subsets with $T^{-1}A=A$, $S^{-1}B=B$ and $e(Tx)=S(e(x))$ for $x\in A$. No orientability condition is imposed.

This is the statement that there exist such $X$, $\mu$ and an ergodic $T$, with $(X,\mu)$ measure-isomorphic to $[0,1]$ with Lebesgue measure after removing measurable null sets, such that $T$ has finite entropy and no smooth positive-density model.

Katok and Thouvenot (1997, Introduction) asked whether a measure-preserving transformation of a Lebesgue space is metrically isomorphic to a smooth diffeomorphism of a compact manifold preserving a measure "given by a smooth positive density", recalled that finiteness of entropy is the basic restriction, and wrote that for this smooth realization "there are no known restrictions for realization within the class of all compact manifolds". Gerber and Kunde (2026, Section 1) write that it is not known whether every finite-entropy ergodic transformation can be realized as a smooth diffeomorphism with a smooth invariant measure on some compact manifold, "a long-standing open problem". A proof of a stronger form of the statement here, with zero entropy, has been claimed in an OpenAI preprint, "A zero-entropy system without a smooth positive-volume model" (25 September 2026).

## Depends on

- [Kolmogorov–Sinai entropy](kolmogorov-sinai-entropy/ks-entropy.md)
- [Isomorphism modulo null sets](kolmogorov-sinai-entropy/is-isomorphic-mod0.md)
- [Smooth Borel model of a transformation](smooth-borel-model-of-a-transformation.md)

## Expansion

The [smooth torus realization with a full-support invariant measure](smooth-torus-realization-with-full-support.md) imposes no density condition, while the [positive-density realization by a torus homeomorphism](positive-density-realization-by-a-torus-homeomorphism.md) does not require a smooth map. What remains is to construct an ergodic finite-entropy transformation on a nonatomic Lebesgue probability space and rule out smooth positive-density models on every compact manifold allowed by the statement.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.SmoothObstruction.main` in the challenge file [lean/ComparatorChallenges/SmoothObstruction.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SmoothObstruction.lean#L11-L95), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SmoothObstruction.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/152.md)
- A. Katok and J.-P. Thouvenot, *Slow entropy type invariants and smooth realization of commuting measure-preserving transformations*, Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 33 (1997), 323–338: Introduction, pp. 324–325; read in the Numdam copy, <http://www.numdam.org/item/AIHPB_1997__33_3_323_0.pdf>.
- M. Gerber and P. Kunde, *Anticlassification Results in Ergodic Theory*, Proceedings of the International Congress of Mathematicians 2026, Volume 3, 57–75, <https://doi.org/10.1137/25M1806004>: Section 1.
- OpenAI, *A zero-entropy system without a smooth positive-volume model* (25 September 2026, released in the openai/math repository), Theorem 1.1, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-finite-entropy-system-without-a-smooth-positive-volume-model-September-25-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
