# A noninvertible C¹ map with zero entropy and homological growth, as a statement

For an integer $q>0$ let $X_q=S^1\times(S^2)^{q+1}$, with the standard embeddings as unit spheres in $\mathbb R^2$ and $\mathbb R^3$. Call a continuous self-map $f$ of $X_q$ a $C^1$ self-map if, at each embedded point $x$, it agrees on an open ambient neighborhood of $x$ intersected with $X_q$ with a $C^1$ map into the ambient product space. Write $f_{*,n}$ for the induced map on real singular homology, and let $\rho$ be the supremum of $\sqrt{a^2+b^2}$ over all $n\ge0$ and all real $a,b$ for which there are $u,v\in H_n(X_q;\mathbb R)$, not both zero, with

$$ f_{*,n}u=au-bv,\qquad f_{*,n}v=bu+av. $$

This is the statement that there exist an integer $q>0$ with $5\le 2q+3$, the dimension of $X_q$, and a nonbijective $C^1$ self-map $f$ of $X_q$ whose uniform dynamical-cover entropy (`coverEntropy`) on all of $X_q$ equals zero, such that some nonzero $w\in H_2(X_q;\mathbb R)$ satisfies $f_{*,2}w=2w$, and $0<\log 2\le\log\rho$. On this compact space cover entropy agrees with open-cover entropy.

Shub's entropy conjecture, which Llibre and Saghin credit to Shub (1974) and state for $C^1$ maps (2009, Conjecture 11), asserts that the topological entropy of a $C^1$ map of a compact manifold is at least the logarithm of the spectral radius of the map it induces on homology; they recorded it as still open. A proof of the statement here has been claimed in an OpenAI preprint, "A $C^1$ Counterexample to the Entropy Conjecture" (25 September 2026, Theorem 1.1). This library's maintainers checked the cited formal development independently on 9 December 2026: Comparator against the challenge with only the three standard axioms, a kernel replay of every project module in the closure, and a second independent kernel (nanoda), all of which accepted it. The map is noninvertible, so the statement says nothing about $C^1$ diffeomorphisms; for $C^\infty$ maps the inequality holds by Yomdin's theorem, as the preprint recalls.

## Depends on

- [Topological entropy](topological-entropy.md)
- [Cover entropy comparison](cover-entropy-eq-topological-entropy.md)

## Sources

- M. Shub, *Dynamical systems, filtrations and entropy*, Bull. Amer. Math. Soc. 80(1) (1974), 27–41, where the entropy conjecture was formulated, as Llibre and Saghin record (2009, Section 5.1, reference [45]) and as the preprint cites it (reference [9]); only the journal record was read, <https://www.ams.org/journals/bull/1974-80-01/S0002-9904-1974-13344-6/>.
- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.Problem340.exists_C1_entropy_counterexample` in the challenge file [lean/ComparatorChallenges/C1EntropyCounterexample.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/C1EntropyCounterexample.lean#L11-L67), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/C1EntropyCounterexample.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/151.md)
- J. Llibre and R. Saghin, *Results and open questions on some invariants measuring the dynamical complexity of a map*, Fundamenta Mathematicae 206 (2009): Section 5.1, Conjecture 11; read in the publisher's copy, <https://www.impan.pl/shop/en/publication/transaction/download/product/88569?download.pdf>.
- OpenAI, *A $C^1$ Counterexample to the Entropy Conjecture* (25 September 2026, released in the openai/math repository), Theorem 1.1, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-C1-Counterexample-to-the-Entropy-Conjecture-September-25-2026/article.pdf). The source is a preprint; no published version is listed.
