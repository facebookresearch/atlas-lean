# Topological entropy

- [Topological entropy of a self-map of a compact space](topological-entropy.md)
- [Topological entropy does not depend on the compatible uniformity](cover-entropy-eq-topological-entropy.md)
- [Independent-line extensions preserve subshift entropy](independent-line-extensions-preserve-entropy.md)
- [The compact real-base shift: prefix counts and entropy $\log\beta$](words-at-the-greedy-endpoint.md)

## Zero entropy and homological growth

- [The sphere product for the entropy example](sphere-product-for-the-entropy-example.md)
- [C¹ self-maps of the sphere product by local extension](ambient-c1-self-map.md)
- [Homological spectral radius on the sphere product](homological-spectral-radius.md)
- [A noninvertible C¹ map with zero entropy and homological growth, as a statement](c1-self-map-with-zero-entropy-and-homological-growth.md)

Shub's entropy conjecture asks whether, for a $C^1$ self-map of a compact
manifold, topological entropy is at least the logarithm of the spectral radius
of the induced action on homology. The [ATLAS account](https://github.com/facebookresearch/atlas-lean/commit/9adadb3a7e944e15c57a2cd7ec6b425f05250466)
(13 December 2026, entropy conjecture, lines 7–9) reports that Llibre and Saghin
listed the question as open in 2009 and that the OpenAI preprint claims a
counterexample. The example concerns a nonbijective map, not a $C^1$
diffeomorphism. The same account notes that the inequality
holds for $C^\infty$ maps by Yomdin's theorem and that on the compact sphere
product the cover entropy agrees with open-cover entropy.

## Entropy of invariant measures

For the variational principle on a nonempty compact metric space, see [Topological pressure](../topological-pressure/README.md) with potential zero.

## Expansive maps and generators

Let $f:X\to X$ be continuous on a nonempty compact metric space $(X,d)$. In Benoist and Paulin’s definition of *expansivity*, there is a common threshold $c>0$ such that, for each $x\ne y$, the supremum of $d(f^i(x),f^i(y))$ over the allowed times is at least $c$. The times are the nonnegative integers; for a homeomorphism one may instead use all integer times.

An open cover $\mathcal U$ is a *generator* if the mesh (the supremum of the diameters of its members) of the join $\bigvee_{i=0}^n f^{-i}\mathcal U$ tends to zero; for a homeomorphism the joins from $-n$ to $n$ also suffice. A join takes intersections, one member from each cover. Theorem 10.9 says that the entropy of a generator already equals $h_{\rm top}(f)$: use the exponential growth rate of the least number of members needed to cover $X$ in the joins from $0$ to $n-1$.

Expansivity is equivalent to the existence of a radius $\rho>0$ for which the cover by open $d$-balls of radius $\rho$ is a generator. Corollary 10.10 gives finite entropy and the following fixed-scale formula for every such $\rho$ and every $0<\epsilon<\rho$. For $n\ge1$, let $d_n(x,y)=\max_{0\le j\le n-1} d(f^j(x),f^j(y))$. Let $r_n(\epsilon)$ be the least number of open $d_n$-balls of radius $\epsilon$ that cover $X$, and $s_n(\epsilon)$ the largest size of a set with all distinct pairs at $d_n$-distance at least $\epsilon$. Then

$$
h_{\rm top}(f)=\lim_{n\to\infty}\frac{\log r_n(\epsilon)}{n}=\limsup_{n\to\infty}\frac{\log s_n(\epsilon)}{n}.
$$

The direction of time matters for finiteness. In exercise E.10.50 the map is a homeomorphism, but the generating cover must have shrinking mesh for the **forward** joins; the conclusion is that $X$ is finite. Coven and Keane prove finiteness even without surjectivity: if $f$ is injective and *positively expansive*, then $X$ is finite. Here positive expansivity means that a single $e>0$ works for every pair of distinct points: some nonnegative iterate puts them **more** than $e$ apart.

## Sources

- M. Shub, [*Dynamical systems, filtrations and entropy*](https://www.ams.org/journals/bull/1974-80-01/S0002-9904-1974-13344-6/), Bull. Amer. Math. Soc. 80(1) (1974), 27–41, cited by Llibre and Saghin in §5.1, reference [45] (not read; unverified).
- J. Llibre and R. Saghin, [*Results and open questions on some invariants measuring the dynamical complexity of a map*](https://www.impan.pl/shop/en/publication/transaction/download/product/88569?download.pdf), Fundamenta Mathematicae 206 (2009), §5.1, Conjecture 11 (not read; unverified).
- OpenAI, [*A $C^1$ Counterexample to the Entropy Conjecture*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-C1-Counterexample-to-the-Entropy-Conjecture-September-25-2026/article.pdf), preprint, 25 September 2026, Theorem 1.1 (not read; unverified).

Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=95), ENS course notes, 2010 PDF, §§10.1–10.3: covers, joins and metric counts, pp. 95–97; generators, Theorem 10.9 and the remark on ball covers, p. 98; Corollary 10.10, p. 99. [E.10.50](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=102) is on p. 102, with indications on pp. 103–104.

E. M. Coven and M. Keane, [*Every compact metric space that supports a positively expansive homeomorphism is finite* (arXiv:math/0608257v1)](https://arxiv.org/pdf/math/0608257v1), *IMS Lecture Notes–Monograph Series* **48** (2006), pp. 304–305: positive expansivity and the theorem on p. 304; proof on p. 305.
