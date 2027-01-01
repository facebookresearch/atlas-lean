# Uniform near-identity unitary conjugacy for close von Neumann algebras, as a statement

This is the statement that for every real $\varepsilon>0$ there is $\delta>0$ such that on every complete complex Hilbert space $H$, if the norm Hausdorff distance between the closed operator-norm unit balls of two unital von Neumann subalgebras $M,N\subseteq\mathcal B(H)$ is strictly less than $\delta$, then there exists a unitary $u$ with $uMu^*=N$ and $\|u-1\|<\varepsilon$. The same $\delta$ works over all spaces and representations.

Cameron, Christensen, Sinclair, Smith, White and Wiggins (2012) address "a conjecture of Kadison and Kastler that a von Neumann algebra M on a Hilbert space H should be unitarily equivalent to each sufficiently close von Neumann algebra N and, moreover, the implementing unitary can be chosen to be close to the identity operator", writing that "This is known to be true for amenable von Neumann algebras", and prove it for new classes of non-amenable factors. A proof for all von Neumann algebras, with a tolerance uniform over algebras, representations and Hilbert spaces, has been claimed in an OpenAI preprint, "Universal strong Kadison–Kastler stability" (23 September 2026).

## Depends on

- [Kadison–Kastler distance between von Neumann algebras](../von-neumann-algebras/kadison-kastler-distance.md)

## Expansion

The distance page defines the target's closeness hypothesis. [Strong Kadison–Kastler stability for a fixed von Neumann algebra](../von-neumann-algebras/strong-kadison-kastler-stability.md) separates uniformity over representations of one algebra from uniformity over all algebras. The [unitary perturbation bound](../von-neumann-algebras/kadison-kastler-distance-under-unitary-conjugation.md) gives the reverse estimate, and the [amenable case](../von-neumann-algebras/amenable-kadison-kastler-conjugacy.md) gives a quantitative special case. The expansion still needs the remaining definitions from the challenge file and the intermediate results and uniform-tolerance argument from the cited preprint.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.KadisonKastler.universal_strong_stability` in the challenge file [lean/ComparatorChallenges/StrongKadisonKastler.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/StrongKadisonKastler.lean#L31-L38), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/StrongKadisonKastler.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/289.md)
- J. Cameron, E. Christensen, A. M. Sinclair, R. R. Smith, S. White and A. D. Wiggins, *Type II$_1$ factors satisfying the spatial isomorphism conjecture*, Proc. Natl. Acad. Sci. USA 109 (2012), 20338–20343, <https://doi.org/10.1073/pnas.1217792109>: abstract; read in [arXiv:1211.6963](https://arxiv.org/abs/1211.6963).
- OpenAI, *Universal strong Kadison–Kastler stability* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Universal-strong-Kadison-Kastler-stability-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
