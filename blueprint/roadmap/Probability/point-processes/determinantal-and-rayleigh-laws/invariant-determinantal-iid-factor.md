# An invariant determinantal law is an equivariant IID factor, as a statement

Let $\Gamma$ be a countable group. Suppose $K$ is Hermitian with every finite principal compression a positive contraction, and $\mu$ is a binary law with all finite inclusion probabilities equal to the corresponding principal minors of $K$. This is the statement that, if $\mu$ is invariant under all left shifts, there is a measurable map from the IID uniform $[0,1]$ label space to the binary configuration space that commutes pointwise with every left shift and has pushforward law $\mu$. The premise is invariance of the law; invariance of the entries of $K$ is not required.

Lyons (2014) records, from earlier work, that for an invariant determinantal process on a sofic group $\Gamma$ given by an equivariant positive contraction, "If $\Gamma$ is amenable and $E = \Gamma$, then $\mathbf{P}^Q$ is isomorphic to a Bernoulli process" (Proc. ICM 2014, Section 5.2, Theorem 5.5). As of 9 December 2026, a proof of the statement here has been claimed in an OpenAI preprint, "The free uniform spanning forest is a factor of IID" (OpenAI Math Release preprint OAI:The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026, September 25, 2026, Corollary 1.4). The source is a preprint; no published version is listed.

## Depends on

- [Strongly Rayleigh generating polynomials and determinantal cylinder laws](binary-law-generating-models.md)

## Proof depends on

- [Invariant strongly Rayleigh laws are equivariant factors of IID, as a statement](invariant-rayleigh-iid-factor.md)
- [Finite positive-contraction determinantal laws are strongly Rayleigh](finite-positive-contraction-law.md)

## Sources

- [Comparator statement: `OAI.Problem336AdditiveD139.invariant_positive_contraction_dpp_factor`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/StronglyRayleighDPP.lean#L167-L172), in the formal development in the openai/math repository at commit 3344da59, with its [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/StronglyRayleighDPP.json).
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/231.md)
- R. Lyons, "Determinantal probability: basic properties and conjectures", *Proceedings of the International Congress of Mathematicians* (Seoul, 2014): Section 5.2, Theorem 5.5; read in the author's copy of the published version, <https://rdlyons.pages.iu.edu/pdf/icm-pub.pdf>, and in [arXiv:1406.2707](https://arxiv.org/abs/1406.2707).
- OpenAI, "The free uniform spanning forest is a factor of IID", OpenAI Math Release preprint OAI:The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026, September 25, 2026, Corollary 1.4, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026/The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026.pdf>. The source is a preprint; no published version is listed.
