# An equivariant determinantal process from an invariant kernel, as a statement

Let $\Gamma$ be a countable group and $K:\Gamma^2\to\mathbb C$ Hermitian with every finite principal compression a positive contraction. Suppose $K(gh,gk)=K(h,k)$ for all $g,h,k$. This is the statement that there exists a probability law $\mu$ on binary configurations with $P(X_i=1\text{ for every }i\in A)=\det K|_{A\times A}$ for all finite $A$, invariant under left shifts and the pushforward of IID uniform $[0,1]$ labels by a measurable pointwise left-equivariant map.

Lyons (2014) records, from earlier work, that for an invariant determinantal process on a sofic group $\Gamma$ given by an equivariant positive contraction, "If $\Gamma$ is amenable and $E = \Gamma$, then $\mathbf{P}^Q$ is isomorphic to a Bernoulli process" (Proc. ICM 2014, Section 5.2, Theorem 5.5). As of 9 December 2026, a proof of the statement here has been claimed in an OpenAI preprint, "The free uniform spanning forest is a factor of IID" (OpenAI Math Release preprint OAI:The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026, September 25, 2026, Corollary 1.4). The source is a preprint; no published version is listed.

## Depends on

- [Strongly Rayleigh generating polynomials and determinantal cylinder laws](binary-law-generating-models.md)

## Proof depends on

- [A unique determinantal law for a countable positive-contraction kernel](countable-positive-contraction-law.md)
- [An invariant determinantal law is an equivariant IID factor, as a statement](invariant-determinantal-iid-factor.md)

## Sources

- [Comparator statement: `OAI.Problem336AdditiveD139.translation_invariant_kernel_dpp_factor`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/StronglyRayleighDPP.lean#L174-L179), in the formal development in the openai/math repository at commit 3344da59, with its [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/StronglyRayleighDPP.json).
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/231.md)
- R. Lyons, "Determinantal probability: basic properties and conjectures", *Proceedings of the International Congress of Mathematicians* (Seoul, 2014): Section 5.2, Theorem 5.5; read in the author's copy of the published version, <https://rdlyons.pages.iu.edu/pdf/icm-pub.pdf>, and in [arXiv:1406.2707](https://arxiv.org/abs/1406.2707).
- OpenAI, "The free uniform spanning forest is a factor of IID", OpenAI Math Release preprint OAI:The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026, September 25, 2026, Corollary 1.4, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026/The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026.pdf>. The source is a preprint; no published version is listed.
