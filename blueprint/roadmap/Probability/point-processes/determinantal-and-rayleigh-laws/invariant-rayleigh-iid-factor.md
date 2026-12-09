# Invariant strongly Rayleigh laws are equivariant factors of IID, as a statement

Let $\Gamma$ be a countable group and $\mu$ a probability law on binary configurations on $\Gamma$, invariant under each left shift $(g\cdot x)_h=x_{g^{-1}h}$. Suppose every finite marginal is strongly Rayleigh: on any finite $F\subset\Gamma$, its generating polynomial is $\mathbb E_\mu\prod_{i\in F:X_i=1}z_i$ and is nonzero whenever all $z_i$ are in the open upper half-plane. This is the statement that there then exists a measurable map from IID uniform $[0,1]$ vertex labels to binary configurations with pushforward law $\mu$, commuting with each shift for every input label configuration. Neither amenability nor finite generation is required.

Lyons (2014) records, from earlier work, that for an invariant determinantal process on a sofic group $\Gamma$ given by an equivariant positive contraction, "If $\Gamma$ is amenable and $E = \Gamma$, then $\mathbf{P}^Q$ is isomorphic to a Bernoulli process" (Proc. ICM 2014, Section 5.2, Theorem 5.5). As of 9 December 2026, a proof of the statement here has been claimed in an OpenAI preprint, "The free uniform spanning forest is a factor of IID" (OpenAI Math Release preprint OAI:The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026, September 25, 2026, Theorem 1.3). The source is a preprint; no published version is listed.

**Conventions.** Use finite strongly Rayleigh marginals, product measures on countable configuration spaces, left shifts, and the pointwise equivariance condition.

## Depends on

- [Strongly Rayleigh generating polynomials and determinantal cylinder laws](binary-law-generating-models.md)

## Expansion

A Borel equivariant sampling theorem for invariant laws with stochastic covering or the corresponding conditional consistency estimates. A realization of the law by arbitrary independent uniforms is not enough.

Prove the finite marginal conditional comparison and the consistency of the ordered conditional sampler under shifts. Account for exceptional label configurations in a shift-stable way to obtain equivariance everywhere, not merely almost everywhere for each shift.

## Sources

- [Comparator statement: `OAI.Problem336AdditiveD139.strongly_rayleigh_group_factor`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/StronglyRayleighDPP.lean#L147-L151), in the formal development in the openai/math repository at commit 3344da59, with its [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/StronglyRayleighDPP.json).
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/231.md)
- R. Lyons, "Determinantal probability: basic properties and conjectures", *Proceedings of the International Congress of Mathematicians* (Seoul, 2014): Section 5.2, Theorem 5.5; read in the author's copy of the published version, <https://rdlyons.pages.iu.edu/pdf/icm-pub.pdf>, and in [arXiv:1406.2707](https://arxiv.org/abs/1406.2707).
- OpenAI, "The free uniform spanning forest is a factor of IID", OpenAI Math Release preprint OAI:The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026, September 25, 2026, Theorem 1.3, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026/The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026.pdf>. The source is a preprint; no published version is listed.
