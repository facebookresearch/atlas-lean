# Δ-system lemma for families of small sets

Let $\kappa$ and $\lambda$ be cardinals with $\aleph_0 \le \kappa < \lambda$, let $\lambda$ be regular, and suppose that $|[\alpha]^{<\kappa}| < \lambda$ for every ordinal $\alpha < \lambda$, where $[\alpha]^{<\kappa}$ is the set of subsets of $\alpha$ of cardinality less than $\kappa$. If $\mathcal{A}$ is a family of sets, each of cardinality less than $\kappa$, with $|\mathcal{A}| \ge \lambda$, then there is $\mathcal{B} \subseteq \mathcal{A}$ with $|\mathcal{B}| = \lambda$ that is a [Δ-system](../is-delta-system.md).

For $\kappa = \aleph_0$ the hypothesis on $\lambda$ holds for every regular uncountable $\lambda$, and the statement is the [Δ-system lemma for families of finite sets](delta-system-lemma-for-finite-sets.md). For $\kappa = \aleph_1$ and $\lambda = (2^{\aleph_0})^+$ it says that every family of more than $2^{\aleph_0}$ countable sets has a Δ-subsystem of size $(2^{\aleph_0})^+$.

Monk's proof fixes a regular $\mu$ with $\kappa \le \mu < \lambda$ and codes $\lambda$ members of $\mathcal{A}$ as subsets $b_\alpha$ of $\lambda$. On the stationary set of $\alpha < \lambda$ of cofinality $\mu$, the map sending $\alpha$ to an ordinal between $\sup(b_\alpha \cap \alpha)$ and $\alpha$ is regressive, so by Fodor's lemma it is constant on a stationary set; the hypothesis $|[\beta]^{<\kappa}| < \lambda$ then gives $\lambda$ many $\alpha$ with the same $b_\alpha \cap \alpha$, among which a recursion picks the Δ-system.

## Expansion

Statement prerequisites:

- [Δ-system](../is-delta-system.md)

Proof prerequisites:

- [Stationary sets of ordinals of a fixed cofinality](../clubs-and-stationary-sets-in-well-orders/stationary-sets-of-fixed-cofinality.md)
- [Fodor's pressing-down lemma](../clubs-and-stationary-sets-in-well-orders/fodor-pressing-down-lemma.md)

## Sources

- J. D. Monk, *Notes on Set Theory*, lecture notes, University of Colorado Boulder, edition of July 22, 2024, <http://euclid.colorado.edu/~monkd/full.pdf>: Chapter 24, Theorem 24.3 and its proof, and the indexed form, Theorem 24.4.
