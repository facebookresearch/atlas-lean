# The norm measures the difference of cobordant functors

Let $F\colon\mathrm{Cat}^{\mathrm p}_\infty\to\mathcal E$ be group-like additive with $\mathcal E$ admitting finite products. For a Poincaré cobordism $(f\leftarrow h\to g)\colon(\mathcal C,Q)\to Q_1(\mathcal D,\Phi)$, set $k=\operatorname{fib}(h\to f)\colon\mathcal C\to\mathcal D$. There is a natural homotopy $F(g)-F(f)\simeq F(N_k)$ of maps of group objects $F(\mathcal C,Q)\to F(\mathcal D,\Phi)$, where $N_k$ is the Poincaré norm of $k$.

## Proof sketch

The split $Q_{1}$ diamond identifies $F(Q_{1}(D, \Phi))$ with $F(D, \Phi)\oplus F(\operatorname{Hyp}(D))$, with inclusion/projection composites the two identities and two zero maps. Decompose F(φ) by this equivalence and apply the other endpoint. The second component is the norm of the fibre of $h\to f$; subtract the first component in group objects.

## Depends on

- [The Poincare norm of an exact functor](norm-of-an-exact-functor.md)
- [The split Poincaré diamond for Q1](../grothendieck-witt-delooping/poincare-q-one-split-diamond.md)
- [Group-like additive hermitian invariants](../poincare-category-constructions/group-like-additive-hermitian-invariant.md)

## Expansion

1. Apply the split diamond to the functor landing in the span category. Compute the difference of the corresponding endpoint maps as the norm of the left-leg fibre, including the homotopy of maps of group objects.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Proposition 3.1.8 with complete proof, pp. 70–71.
