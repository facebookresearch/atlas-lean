# The null and décalage splittings of Q

Let $\operatorname{Null}_n(\mathcal C,Q)$ be the fibre of $Q_{n+1}(\mathcal C,Q)\to Q_0(\mathcal C,Q)$ at the initial vertex. The null construction and the décalage of $Q$ extend to split augmented simplicial Poincaré categories over $0$ and $(\mathcal C,Q)$, respectively. Degreewise the split Poincaré–Verdier sequences are $(\mathcal C,Q[-1])\to\operatorname{Null}_n(\mathcal C,Q)\to Q_n(\mathcal C,Q)$ and $\operatorname{Met}(\mathcal C,Q)\to Q_{n+1}(\mathcal C,Q)\to Q_n(\mathcal C,Q)$. The first inclusion sends $x$ to the interval diagram with value $x$ at $(0\le j)$ for $j>0$ and zero elsewhere, with identity maps between its nonzero entries.

## Proof sketch

The initial-vertex décalage supplies the extra degeneracies. The face $d_{0}:Q_{n+1}\to Q_{n}$ is a split Poincaré–Verdier projection, with left adjoint given by extension by zero. It factors through $\operatorname{Null}_{n}$. The explicit interval kernel and its restricted quadratic functor identify the constant kernel with (C, Q[-1]). Apply the split projection criterion degreewise.

## Depends on

- [Poincaré stages and transition maps of hermitian Q](../hermitian-diagrams-and-cobordism/hermitian-q-poincare-stages.md)
- [The split metabolic Poincaré–Verdier sequence](../duality-and-forms/metabolic-split-poincare-verdier-sequence.md)
- [The dual hermitian Q-construction](dual-hermitian-q-adjunction.md)

## Proof depends on

- [Adjoints of the Null inclusion](../algebraic-surgery-and-null-diagrams/null-inclusion-adjoint-formulas.md)
- [Ordinal diagram adjoints inside Null](../algebraic-surgery-and-null-diagrams/null-ordinal-adjoint-sequence.md)

## Expansion

1. Construct the inserted-vertex extra degeneracies. Compute the two split kernels from restriction of interval diagrams and verify the form on the first fibre is shifted by minus one.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Observations 3.3.7–3.3.8, pp. 80–81.
