# The split Poincaré diamond for Q1

For a Poincaré $\infty$-category $(\mathcal C,Q)$ let $p(X\leftarrow W\to Y)=\operatorname{fib}(W\to X)$ on $Q_1(\mathcal C)$. The constant-span cylinder and hyperbolic refinement $p_{\mathrm{hyp}}$ give a split Poincaré–Verdier sequence $(\mathcal C,Q)\to Q_1(\mathcal C,Q)\to\operatorname{Hyp}(\mathcal C)$. Endpoint evaluation gives the split sequence $\operatorname{Met}(\mathcal C,Q)\to Q_1(\mathcal C,Q)\to(\mathcal C,Q)$. The hyperbolic section induced by $x\mapsto(0\leftarrow x\to x)$ factors through the canonical functor to the metabolic category, and $p_{\mathrm{hyp}}$ restricts to the Lagrangian functor. The two sequences give direct-sum decompositions after every group-like additive invariant.

## Proof sketch

i⊣p has invertible unit. The right adjoint of p is x↦($\Sigma x\leftarrow 0\to 0$), and $Q_{1}$ vanishes on i and the dual of that right adjoint. The hyperbolic refinement criterion makes $p_{\mathrm{hyp}}$ a split projection with cylinder kernel. The endpoint sequence follows from the explicit $Q_{1}$ kernel. Apply group-like additivity and the specified sections to obtain the decompositions.

## Depends on

- [Poincaré stages and transition maps of hermitian Q](../hermitian-diagrams-and-cobordism/hermitian-q-poincare-stages.md)
- [The two-sided hyperbolic adjunction](hyperbolic-forgetful-two-sided-adjunction.md)
- [Split Verdier criteria for hyperbolic refinements](hyperbolic-refinement-split-verdier-criterion.md)
- [Group-like additive hermitian invariants](../poincare-category-constructions/group-like-additive-hermitian-invariant.md)
- [The canonical hyperbolic-to-metabolic functor](../canonical-hyperbolic-lagrangian.md)
- [The metabolic-to-hyperbolic Lagrangian functor](../metabolic-lagrangian-hyperbolic-map.md)

## Proof depends on

- [The split metabolic Poincaré–Verdier sequence](../duality-and-forms/metabolic-split-poincare-verdier-sequence.md)

## Expansion

1. Use fibres of the left span legs and the zero-left section to identify the first split fibre, and restriction to the endpoint to identify the metabolic fibre. Track the two projections and sections under the split Verdier decompositions.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Lemma 3.1.3 and Corollary 3.1.4 with proof, pp. 69–70.
