# Surgery data and Poincare Q1 objects

The construction χ refines to a natural equivalence core(Surg(C,Q))≃Pn(Q_1(C,Q)). Its inverse s takes a Poincaré span X←W→Y to fib(W→Y)→X with its induced isotropic nullhomotopy. The Poincaré structure of the surgery result and the equivalence on the full spaces are part of the assertion.

## Proof sketch

At $n=0$ the split Poincaré–Verdier sequence for the decalage has kernel
$\operatorname{Null}_0(\mathcal C,Q)\simeq\operatorname{Met}(\mathcal C,Q)$
and projection $d_1\colon Q_1(\mathcal C,Q)\to(\mathcal C,Q)$. Its
metabolic classifying square gives the cartesian square with top arrow
$Q_1(\mathcal C,Q)\to\operatorname{Met}(\operatorname{Met}(\mathcal C,Q^{[1]}))$
and bottom arrow $(\mathcal C,Q)\to\operatorname{Met}(\mathcal C,Q^{[1]})$,
the inclusion of objects without boundary. The upper arrow uses the
Poincaré refinement of the square associated to the span. Applying the
limit-preserving functor $\operatorname{Pn}$ and the algebraic Thom
comparison identifies the pullback with the surgery core. On underlying
objects the inverse sends $X\leftarrow W\to Y$ to the induced arrow
$\operatorname{fib}(W\to Y)\to X$; the equivalence is on the full spaces
of data.

## Depends on

- [The algebraic surgery fibre and cofibre construction](surgery-fibre-cofibre-construction.md)
- [Pairing Poincare objects classify hermitian forms](../categorical-thom-and-pairing-duality/pairing-poincare-hermitian-form-equivalence.md)
- [Poincaré stages and transition maps of hermitian Q](../hermitian-diagrams-and-cobordism/hermitian-q-poincare-stages.md)
- [The algebraic Thom isomorphism](../duality-and-forms/algebraic-thom-isomorphism.md)

## Proof depends on

- [The metabolic classifying square of a split sequence](split-poincare-metabolic-classifying-square.md)

## Expansion

1. Supply the actual classifying split-metabolic square and its form/refinement comparison; the fibre/cofibre object formula alone is not a Poincaré surgery construction.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1. — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Proposition 2.4.3 and its proof, p. 53; the classifying square following Definition 2.4.4, pp. 53–54, uses Corollary 1.7.9 and Remark 1.7.11, pp. 40–41.
