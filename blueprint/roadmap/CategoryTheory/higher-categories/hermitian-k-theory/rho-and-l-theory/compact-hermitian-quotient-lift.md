# Lifting compact hermitian data across a quotient

Let $(p,\eta)\colon(\mathcal D,\Phi)\to(\mathcal E,\Psi)$ be a Poincaré–Verdier projection. Take $X\in\mathcal D$, $f\colon Y\to pX$, a compact object $K$ of the $\infty$-category of spaces, and $u\colon K\to\Omega^\infty\Phi(X)$. Given $q\in\Omega^\infty\Psi(Y)$ and a homotopy $h\colon f^*(\Omega^\infty\eta_X\circ u)\simeq\operatorname{const}(q)$, there exist $g\colon Z\to X$, an identification $pZ\simeq Y$ over $pX$ identifying $p(g)$ with $f$, a point $r\in\Omega^\infty\Phi(Z)$ lifting $q$, and a homotopy $g^*u\simeq\operatorname{const}(r)$ lifting the specified $h$.

## Proof sketch

First lift the arrow as a raw Verdier fraction. Write the quadratic value at $Y$ as the filtered colimit of $\Phi(\operatorname{fib}(W\to C))$ over modifications of the lifted source $W$ by kernel objects $C$. The point $q$ lifts at a stage. Compactness of $K$ and filtered continuity of $\Omega^\infty$ allow the given homotopy, with its endpoint compatibility, to lift at a later stage. Composing modifications gives $Z,g,r$ and the lifted homotopy.

## Depends on

- [Poincaré–Verdier sequences](../poincare-verdier-sequences/poincare-verdier-sequence.md)
- [Restriction and Kan extension characterize Poincaré–Verdier sequences](../poincare-verdier-sequences/poincare-verdier-structure-criterion.md)
- [Filtered continuity of the infinite-loop-space functor](../stable-completions/omega-infinity-filtered-colimits.md)
- [Poincare objects](../poincare-object.md)

## Proof depends on

- [Kan extension by raw Verdier fractions](../hermitian-localization-and-boundary-lifts/raw-verdier-fraction-kan-formulas.md)

## Expansion

1. Lift the arrow using the raw Verdier fraction formula. Compute the quadratic value of its source in the quotient as a filtered colimit over modifications by kernel objects, then factor the compact parameter map and its specified homotopy at one stage.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Lemma 4.4.3 with full proof, pp. 103–104.
