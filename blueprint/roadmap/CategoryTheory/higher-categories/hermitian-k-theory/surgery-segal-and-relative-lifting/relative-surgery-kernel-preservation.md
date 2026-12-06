# Relative surgery preserves a quotient and a horn

Let $p:(D,\Phi)\to(E,\Psi)$ be a Poincaré–Verdier projection with kernel
$(C,Q)$, where $Q$ is the restriction of $\Phi$. Let $n\ge 1$ and $0\le i\le n$.
Write $T_n$ for the reverse face poset of the $n$-simplex and $H_i^n\subset T_n$
for the reverse face poset of its $i$-th horn. A hermitian form $(X,s)$ in the
cotensor $(D,\Phi)^{T_n}$ whose images in $(E,\Psi)^{T_n}$ and
$(D,\Phi)^{H_i^n}$ are Poincaré can be modified by surgery to a Poincaré form,
with those two images preserved up to the specified equivalences. Under the
algebraic Thom equivalence its defect belongs to the intersection of the
kernels of the quotient and horn restriction. With the inherited Poincaré
structure, this intersection is equivalent to $\operatorname{Met}(C,Q[1-n])$;
the canonical Lagrangian of the defect supplies the surgery datum.

## Proof sketch

The algebraic Thom equivalence sends the given form to a Poincaré arrow
$D_{\Phi^{T_n}}X\to\operatorname{cof}(s^\sharp)$, where
$s^\sharp:X\to D_{\Phi^{T_n}}X$ uses the duality of the cotensor. The defect is
this arrow's target. It vanishes under both $D^{T_n}\to E^{T_n}$ and
$D^{T_n}\to D^{H_i^n}$ because the two restrictions of the form are already
Poincaré. The finite-cube limit recursion identifies the simultaneous kernel
with the shifted metabolic category including its quadratic functor. The
metabolic comultiplication supplies the defect's canonical Lagrangian $L$.
Perform surgery with the datum $0\to L$; the resulting arrow has zero target,
and exact Poincaré functoriality preserves the quotient and the horn
restriction. Translate back under the Thom equivalence.

## Depends on

- [Surgery data and Poincare Q1 objects](../algebraic-surgery-and-null-diagrams/surgery-to-poincare-q-one-equivalence.md)
- [The metabolic comultiplication and its two sections](../categorical-thom-and-pairing-duality/metabolic-comultiplication-constructors.md)
- [The algebraic Thom isomorphism](../duality-and-forms/algebraic-thom-isomorphism.md)
- [The rho and ad constructions](../rho-and-l-theory/rho-ad-construction.md)

## Proof depends on

- [The metabolic cube sequence for rho](../rho-and-l-theory/rho-metabolic-total-fibre-sequence.md)

## Expansion

1. Supply the exact finite-cube kernel identification with its shifted quadratic functor and coherent simultaneous restriction data; a native kernel predicate alone cannot identify the metabolic Poincaré structure.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1. — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Proof ofTheorem4.4.2, pp104–105, usingProposition2.4.3.
