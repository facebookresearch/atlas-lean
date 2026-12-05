# Well-adapted model of synthetic differential geometry

Let Mf be the category of finite-dimensional real C∞ manifolds without boundary,
Hausdorff and second countable, and smooth maps. A **well-adapted model** in
Kock's axiom system consists of a cartesian closed category E with finite limits
and a functor i: Mf → E satisfying Axioms A–D below. Write R = i(ℝ).

- **A — Transversal pullbacks.** The functor i sends the one-point manifold to a
  terminal object and preserves every transversal pullback in Mf. Transversality
  means that, at each pair of points with the same image, the images of the two
  differentials together span the tangent space of the common target. In
  particular, i preserves finite products, so R inherits its commutative unital
  ℝ-algebra-object structure from the smooth ring operations on ℝ.
- **B — General Kock–Lawvere axiom.** For every Weil algebra W over ℝ, the canonical
  R-algebra homomorphism

    $$
    \alpha_W:R\otimes_{\mathbb R}W\longrightarrow R^{\operatorname{Spec}_R(W)}
    $$

    is an isomorphism. It sends a scalar–Weil tensor to its evaluation function on
    the Weil spectrum; this is the general axiom over the real ground field.
    The scalar extension is the finite-product construction from a basis of W,
    with multiplication given by W's structure constants; no ambient tensor
    product or constant-object functor is assumed.
- **C — Open covers.** E is a Grothendieck topos and i takes each jointly
  surjective family of open manifold inclusions to a jointly epimorphic family
  in E. This includes the empty cover of the empty manifold.
- **D — Atomic Weil spectra.** For every Weil algebra W over ℝ, the functor
  $X\mapsto X^{\operatorname{Spec}_R(W)}$ on E has a right adjoint. This is the meaning of
  Spec_R(W) being an atom; the adjunction is an ordinary, not an indexed,
  adjunction.

The model is **fully well-adapted** if i is also full and faithful. Full
faithfulness is not Axiom D and is not part of Axioms A–D themselves. These
axioms compare a synthetic universe with classical real manifolds; the general
Kock–Lawvere axiom and the general definition of a Weil spectrum are independent
of this comparison and are stated in their own pages.

## Depends on

- [C^n manifolds with corners](../../../differential-topology/smooth-manifolds-with-boundary-and-corners/is-manifold.md)
- [General Kock–Lawvere axiom](../../kock-lawvere-axiom/spectra-of-weil-algebras/general-kock-lawvere-axiom.md)
- [Weil spectrum](../../kock-lawvere-axiom/spectra-of-weil-algebras/spectrum-of-a-weil-algebra.md)
- [Commutative ring object](../../../../CategoryTheory/monoidal-categories/commutative-ring-object.md)
- [Finite limits](../../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/finite-limits.md)
- [Monoidal closed category](../../../../CategoryTheory/monoidal-categories/monoidal-closed-category.md)
- [Elementary topos](../../../../CategoryTheory/topos-theory/elementary-toposes/is-topos.md)
- [Adjunction](../../../../CategoryTheory/adjunctions-and-kan-extensions/adjunction.md)
- [Grothendieck topology](../../../../CategoryTheory/sites-and-sheaves/grothendieck-topology.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series
  333, Cambridge University Press, 2006, §§III.3–III.4, Definition III.3.1 and
  Axioms A–D, with Appendix B for the topos notion used in Axiom C; §I.19,
  Axiom 3, defines the atom condition. Theorem III.8.4 states
  full faithfulness separately from Axioms A–D.
  [Author's second-edition text](https://users-math.au.dk/kock/sdg99.pdf).
