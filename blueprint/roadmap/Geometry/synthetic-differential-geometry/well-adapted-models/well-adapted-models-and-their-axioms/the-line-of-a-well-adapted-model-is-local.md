# The smooth line of a well-adapted model is a local ring

Let Mf be the category of finite-dimensional real smooth manifolds without
boundary, Hausdorff and second countable, and smooth maps. Let E be a
Grothendieck topos and let i: Mf → E preserve transversal pullbacks, the terminal
object, and open manifold covers as jointly epimorphic families (Axioms A and C).
For R = i(ℝ), with the induced commutative ring structure, the internal language
of E satisfies

$$
\neg(0=1),\qquad
\forall r\in R:\quad
 \bigl(\exists s\in R:\ rs=1\bigr)
 \lor
 \bigl(\exists t\in R:\ (1-r)t=1\bigr).
$$

Thus R is an internal local ring. Equivalently, its zero and one sections are
disjoint, and the subobjects Inv(R) and 1 + Inv(R) jointly cover R. The two
open subsets ℝ∖{0} and ℝ∖{1} supply this cover via i.

Only Axioms A and C are needed: the conclusion does not assume the
Kock–Lawvere axiom, atomicity of Weil spectra, or full faithfulness of i. The
claim is internal to E, not a claim that every ring of generalized sections
Hom_E(X,R) is a local ring.

## Depends on

- [Well-adapted model](well-adapted-model.md)
- [C^n manifolds with corners](../../../differential-topology/smooth-manifolds-with-boundary-and-corners/is-manifold.md)
- [Commutative ring object](../../../../CategoryTheory/monoidal-categories/commutative-ring-object.md)
- [Finite limits](../../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/finite-limits.md)
- [Elementary topos](../../../../CategoryTheory/topos-theory/elementary-toposes/is-topos.md)
- [Grothendieck topology](../../../../CategoryTheory/sites-and-sheaves/grothendieck-topology.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series
  333, Cambridge University Press, 2006, Proposition III.4.4 and §II.9,
  equations (9.12)–(9.14), for the internal local-ring formulation.
  [Author's second-edition text](https://users-math.au.dk/kock/sdg99.pdf).
