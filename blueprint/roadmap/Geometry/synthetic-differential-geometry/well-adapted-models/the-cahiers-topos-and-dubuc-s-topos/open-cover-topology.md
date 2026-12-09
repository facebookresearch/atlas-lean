# Open-cover topology on germ-determined smooth loci

Let B be the full category of finitely generated germ-determined C∞-rings.
A **smooth locus** ℓA is the object opposite to A ∈ B; a map ℓC → ℓA is a
C∞-homomorphism A → C. Use an essentially small skeleton for this site.

For a ∈ A, form the smooth localization A{a⁻¹}, and then take its
germ-determined reflection. An **open inclusion** of loci is a morphism opposite to

$$
 A\longrightarrow\widehat{A\{a^{-1}\}}.
$$

More generally it may be any morphism isomorphic to this one over A. Reflection
is part of the definition: smooth localization of a germ-determined ring need
not be taken as already germ-determined.

A family of these open inclusions is an **open cover** of ℓA when every
C∞-homomorphism p: A → ℝ factors through one of the corresponding localization
maps. Equivalently, for a family indexed by elements a_j, each real-valued point
p has p(a_j) ≠ 0 for at least one j. These families form a Grothendieck
pretopology on Bᵒᵖ, and the generated Grothendieck topology is the **open-cover
topology** J.

For A = C∞(M), restriction to an open subset U ⊆ M has this form, using a smooth
function whose nonvanishing locus is U. Consequently the site restricts to the
usual open-cover site of manifolds. The germ-determined site is distinguished
from the open-cover topology on all finitely generated C∞-rings.

## Depends on

- [The category B](../c-infinity-rings/germ-determined-rings/category-of-germ-determined-rings.md)
- [Germ-determined reflection](../c-infinity-rings/germ-determined-rings/germ-determined-reflection.md)
- [Points of a C∞-ring](../c-infinity-rings/point-of-c-infinity-ring.md)
- [Smooth localization](../c-infinity-rings/smooth-localization.md)
- [Open subsets as smooth localizations](../c-infinity-rings/smooth-functions-on-manifolds/open-subsets-as-smooth-localizations.md)
- [C^n manifolds with corners](../../../differential-topology/smooth-manifolds-with-boundary-and-corners/is-manifold.md)
- [Grothendieck topology](../../../../CategoryTheory/sites-and-sheaves/grothendieck-topology.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series
  333, Cambridge University Press, 2006, Definitions III.7.1–7.2 and
  Proposition III.7.3; §III.6, equation (6.7), identifies restriction to a
  manifold open subset with smooth localization. Exercise III.7.2 treats the
  different site on all finitely generated C∞-rings.
  [Author's second-edition text](https://users-math.au.dk/kock/sdg99.pdf).
