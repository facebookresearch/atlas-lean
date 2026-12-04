# The Cahiers topos

Let C_C be the full category of C∞-rings isomorphic to

$$
 C^\infty(M)\otimes^{\infty}W
       =C^\infty(M)\otimes_{\mathbb R}W,
$$

where M is a finite-dimensional real smooth manifold without boundary,
Hausdorff and second countable, and W is a Weil algebra over ℝ. Morphisms are
**all** C∞-homomorphisms between these rings, not only maps obtained separately
from a manifold map and a Weil-algebra map. The equality of the two tensor
constructions here uses that W is a Weil algebra.

Give C_Cᵒᵖ the open-cover topology. A basis of covers of the formal manifold
ℓ(C∞(M) ⊗∞ W) consists of

$$
 \bigl\{\ell(C^\infty(U_j)\otimes^{\infty}W)
            \longrightarrow\ell(C^\infty(M)\otimes^{\infty}W)\bigr\}_j
$$

for ordinary open covers {U_j → M}, induced by restriction of smooth functions.
This is the restriction of the germ-determined open-cover topology. The
**Cahiers topos** is E_C = Sh(C_Cᵒᵖ,J_C), using a small skeleton of this site.
Its manifold comparison is i_C(M) = y(C∞(M)) (take W = ℝ), and its smooth line
is R_C = i_C(ℝ) = y(C∞(ℝ)).

On the stage ℓ(C∞(M) ⊗∞ W), this line has value C∞(M) ⊗_ℝ W, with its canonical
smooth operations. The site is the manifold–Weil site, not the larger site of
all germ-determined C∞-rings.

## Depends on

- [Open-cover topology](open-cover-topology.md)
- [Subcanonicity of the open-cover topology](open-cover-topology-is-subcanonical.md)
- [Weil algebras as C∞-rings](../c-infinity-rings/weil-algebras-and-weil-determined-rings/weil-algebras-are-c-infinity-rings.md)
- [Stability under Weil extension](../c-infinity-rings/weil-algebras-and-weil-determined-rings/weil-extension-preserves-germ-determinacy.md)
- [Rings of smooth functions are finitely presented](../c-infinity-rings/smooth-functions-on-manifolds/smooth-function-rings-are-finitely-presented.md)
- [C^n manifolds with corners](../../../differential-topology/smooth-manifolds-with-boundary-and-corners/is-manifold.md)
- [Grothendieck topology](../../../../CategoryTheory/sites-and-sheaves/grothendieck-topology.md)

## Proof depends on

- [Weil-valued smooth functions](../c-infinity-rings/weil-algebras-and-weil-determined-rings/weil-valued-smooth-functions.md)
- [Open subsets as smooth localizations](../c-infinity-rings/smooth-functions-on-manifolds/open-subsets-as-smooth-localizations.md)
- [Free C∞-rings](../c-infinity-rings/free-c-infinity-rings.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series
  333, Cambridge University Press, 2006, §III.9, Example 2, condition (9.1)
  and equation (9.5); §III.8, equation (8.5), describes open localizations
  after Weil extension.
  [Author's second-edition text](https://users-math.au.dk/kock/sdg99.pdf).
- E. J. Dubuc, *Sur les modèles de la géométrie différentielle synthétique*,
  Cahiers de Topologie et Géométrie Différentielle 20(3) (1979), 231–279,
  §4.1 and Theorem 4.6(ii); the open-cover sheaf construction immediately
  before Theorem 4.10.
  [Published text](https://www.numdam.org/item/CTGDC_1979__20_3_231_0.pdf).
