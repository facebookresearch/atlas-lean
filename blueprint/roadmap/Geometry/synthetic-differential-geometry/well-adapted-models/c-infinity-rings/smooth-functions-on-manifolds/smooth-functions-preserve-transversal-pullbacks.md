# Smooth functions preserve transversal pullbacks

Let Mf be the category of finite-dimensional real smooth manifolds without boundary,
Hausdorff and second countable. Smooth maps f: M → P and g: N → P are
**transversal** if, whenever f(x) = g(y) = z,

$$
\operatorname{im}(df_x)+\operatorname{im}(dg_y)=T_zP .
$$

Then M ×_P N is a closed submanifold of M × N and a pullback in Mf. The functor
C∞(−): Mf → (C∞-rings)ᵒᵖ sends every such transversal pullback to a pullback, and
the one-point manifold to the terminal object. Equivalently, the canonical map

$$
C^\infty(M)\otimes^\infty_{C^\infty(P)}C^\infty(N)\longrightarrow
C^\infty(M\times_P N)
$$

from the pushout of C∞-rings is an isomorphism. The same holds with pushouts taken
in the category of finitely generated germ-determined C∞-rings, and in the
categories of finitely generated or finitely presented C∞-rings.

A special case: if H ⊆ M is a closed submanifold and f: N → M is transversal to the
inclusion of H, then C∞(f⁻¹(H)) is the pushout of C∞(H) ← C∞(M) → C∞(N).
Pullbacks that are not transversal need not be preserved.

## Depends on

- [The category B](../germ-determined-rings/category-of-germ-determined-rings.md)
- [Finitely generated C∞-rings](../finitely-generated-c-infinity-ring.md)
- [Finitely presented C∞-rings](../finitely-presented-c-infinity-ring.md)
- [Finite colimits in B](../germ-determined-rings/finite-colimits-of-germ-determined-rings.md)
- [Products of manifolds and coproducts of C∞-rings](products-of-manifolds-and-coproducts.md)
- [Transverse inverse images of submanifolds](../../../../differential-topology/regular-level-sets/transverse-inverse-images.md)
- [C^n manifolds with corners](../../../../differential-topology/smooth-manifolds-with-boundary-and-corners/is-manifold.md)

## Proof depends on

- [Regular level sets as smooth quotients](regular-level-sets-as-smooth-quotients.md)
- [Open subsets correspond to smooth localizations](open-subsets-as-smooth-localizations.md)
- [Rings of smooth functions are finitely presented](smooth-function-rings-are-finitely-presented.md)
- [Subcanonicity of the open-cover topology](../../the-cahiers-topos-and-dubuc-s-topos/open-cover-topology-is-subcanonical.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series
  333, Cambridge University Press, 2006, Definition III.3.1 and the paragraphs
  after it, Theorem III.8.1 with the remark following it, and Propositions
  III.8.2–8.3.
  [Author's second-edition text](https://users-math.au.dk/kock/sdg99.pdf).
- E. J. Dubuc, *Sur les modèles de la géométrie différentielle synthétique*,
  Cahiers de Topologie et Géométrie Différentielle 20(3) (1979), 231–279,
  Proposition 0.6, for transversality and the submanifold structure of the
  fibre product.
  [Published text](https://www.numdam.org/item/CTGDC_1979__20_3_231_0.pdf).
