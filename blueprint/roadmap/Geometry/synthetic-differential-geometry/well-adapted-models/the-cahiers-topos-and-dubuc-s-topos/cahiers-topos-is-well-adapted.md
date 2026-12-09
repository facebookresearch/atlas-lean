# The Cahiers topos is fully well-adapted

For the full manifold–Weil site C_Cᵒᵖ with its open-cover topology J_C, the
comparison

$$
 i_C:\mathrm{Mf}\longrightarrow\mathcal E_C
       =\operatorname{Sh}(C_C^{\mathrm{op}},J_C),\qquad
 i_C(M)=y\bigl(C^\infty(M)\bigr)
$$

is full and faithful and satisfies Axioms A–D of a well-adapted model:

- it preserves the terminal manifold and transversal pullbacks;
- for each Weil algebra W over ℝ, the canonical map
  $R_C\otimes_{\mathbb R}W\to R_C^{\operatorname{Spec}_{R_C}(W)}$ is an isomorphism;
- it takes ordinary open manifold covers to jointly epimorphic families;
- $X\mapsto X^{\operatorname{Spec}_{R_C}(W)}$ has a right adjoint for every such W.

Here R_C = i_C(ℝ), and Mf consists of real smooth, Hausdorff, second-countable
manifolds without boundary. This conclusion concerns exactly the full category
of algebras C∞(M) ⊗∞ W, not an arbitrary subcategory of germ-determined rings.

## Depends on

- [The Cahiers topos](cahiers-topos.md)
- [Well-adapted model](../well-adapted-models-and-their-axioms/well-adapted-model.md)

## Proof depends on

- [Algebra maps to and from Weil algebras](../c-infinity-rings/weil-algebras-and-weil-determined-rings/algebra-maps-and-weil-algebras.md)
- [Smooth functions embed manifolds](../c-infinity-rings/smooth-functions-on-manifolds/smooth-functions-embed-manifolds.md)
- [Smooth functions preserve transversal pullbacks](../c-infinity-rings/smooth-functions-on-manifolds/smooth-functions-preserve-transversal-pullbacks.md)
- [Manifold–Weil rings are W-determined](../c-infinity-rings/weil-algebras-and-weil-determined-rings/manifold-weil-rings-are-w-determined.md)
- [Subcanonicity of the open-cover topology](open-cover-topology-is-subcanonical.md)
- [Weil algebras as C∞-rings](../c-infinity-rings/weil-algebras-and-weil-determined-rings/weil-algebras-are-c-infinity-rings.md)
- [Stability under Weil extension](../c-infinity-rings/weil-algebras-and-weil-determined-rings/weil-extension-preserves-germ-determinacy.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series
  333, Cambridge University Press, 2006, Theorem III.9.4 applied to Example 2
  of §III.9; Proposition III.9.2 verifies the W-determined hypothesis for
  manifold–Weil rings. The assumptions preceding (9.5) include closure under
  open localization, inclusion of manifold rings and closure under Weil
  extension; all hold for C_C.
  [Author's second-edition text](https://users-math.au.dk/kock/sdg99.pdf).
- E. J. Dubuc, *Sur les modèles de la géométrie différentielle synthétique*,
  Cahiers de Topologie et Géométrie Différentielle 20(3) (1979), 231–279,
  Theorem 4.10.
  [Published text](https://www.numdam.org/item/CTGDC_1979__20_3_231_0.pdf).
