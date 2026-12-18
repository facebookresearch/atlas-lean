/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.CofinalIntegerProductTailSubsequence

/-!
# Coefficient and refinement laws for actual cofinal cutoff towers

The original family and zero-prepending maps form commuting coefficient and
refinement rectangles. Their maps on products, limits and lim-one use the
existing native operations. The finite inverse is compatible with these
rectangles without imposing invertibility on the coefficient morphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits.SequentialSubsequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]

/-- **Identity family coefficient map of the original cutoff tower.**
For $A:\mathbb Z\to C$ and monotone $c$, the componentwise family identity
induces $\mathrm{id}_{T_c}$ on the actual tower.

Source: derived here.
-/
@[simp]
theorem cutoffCoefficient_id (A : ℤ → C) (c : ℕ → ℤ) (hc : Monotone c) :
    cofinalIntegerProductTailCoefficientMap c hc (fun s => 𝟙 (A s)) =
      𝟙 (cofinalIntegerProductTailTower A c hc) := by
  apply NatTrans.ext
  funext n
  exact integerProductTailCoefficientMap_id (A := A) (c n.unop)

/-- **Composition of arbitrary family coefficients.**
For families $A,B,E$, maps $\alpha_s:A_s\to B_s$, $\beta_s:B_s\to E_s$
and monotone $c$, $T_c(\alpha\beta)=T_c(\alpha);T_c(\beta)$.
No coefficient is required to be an isomorphism.

Source: derived here.
-/
@[reassoc]
theorem cutoffCoefficient_comp {A B E : ℤ → C} (c : ℕ → ℤ) (hc : Monotone c)
    (α : ∀ s, A s ⟶ B s) (β : ∀ s, B s ⟶ E s) :
    cofinalIntegerProductTailCoefficientMap c hc (fun s => α s ≫ β s) =
      cofinalIntegerProductTailCoefficientMap c hc α ≫
        cofinalIntegerProductTailCoefficientMap c hc β := by
  apply NatTrans.ext
  funext n
  exact integerProductTailCoefficientMap_comp α β (c n.unop)

/-- **Family coefficients commute with original cutoff refinements.**
For monotone cutoffs $c,d$ with $c(n)\le d(n)$ and arbitrary family coefficient
$\alpha:A\to B$, the original zero-prepending refinement $T_d\to T_c$
commutes with $T(\alpha)$ on both actual cutoff towers.

Source: derived here.
-/
theorem cutoffRefinement_coefficient {A B : ℤ → C}
    (c d : ℕ → ℤ) (hc : Monotone c) (hd : Monotone d) (hcd : ∀ n, c n ≤ d n)
    (α : ∀ s, A s ⟶ B s) :
    cofinalIntegerProductTailCoefficientMap d hd α ≫
        cofinalIntegerProductTailRefinementMap (A := B) c hc d hd hcd =
      cofinalIntegerProductTailRefinementMap (A := A) c hc d hd hcd ≫
        cofinalIntegerProductTailCoefficientMap c hc α := by
  apply NatTrans.ext
  funext n
  exact integerProductTailCoefficientMap_naturality α (c n.unop) (d n.unop) (hcd n.unop)

/-- **Composition of pointwise cutoff refinements.**
For monotone $c,d,e$ with $c\le d\le e$ pointwise, the original tower maps
$T_e\to T_d\to T_c$ compose to the direct map $T_e\to T_c$.
Every component is the same zero-prepending map of integer factors.

Source: derived here.
-/
@[reassoc]
theorem cutoffRefinement_comp (A : ℤ → C) (c d e : ℕ → ℤ)
    (hc : Monotone c) (hd : Monotone d) (he : Monotone e)
    (hcd : ∀ n, c n ≤ d n) (hde : ∀ n, d n ≤ e n) :
    cofinalIntegerProductTailRefinementMap (A := A) d hd e he hde ≫
        cofinalIntegerProductTailRefinementMap (A := A) c hc d hd hcd =
      cofinalIntegerProductTailRefinementMap (A := A) c hc e he
        (fun n => (hcd n).trans (hde n)) := by
  apply NatTrans.ext
  funext n
  exact integerProductTailMap_comp A (c n.unop) (d n.unop) (e n.unop)
    (hcd n.unop) (hde n.unop)

/-- **Product-level coefficient and refinement rectangle.**
For $A,B,c,d,\alpha$ and pointwise $c\le d$ as above,
$P(T_d\alpha);P(\rho_B)=P(\rho_A);P(T_c\alpha)$.
This uses the original native product map, without product exactness.

Source: derived here.
-/
@[reassoc]
theorem cutoffRefinement_product_coefficient {A B : ℤ → C}
    (c d : ℕ → ℤ) (hc : Monotone c) (hd : Monotone d) (hcd : ∀ n, c n ≤ d n)
    (α : ∀ s, A s ⟶ B s) :
    sequentialProductMap (cofinalIntegerProductTailCoefficientMap d hd α) ≫
        sequentialProductMap (cofinalIntegerProductTailRefinementMap (A := B) c hc d hd hcd) =
      sequentialProductMap (cofinalIntegerProductTailRefinementMap (A := A) c hc d hd hcd) ≫
        sequentialProductMap (cofinalIntegerProductTailCoefficientMap c hc α) := by
  rw [sequentialProductMap_comp, sequentialProductMap_comp, cutoffRefinement_coefficient]

/-- **Subsequence restriction commutes with arbitrary family coefficients.**
For $A,B,c,r$ monotone as above and a family map $\alpha:A\to B$,
$P(T_c\alpha);R_r^B=R_r^A;P(T_{cr}\alpha)$.
The target coefficient map is literally the restriction of the source tower map.

Source: derived here.
-/
@[reassoc]
theorem cutoffSubsequence_product_coefficient {A B : ℤ → C}
    (c : ℕ → ℤ) (hc : Monotone c) (r : ℕ → ℕ) (hr : Monotone r)
    (α : ∀ s, A s ⟶ B s) :
    sequentialProductMap (cofinalIntegerProductTailCoefficientMap c hc α) ≫
        cutoffProductRestriction B c hc r hr =
      cutoffProductRestriction A c hc r hr ≫
        sequentialProductMap (cofinalIntegerProductTailCoefficientMap (c ∘ r) (hc.comp hr) α) :=
  productRestriction_naturality hr.functor.op (cofinalIntegerProductTailCoefficientMap c hc α)

/-- **Finite-defect restriction commutes with arbitrary family coefficients.**
For $A,B,c,r,\alpha$ as above,
$P(T_c\alpha);Q_r^B=Q_r^A;P(T_{cr}\alpha)$.
The finite intervals are unchanged by the coefficient map.

Source: derived here.
-/
@[reassoc]
theorem cutoffSubsequence_defect_coefficient {A B : ℤ → C}
    (c : ℕ → ℤ) (hc : Monotone c) (r : ℕ → ℕ) (hr : Monotone r)
    (α : ∀ s, A s ⟶ B s) :
    sequentialProductMap (cofinalIntegerProductTailCoefficientMap c hc α) ≫
        cutoffDefectRestriction B c hc r hr =
      cutoffDefectRestriction A c hc r hr ≫
        sequentialProductMap (cofinalIntegerProductTailCoefficientMap (c ∘ r) (hc.comp hr) α) :=
  defectRestriction_naturality r hr (cofinalIntegerProductTailCoefficientMap c hc α)

/-- **Limit-level coefficient and refinement rectangle.**
For $A,B,c,d,\alpha$ and pointwise $c\le d$, assume the four actual cutoff
towers have limits. Then $\lim(T_d\alpha);\lim(\rho_B)
=\lim(\rho_A);\lim(T_c\alpha)$ on those original limit objects.

Source: derived here.
-/
@[reassoc]
theorem cutoffRefinement_limit_coefficient {A B : ℤ → C}
    (c d : ℕ → ℤ) (hc : Monotone c) (hd : Monotone d) (hcd : ∀ n, c n ≤ d n)
    (α : ∀ s, A s ⟶ B s)
    [HasLimit (cofinalIntegerProductTailTower A c hc)]
    [HasLimit (cofinalIntegerProductTailTower A d hd)]
    [HasLimit (cofinalIntegerProductTailTower B c hc)]
    [HasLimit (cofinalIntegerProductTailTower B d hd)] :
    limMap (cofinalIntegerProductTailCoefficientMap d hd α) ≫
        limMap (cofinalIntegerProductTailRefinementMap (A := B) c hc d hd hcd) =
      limMap (cofinalIntegerProductTailRefinementMap (A := A) c hc d hd hcd) ≫
        limMap (cofinalIntegerProductTailCoefficientMap c hc α) := by
  apply limit.hom_ext
  intro n
  simp only [Category.assoc, limMap_π, limMap_π_assoc]
  exact congrArg (fun f => limit.π (cofinalIntegerProductTailTower A d hd) n ≫ f)
    (NatTrans.congr_app (cutoffRefinement_coefficient c d hc hd hcd α) n)

end CategoryTheory.Limits.SequentialSubsequence
