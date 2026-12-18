/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialIndexedCofinalCoherence

/-!
# Actual-limit counterparts of indexed cofinal coefficient maps

The native cofinal limit Isos transport a genuine map between resampled towers
to the original chosen limits. Original coefficients and matching-index
composition commute with this map. Its product leg is the original finite
degree-zero comparison when those products are available.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits.SequentialSubsequence

variable {C : Type u} [Category.{v} C]

private theorem actualLimMap_comp {A B D : ℕᵒᵖ ⥤ C}
    [HasLimit A] [HasLimit B] [HasLimit D] (f : A ⟶ B) (g : B ⟶ D) :
    limMap (f ≫ g) = limMap f ≫ limMap g := by
  apply limit.hom_ext
  intro n
  simp only [Category.assoc, limMap_π, limMap_π_assoc, NatTrans.comp_app]

/-- **Actual-limit map of a genuine indexed coefficient.**

Here $C$ is a category and $A,B,D:\mathbb N^{\mathrm{op}}\to C$ are inverse sequences, with
every limit mentioned in the statement the actual chosen limit.
For a category $C$, inverse sequences $A,B$, monotone cofinal $r,s$ and
$f:r^*A\to s^*B$, with the actual four limits, the map is
$e_A^r;\lim(f);(e_B^s)^{-1}:\lim A\to\lim B$.

Source: derived here.
-/
def indexedCofinalLimitMap (r s : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s)
    (hcr : ∀ n, ∃ k, n ≤ r k) (hcs : ∀ n, ∃ k, n ≤ s k)
    {A B : ℕᵒᵖ ⥤ C} [HasLimit A] [HasLimit B]
    [HasLimit (hr.functor.op ⋙ A)] [HasLimit (hs.functor.op ⋙ B)]
    (f : hr.functor.op ⋙ A ⟶ hs.functor.op ⋙ B) : limit A ⟶ limit B :=
  (cofinalLimitIso r hr hcr A).hom ≫ limMap f ≫ (cofinalLimitIso s hs hcs B).inv

/-- **Recovery of the original coefficient map on actual limits.**

Here $C$ is a category and $A,B,D:\mathbb N^{\mathrm{op}}\to C$ are inverse sequences, with
every limit mentioned in the statement the actual chosen limit.
For $\alpha:A\to B$ and monotone cofinal $r$, with the actual limits,
the indexed map of $r^*\alpha$ is the original $\lim(\alpha)$.

Source: derived here.
-/
theorem indexedCofinalLimitMap_recovery (r : ℕ → ℕ) (hr : Monotone r)
    (hc : ∀ n, ∃ k, n ≤ r k) {A B : ℕᵒᵖ ⥤ C}
    [HasLimit A] [HasLimit B] [HasLimit (hr.functor.op ⋙ A)]
    [HasLimit (hr.functor.op ⋙ B)] (α : A ⟶ B) :
    indexedCofinalLimitMap r r hr hr hc hc (Functor.whiskerLeft hr.functor.op α) =
      limMap α := by
  rw [indexedCofinalLimitMap, ← Category.assoc,
    ← cofinalLimitIso_hom_naturality, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- **Matching indexed maps compose on the original actual limits.**

Here $C$ is a category and $A,B,D:\mathbb N^{\mathrm{op}}\to C$ are inverse sequences, with
every limit mentioned in the statement the actual chosen limit.
For actual $f:r^*A\to s^*B$, $g:s^*B\to u^*D$ and monotone cofinal indices,
$\operatorname{limMap}_f;\operatorname{limMap}_g=\operatorname{limMap}_{f;g}$.
All original and resampled limits in this equation are the actual chosen objects.

Source: derived here.
-/
theorem indexedCofinalLimitMap_comp (r s u : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (hu : Monotone u)
    (hcr : ∀ n, ∃ k, n ≤ r k) (hcs : ∀ n, ∃ k, n ≤ s k)
    (hcu : ∀ n, ∃ k, n ≤ u k) {A B D : ℕᵒᵖ ⥤ C}
    [HasLimit A] [HasLimit B] [HasLimit D] [HasLimit (hr.functor.op ⋙ A)]
    [HasLimit (hs.functor.op ⋙ B)] [HasLimit (hu.functor.op ⋙ D)]
    (f : hr.functor.op ⋙ A ⟶ hs.functor.op ⋙ B)
    (g : hs.functor.op ⋙ B ⟶ hu.functor.op ⋙ D) :
    indexedCofinalLimitMap r s hr hs hcr hcs f ≫
        indexedCofinalLimitMap s u hs hu hcs hcu g =
      indexedCofinalLimitMap r u hr hu hcr hcu (f ≫ g) := by
  simp only [indexedCofinalLimitMap, actualLimMap_comp]
  calc
    ((cofinalLimitIso r hr hcr A).hom ≫ limMap f ≫
        (cofinalLimitIso s hs hcs B).inv) ≫
        ((cofinalLimitIso s hs hcs B).hom ≫ limMap g ≫
          (cofinalLimitIso u hu hcu D).inv) =
        (cofinalLimitIso r hr hcr A).hom ≫ limMap f ≫
          ((cofinalLimitIso s hs hcs B).inv ≫ (cofinalLimitIso s hs hcs B).hom) ≫
            limMap g ≫ (cofinalLimitIso u hu hcu D).inv := by
      simp only [Category.assoc]
    _ = (cofinalLimitIso r hr hcr A).hom ≫ limMap f ≫ limMap g ≫
        (cofinalLimitIso u hu hcu D).inv := by rw [Iso.inv_hom_id, Category.id_comp]

section Products

variable [Preadditive C] [HasCountableProducts C]

/-- **The original degree-zero back-map restricts to its actual limit inverse.**

Here $C$ is a category and $A,B,D:\mathbb N^{\mathrm{op}}\to C$ are inverse sequences, with
every limit mentioned in the statement the actual chosen limit. These product-leg statements
also use preadditivity and countable products.
For $B,s,t,h$, with the actual limits of $B,s^*B,(s\circ t)^*B$,
$\iota_{s^*B};R_{\mathrm{back},t}=\operatorname{back}_{s,t}^{\lim};\iota_B$.

Source: derived here.
-/
theorem cofinalProductBack_limit (s t : ℕ → ℕ) (hs : Monotone s)
    (ht : Monotone t) (h : ∀ n, n ≤ s (t n)) (B : ℕᵒᵖ ⥤ C)
    [HasLimit B] [HasLimit (hs.functor.op ⋙ B)]
    [HasLimit ((hs.comp ht).functor.op ⋙ B)] :
    sequentialLimitToProduct (hs.functor.op ⋙ B) ≫ cofinalProductBack s t hs ht h B =
      cofinalLimitBack s t hs ht h B ≫ sequentialLimitToProduct B := by
  change sequentialLimitToProduct (hs.functor.op ⋙ B) ≫
      (productRestriction ht.functor.op (hs.functor.op ⋙ B) ≫
        sequentialProductMap (towerRefinement B id (s ∘ t) monotone_id (hs.comp ht) h)) = _
  rw [← Category.assoc, limitToProduct_restriction, Category.assoc,
    sequentialLimitToProduct_naturality]
  simp only [cofinalLimitBack, towerRefinement, Category.assoc]

/-- **The original product leg of an indexed map is its actual-limit map.**

Here $C$ is a category and $A,B,D:\mathbb N^{\mathrm{op}}\to C$ are inverse sequences, with
every limit mentioned in the statement the actual chosen limit. These product-leg statements
also use preadditivity and countable products.
For $f:r^*A\to s^*B$ and cofinal $r,s$, with upper target schedule $t$ and
the actual five limits, $\iota_A;R_f=\operatorname{limMap}_f;\iota_B$.

Source: derived here.
-/
theorem indexedCofinalProductMap_limit (r s t : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (hcr : ∀ n, ∃ k, n ≤ r k) (hcs : ∀ n, ∃ k, n ≤ s k)
    (h : ∀ n, n ≤ s (t n)) {A B : ℕᵒᵖ ⥤ C}
    [HasLimit A] [HasLimit B] [HasLimit (hr.functor.op ⋙ A)]
    [HasLimit (hs.functor.op ⋙ B)] [HasLimit ((hs.comp ht).functor.op ⋙ B)]
    (f : hr.functor.op ⋙ A ⟶ hs.functor.op ⋙ B) :
    sequentialLimitToProduct A ≫ indexedCofinalProductMap r s t hr hs ht h f =
      indexedCofinalLimitMap r s hr hs hcr hcs f ≫ sequentialLimitToProduct B := by
  change sequentialLimitToProduct A ≫
      (productRestriction hr.functor.op A ≫ sequentialProductMap f ≫
        cofinalProductBack s t hs ht h B) = _
  calc
    sequentialLimitToProduct A ≫
        (productRestriction hr.functor.op A ≫ sequentialProductMap f ≫
          cofinalProductBack s t hs ht h B) =
        limit.pre A hr.functor.op ≫
          (sequentialLimitToProduct (hr.functor.op ⋙ A) ≫ sequentialProductMap f) ≫
            cofinalProductBack s t hs ht h B := by
      rw [← Category.assoc, ← Category.assoc, limitToProduct_restriction]
      simp only [Category.assoc]
    _ = limit.pre A hr.functor.op ≫ limMap f ≫
        (sequentialLimitToProduct (hs.functor.op ⋙ B) ≫ cofinalProductBack s t hs ht h B) := by
      rw [sequentialLimitToProduct_naturality]
      simp only [Category.assoc]
    _ = limit.pre A hr.functor.op ≫ limMap f ≫
        (cofinalLimitBack s t hs ht h B ≫ sequentialLimitToProduct B) := by
      rw [cofinalProductBack_limit]
    _ = indexedCofinalLimitMap r s hr hs hcr hcs f ≫ sequentialLimitToProduct B := by
      rw [cofinalLimitBack_eq_inv s t hs ht hcs h B]
      simp only [indexedCofinalLimitMap, cofinalLimitIso_hom, Category.assoc]

end Products

end CategoryTheory.Limits.SequentialSubsequence
