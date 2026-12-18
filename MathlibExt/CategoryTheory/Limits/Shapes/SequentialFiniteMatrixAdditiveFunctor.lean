/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFinitePerturbationCoefficients
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Whiskering

/-!
# Actual additive-functor transport of finite original Roos matrices

The native product comparison carries every finite matrix and its two
original derivatives. Only additivity and the actual countable products
are used. Arbitrary natural transformations between additive functors
retain the finite matrix coefficients in their original order.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open scoped BigOperators

universe u v uD vD uI

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
variable {D : Type uD} [Category.{vD} D] [Preadditive D] [HasCountableProducts D]
variable (F : C ⥤ D) [F.Additive]

/-- **Native product comparison carries the actual zero-supported insertion.**
Here $C,D$ are preadditive with countable products, $F:C\to D$ is additive and
$B:\mathbb N^{\mathrm{op}}\to C$. For $\Phi_B:F(P(B))\to P(BF)$,
$F(\iota_i^B);\Phi_B=\iota_i^{BF}$ at every original index $i$.

Source: derived here.
-/
theorem finiteMatrix_piComparison_insertion (B : ℕᵒᵖ ⥤ C) (i : ℕ) :
    F.map (Pi.ι (fun n : ℕ => B.obj (op n)) i) ≫
        piComparison F (fun n : ℕ => B.obj (op n)) =
      Pi.ι (fun n : ℕ => F.obj (B.obj (op n))) i := by
  apply Pi.hom_ext
  intro k
  by_cases hik : i = k
  · subst k
    simp only [Category.assoc, piComparison_comp_π, ← F.map_comp,
      Pi.ι_π_eq_id, F.map_id]
  · simp only [Category.assoc, piComparison_comp_π, ← F.map_comp,
      Pi.ι_π_of_ne hik, F.map_zero]

/-- **Native comparison carries each actual elementary matrix.**
$C,D$ are preadditive with countable products, and the functors $F:C\to D$
are additive. The sequences $A,B$ are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,D,F,A,B$ have the preceding data, $i,j:\mathbb N$ and $h:A_j\to B_i$.
Then $F(E_{i,j}(h));\Phi_B=\Phi_A;E_{i,j}(F(h))$.

Source: derived here.
-/
theorem finiteMatrix_piComparison_elementary {A B : ℕᵒᵖ ⥤ C} (i j : ℕ)
    (h : A.obj (op j) ⟶ B.obj (op i)) :
    F.map (elementaryRoosMatrix i j h) ≫
        piComparison F (fun n : ℕ => B.obj (op n)) =
      piComparison F (fun n : ℕ => A.obj (op n)) ≫
        elementaryRoosMatrix i j (F.map h) := by
  simp only [elementaryRoosMatrix, F.map_comp, Category.assoc,
    finiteMatrix_piComparison_insertion]
  rw [← piComparison_comp_π_assoc]

/-- **Native comparison carries every actual finite coefficient family.**
$C,D$ are preadditive with countable products, and the functors $F:C\to D$
are additive. The sequences $A,B$ are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $I$ is a finite type in an independent universe, $i,j:I\to\mathbb N$ and
$h_a:A_{j(a)}\to B_{i(a)}$ are actual coefficients in $C$.
Then $F(H(h));\Phi_B=\Phi_A;H(F(h))$.

Source: derived here.
-/
theorem finiteMatrix_piComparison_finite {I : Type uI} [Fintype I]
    {A B : ℕᵒᵖ ⥤ C} (i j : I → ℕ)
    (h : ∀ a, A.obj (op (j a)) ⟶ B.obj (op (i a))) :
    F.map (finiteRoosMatrix i j h) ≫
        piComparison F (fun n : ℕ => B.obj (op n)) =
      piComparison F (fun n : ℕ => A.obj (op n)) ≫
        finiteRoosMatrix i j (fun a => F.map (h a)) := by
  simp only [finiteRoosMatrix, F.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro a ha
  exact finiteMatrix_piComparison_elementary F (i a) (j a) (h a)

@[reassoc]
private theorem finiteMatrix_piComparison_difference (A : ℕᵒᵖ ⥤ C) :
    F.map (sequentialDifference A) ≫ piComparison F (fun n : ℕ => A.obj (op n)) =
      piComparison F (fun n : ℕ => A.obj (op n)) ≫ sequentialDifference (A ⋙ F) := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, piComparison_comp_π, sequentialDifference_π,
    Preadditive.comp_sub, piComparison_comp_π_assoc, ← F.map_comp,
    sequentialDifference_π, F.map_sub, Functor.comp_map]

private theorem finiteMatrix_piComparison_product {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B) :
    F.map (sequentialProductMap f) ≫ piComparison F (fun n : ℕ => B.obj (op n)) =
      piComparison F (fun n : ℕ => A.obj (op n)) ≫
        sequentialProductMap (Functor.whiskerRight f F) := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, piComparison_comp_π, sequentialProductMap_π,
    ← F.map_comp, sequentialProductMap_π, piComparison_comp_π_assoc,
    Functor.whiskerRight_app]

/-- **The original source derivative is carried by the native product comparison.**
$C,D$ are preadditive with countable products, and the functors $F:C\to D$
are additive. The sequences $A,B$ are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,D,F,A,B,I,i,j,h$ have the preceding data. With $H_F=H(F(h))$,
$F(D_A;H(h));\Phi_B=\Phi_A;D_{AF};H_F$.

Source: derived here.
-/
theorem finiteMatrix_piComparison_left {I : Type uI} [Fintype I]
    {A B : ℕᵒᵖ ⥤ C} (i j : I → ℕ)
    (h : ∀ a, A.obj (op (j a)) ⟶ B.obj (op (i a))) :
    F.map (sequentialDifference A ≫ finiteRoosMatrix i j h) ≫
        piComparison F (fun n : ℕ => B.obj (op n)) =
      piComparison F (fun n : ℕ => A.obj (op n)) ≫
        sequentialDifference (A ⋙ F) ≫ finiteRoosMatrix i j (fun a => F.map (h a)) := by
  simp only [F.map_comp, Category.assoc, finiteMatrix_piComparison_finite]
  rw [finiteMatrix_piComparison_difference_assoc]

/-- **The original target derivative is carried by the native product comparison.**
$C,D$ are preadditive with countable products, and the functors $F:C\to D$
are additive. The sequences $A,B$ are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,D,F,A,B,I,i,j,h$ have the preceding data. With $H_F=H(F(h))$,
$F(H(h);D_B);\Phi_B=\Phi_A;H_F;D_{BF}$.

Source: derived here.
-/
theorem finiteMatrix_piComparison_right {I : Type uI} [Fintype I]
    {A B : ℕᵒᵖ ⥤ C} (i j : I → ℕ)
    (h : ∀ a, A.obj (op (j a)) ⟶ B.obj (op (i a))) :
    F.map (finiteRoosMatrix i j h ≫ sequentialDifference B) ≫
        piComparison F (fun n : ℕ => B.obj (op n)) =
      piComparison F (fun n : ℕ => A.obj (op n)) ≫
        finiteRoosMatrix i j (fun a => F.map (h a)) ≫ sequentialDifference (B ⋙ F) := by
  simp only [F.map_comp, Category.assoc, finiteMatrix_piComparison_difference]
  rw [← Category.assoc, finiteMatrix_piComparison_finite, Category.assoc]

/-- **Native comparison carries the actual finite perturbed product component.**
The actual map data are $f:A\to B$.
$C,D$ are preadditive with countable products, and the functors $F:C\to D$
are additive. The sequences $A,B$ are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,D,F,A,B,I,i,j,h$ have the preceding data and $f:A\to B$ is an actual
tower map. Writing $F_*f$ for native right whiskering and $H_F=H(F(h))$,
$F(R(f,H(h)));\Phi_B=\Phi_A;R(F_*f,H_F)$.

Source: derived here.
-/
theorem finiteMatrix_piComparison_perturbedProduct {I : Type uI} [Fintype I]
    {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B) (i j : I → ℕ)
    (h : ∀ a, A.obj (op (j a)) ⟶ B.obj (op (i a))) :
    F.map (originalCoefficientProduct f (finiteRoosMatrix i j h)) ≫
        piComparison F (fun n : ℕ => B.obj (op n)) =
      piComparison F (fun n : ℕ => A.obj (op n)) ≫
        originalCoefficientProduct (Functor.whiskerRight f F)
          (finiteRoosMatrix i j (fun a => F.map (h a))) := by
  simp only [originalCoefficientProduct, F.map_add, Preadditive.add_comp,
    Preadditive.comp_add, finiteMatrix_piComparison_product,
    finiteMatrix_piComparison_left]

/-- **Native comparison carries the actual finite perturbed defect component.**
The actual map data are $f:A\to B$.
$C,D$ are preadditive with countable products, and the functors $F:C\to D$
are additive. The sequences $A,B$ are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,D,F,A,B,I,i,j,h,f$ have the preceding data.
Then $F(Q(f,H(h)));\Phi_B=\Phi_A;Q(F_*f,H_F)$.

Source: derived here.
-/
theorem finiteMatrix_piComparison_perturbedDefect {I : Type uI} [Fintype I]
    {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B) (i j : I → ℕ)
    (h : ∀ a, A.obj (op (j a)) ⟶ B.obj (op (i a))) :
    F.map (originalCoefficientDefect f (finiteRoosMatrix i j h)) ≫
        piComparison F (fun n : ℕ => B.obj (op n)) =
      piComparison F (fun n : ℕ => A.obj (op n)) ≫
        originalCoefficientDefect (Functor.whiskerRight f F)
          (finiteRoosMatrix i j (fun a => F.map (h a))) := by
  simp only [originalCoefficientDefect, F.map_add, Preadditive.add_comp,
    Preadditive.comp_add, finiteMatrix_piComparison_product,
    finiteMatrix_piComparison_right]

variable {F} {G : C ⥤ D} [G.Additive]

/-- **An arbitrary natural transformation carries each finite elementary coefficient.**
$C,D$ are preadditive with countable products, and the functors $F:C\to D$
and $G:C\to D$ are additive. The sequences $A,B$ are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,D,F,G$ have the preceding data, $\theta:F\to G$ is arbitrary,
$A,B$ are inverse sequences and $h:A_j\to B_i$. Let $\theta_A,\theta_B$
be the native left whiskerings. Then
$E_{i,j}(F(h));P(\theta_B)=P(\theta_A);E_{i,j}(G(h))$.

Source: derived here.
-/
theorem finiteMatrix_elementary_theta (θ : F ⟶ G) {A B : ℕᵒᵖ ⥤ C}
    (i j : ℕ) (h : A.obj (op j) ⟶ B.obj (op i)) :
    elementaryRoosMatrix i j (F.map h) ≫
        sequentialProductMap (Functor.whiskerLeft B θ) =
      sequentialProductMap (Functor.whiskerLeft A θ) ≫
        elementaryRoosMatrix i j (G.map h) := by
  calc
    _ = elementaryRoosMatrix i j (F.map h ≫ θ.app (B.obj (op i))) := by
      simpa only [sequentialProductMap_id, Category.id_comp, NatTrans.id_app,
        Functor.whiskerLeft_app] using
        elementaryRoosMatrix_coefficients (𝟙 (A ⋙ F)) (Functor.whiskerLeft B θ)
          i j (F.map h)
    _ = elementaryRoosMatrix i j (θ.app (A.obj (op j)) ≫ G.map h) := by
      rw [θ.naturality h]
    _ = _ := by
      symm
      simpa only [sequentialProductMap_id, Category.comp_id, NatTrans.id_app,
        Functor.whiskerLeft_app] using
        elementaryRoosMatrix_coefficients (Functor.whiskerLeft A θ) (𝟙 (B ⋙ G))
          i j (G.map h)

/-- **Arbitrary natural transformations retain the full finite coefficient family.**
$C,D$ are preadditive with countable products, and the functors $F:C\to D$
and $G:C\to D$ are additive. The sequences $A,B$ are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,D,F,G,\theta,A,B$ have the preceding data, $I$ is finite and
$h_a:A_{j(a)}\to B_{i(a)}$. Then
$H(F(h));P(\theta_B)=P(\theta_A);H(G(h))$.

Source: derived here.
-/
theorem finiteMatrix_finite_theta {I : Type uI} [Fintype I] (θ : F ⟶ G)
    {A B : ℕᵒᵖ ⥤ C} (i j : I → ℕ)
    (h : ∀ a, A.obj (op (j a)) ⟶ B.obj (op (i a))) :
    finiteRoosMatrix i j (fun a => F.map (h a)) ≫
        sequentialProductMap (Functor.whiskerLeft B θ) =
      sequentialProductMap (Functor.whiskerLeft A θ) ≫
        finiteRoosMatrix i j (fun a => G.map (h a)) := by
  simp only [finiteRoosMatrix, Preadditive.sum_comp, Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro a ha
  exact finiteMatrix_elementary_theta θ (i a) (j a) (h a)

end CategoryTheory.Limits
