/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceCokernelComparison

/-!
# Coefficient naturality of the original sparse Roos comparison

Arbitrary tower morphisms commute with each transported coordinate and finite
interval sum. The resulting two-level comparison is natural before taking
cokernels, and the original lim-one maps retain the induced coefficient square.
No invertibility, exactness or surjectivity is assumed of a coefficient.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open scoped BigOperators

universe u v

namespace CategoryTheory.Limits.SequentialSubsequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]

/-- **Coefficient square for an original bonding map.**
For $\alpha:A\Rightarrow B$ and $a\le b$,
$t^A_{a,b};\alpha_a=\alpha_b;t^B_{a,b}$. The components are the actual
components of the given tower morphism.

Source: derived here.
-/
@[reassoc]
theorem bonding_naturality {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B)
    (a b : ℕ) (h : a ≤ b) :
    bonding A a b h ≫ α.app (op a) = α.app (op b) ≫ bonding B a b h :=
  α.naturality (homOfLE h).op

/-- **Coefficient square for a transported coordinate.**
For $\alpha:A\Rightarrow B$ and $a\le b$,
$P(\alpha);x^B_{a,b}=x^A_{a,b};\alpha_a$ in $C$.

Source: derived here.
-/
@[reassoc]
theorem transportedCoordinate_naturality {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B)
    (a b : ℕ) (h : a ≤ b) :
    sequentialProductMap α ≫ transportedCoordinate B a b h =
      transportedCoordinate A a b h ≫ α.app (op a) := by
  rw [transportedCoordinate, transportedCoordinate, ← Category.assoc,
    sequentialProductMap_π, Category.assoc, ← bonding_naturality, ← Category.assoc]

/-- **Coefficient square for a finite transported interval.**
For $\alpha:A\Rightarrow B$ and $a,k\in\mathbb N$,
$P(\alpha);S^B_{a,k}=S^A_{a,k};\alpha_a$. The interval is the same finite
range in the source and target, so no exact-products hypothesis is used.

Source: derived here.
-/
@[reassoc]
theorem intervalSum_naturality {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B) (a k : ℕ) :
    sequentialProductMap α ≫ intervalSum B a k = intervalSum A a k ≫ α.app (op a) := by
  rw [intervalSum, intervalSum, Preadditive.comp_sum, Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro j hj
  exact transportedCoordinate_naturality α a (a + j) (Nat.le_add_right a j)

/-- **Coefficient square for the finite-defect level.**
For a monotone $r$, $e=r^{\mathrm{op}}$ and $\alpha:A\Rightarrow B$,
$P(\alpha);Q_r^B=Q_r^A;P(e\alpha)$. This is the second-level square on
the original products, with arbitrary coefficient morphisms.

Source: derived here.
-/
@[reassoc]
theorem defectRestriction_naturality (r : ℕ → ℕ) (hr : Monotone r)
    {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B) :
    sequentialProductMap α ≫ defectRestriction r hr B =
      defectRestriction r hr A ≫ sequentialProductMap (Functor.whiskerLeft hr.functor.op α) := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, defectRestriction_π, sequentialProductMap_π,
    Functor.whiskerLeft_app]
  exact intervalSum_naturality α (r n) (r (n + 1) - r n)

/-- **Coefficient naturality on the actual original lim-one cokernels.**
For monotone $r$, $e=r^{\mathrm{op}}$, tower morphism $\alpha:A\Rightarrow B$
and cokernels in $C$,
$\operatorname{lim}^1(\alpha);\lambda_r^B=\lambda_r^A;\operatorname{lim}^1(e\alpha)$.
The square follows from the actual projection characteristics and the proved
finite-defect coefficient square.

Source: derived here.
-/
@[reassoc]
theorem limOneRestriction_naturality (r : ℕ → ℕ) (hr : Monotone r)
    {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B) [HasCokernels C] :
    sequentialLimOneMap α ≫ limOneRestriction r hr B =
      limOneRestriction r hr A ≫
        sequentialLimOneMap (Functor.whiskerLeft hr.functor.op α) := by
  apply (cancel_epi (sequentialLimOneπ A)).1
  calc
    sequentialLimOneπ A ≫ (sequentialLimOneMap α ≫ limOneRestriction r hr B) =
        sequentialProductMap α ≫
          (defectRestriction r hr B ≫ sequentialLimOneπ (hr.functor.op ⋙ B)) := by
      rw [← Category.assoc, sequentialLimOneπ_comp_map, Category.assoc,
        limOneRestriction_projection]
    _ = defectRestriction r hr A ≫
        (sequentialProductMap (Functor.whiskerLeft hr.functor.op α) ≫
          sequentialLimOneπ (hr.functor.op ⋙ B)) := by
      rw [← Category.assoc, defectRestriction_naturality, Category.assoc]
    _ = sequentialLimOneπ A ≫ (limOneRestriction r hr A ≫
        sequentialLimOneMap (Functor.whiskerLeft hr.functor.op α)) := by
      rw [← sequentialLimOneπ_comp_map, ← limOneRestriction_projection,
        Category.assoc]

/-- **Inverse initial-limit comparison is natural in arbitrary coefficients.**
For initial $e$, towers $A,B$ with limits and $\alpha:A\Rightarrow B$,
$\lim(\alpha);\iota_e^B=\iota_e^A;\lim(e\alpha)$, where
$\iota_e$ is the inverse of the existing initial-limit isomorphism.

Source: derived here.
-/
@[reassoc]
theorem initialLimitIso_inv_naturality (e : ℕᵒᵖ ⥤ ℕᵒᵖ) [e.Initial]
    {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B) [HasLimit A] [HasLimit B] :
    limMap α ≫ (initialLimitIso e B).inv =
      (initialLimitIso e A).inv ≫ limMap (Functor.whiskerLeft e α) :=
  limitRestriction_naturality e α

/-- **Forward initial-limit comparison is natural in arbitrary coefficients.**
For initial $e$, towers $A,B$ with limits and $\alpha:A\Rightarrow B$,
$\lim(e\alpha);\iota_e^{-1,B}=\iota_e^{-1,A};\lim(\alpha)$ on the
same actual chosen limit objects.

Source: derived here.
-/
@[reassoc]
theorem initialLimitIso_hom_naturality (e : ℕᵒᵖ ⥤ ℕᵒᵖ) [e.Initial]
    {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B) [HasLimit A] [HasLimit B] :
    limMap (Functor.whiskerLeft e α) ≫ (initialLimitIso e B).hom =
      (initialLimitIso e A).hom ≫ limMap α := by
  apply (cancel_epi (initialLimitIso e A).inv).1
  calc
    (initialLimitIso e A).inv ≫
        (limMap (Functor.whiskerLeft e α) ≫ (initialLimitIso e B).hom) =
        limMap α ≫ ((initialLimitIso e B).inv ≫ (initialLimitIso e B).hom) := by
      rw [← Category.assoc, ← initialLimitIso_inv_naturality, Category.assoc]
    _ = (initialLimitIso e A).inv ≫ ((initialLimitIso e A).hom ≫ limMap α) := by
      simp only [Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

end CategoryTheory.Limits.SequentialSubsequence
