/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import Mathlib.CategoryTheory.Limits.Final

/-!
# Product restriction and actual limit maps of inverse subsequences

An arbitrary functor on the opposite natural-number category selects product
coordinates. This map is natural in the original tower. Its restriction to the
actual limit is precisely the native `limit.pre` map. Initiality gives the
existing native limit isomorphism; no product exactness is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits.SequentialSubsequence

variable {C : Type u} [Category.{v} C] [HasCountableProducts C]

/-- **Restriction of the actual sequential product.**
For an inverse tower $A:\mathbb N^{\mathrm{op}}\to C$ and an index functor
$e:\mathbb N^{\mathrm{op}}\to\mathbb N^{\mathrm{op}}$, this is the map
$R_e:P_A\to P_{eA}$ with $(R_e;\pi_n)=\pi_{\operatorname{unop}(e(n))}$.
Countable products are the only structural assumption on $C$.

Source: derived here.
-/
def productRestriction (e : ℕᵒᵖ ⥤ ℕᵒᵖ) (A : ℕᵒᵖ ⥤ C) :
    sequentialProduct A ⟶ sequentialProduct (e ⋙ A) :=
  Pi.lift (fun n => Pi.π (fun m : ℕ => A.obj (op m)) (e.obj (op n)).unop)

/-- **Selected product coordinate.**
For the tower $A$, index functor $e$ and $n\in\mathbb N$,
$R_e;\pi_n=\pi_{\operatorname{unop}(e(n))}$ in $C$.

Source: derived here.
-/
@[reassoc (attr := simp)]
theorem productRestriction_π (e : ℕᵒᵖ ⥤ ℕᵒᵖ) (A : ℕᵒᵖ ⥤ C) (n : ℕ) :
    productRestriction e A ≫ Pi.π (fun n : ℕ => (e ⋙ A).obj (op n)) n =
      Pi.π (fun m : ℕ => A.obj (op m)) (e.obj (op n)).unop := by
  exact Pi.lift_comp_π _ _

/-- **Tower-coefficient naturality of product restriction.**
For $\alpha:A\Rightarrow B$, the equality
$P(\alpha);R_e^B=R_e^A;P(e\alpha)$ retains the actual product objects and
all original components of $\alpha$.

Source: derived here.
-/
@[reassoc]
theorem productRestriction_naturality (e : ℕᵒᵖ ⥤ ℕᵒᵖ)
    {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B) :
    sequentialProductMap α ≫ productRestriction e B =
      productRestriction e A ≫ sequentialProductMap (Functor.whiskerLeft e α) := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, productRestriction_π, sequentialProductMap_π,
    sequentialProductMap_π_assoc, Functor.whiskerLeft_app]

/-- **Identity index restriction.**
For $e=\mathrm{id}_{\mathbb N^{\mathrm{op}}}$ and a tower $A$,
$R_e=\mathrm{id}_{P_A}$; the products are the existing chosen products.

Source: derived here.
-/
@[simp]
theorem productRestriction_id (A : ℕᵒᵖ ⥤ C) :
    productRestriction (𝟭 ℕᵒᵖ) A = 𝟙 (sequentialProduct A) := by
  apply Pi.hom_ext
  intro n
  simp only [productRestriction_π, Category.id_comp, Functor.id_obj]

/-- **Composition of actual coordinate restrictions.**
For index functors $e,f$ and tower $A$,
$R_e^A;R_f^{eA}=R_{fe}^A:P_A\to P_{feA}$.
The iterated and composite diagrams have the same definitionally chosen object family.

Source: derived here.
-/
@[reassoc]
theorem productRestriction_comp (e f : ℕᵒᵖ ⥤ ℕᵒᵖ) (A : ℕᵒᵖ ⥤ C) :
    productRestriction e A ≫ productRestriction f (e ⋙ A) =
      productRestriction (f ⋙ e) A := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, productRestriction_π, Functor.comp_obj]

/-- **Actual limit restriction agrees with product restriction.**
When the original tower $A$ and its restriction $eA$ have limits,
$L_A;R_e=\operatorname{limit.pre}(A,e);L_{eA}$, where
$L_A:\lim A\to P_A$ is the original native sequential-limit inclusion.

Source: derived here.
-/
@[reassoc]
theorem limitToProduct_restriction (e : ℕᵒᵖ ⥤ ℕᵒᵖ) (A : ℕᵒᵖ ⥤ C)
    [HasLimit A] [HasLimit (e ⋙ A)] :
    sequentialLimitToProduct A ≫ productRestriction e A =
      limit.pre A e ≫ sequentialLimitToProduct (e ⋙ A) := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, productRestriction_π, sequentialLimitToProduct_π,
    sequentialLimitToProduct_π_assoc, limit.pre_π]

/-- **Coefficient square on the original limit objects.**
For $\alpha:A\Rightarrow B$, with limits for $A,B,eA,eB$,
$\lim(\alpha);\operatorname{pre}_e^B=\operatorname{pre}_e^A;\lim(e\alpha)$.
No limit-preservation assumption on a coefficient functor is introduced.

Source: derived here.
-/
@[reassoc]
theorem limitRestriction_naturality (e : ℕᵒᵖ ⥤ ℕᵒᵖ)
    {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B)
    [HasLimit A] [HasLimit B] [HasLimit (e ⋙ A)] [HasLimit (e ⋙ B)] :
    limMap α ≫ limit.pre B e =
      limit.pre A e ≫ limMap (Functor.whiskerLeft e α) := by
  apply limit.hom_ext
  intro n
  simp only [Category.assoc, limit.pre_π, limit.pre_π_assoc, limMap_π,
    limMap_π_assoc, Functor.whiskerLeft_app]

/-- **Initial subsequences preserve the actual chosen limit.**
If the index functor $e$ is initial and the tower $A$ has a limit, the native
comparison gives $\lim(eA)\cong\lim A$. This is the native
$\operatorname{Initial.limitIso}(e,A)$ on the same diagrams and limit objects.

Source: derived here.
-/
def initialLimitIso (e : ℕᵒᵖ ⥤ ℕᵒᵖ) [e.Initial]
    (A : ℕᵒᵖ ⥤ C) [HasLimit A] : limit (e ⋙ A) ≅ limit A :=
  Functor.Initial.limitIso e A

/-- **Inverse initial comparison is the original restriction map.**
For an initial $e$ and a tower $A$ with a limit,
$(\operatorname{initialLimitIso}(e,A))^{-1}=\operatorname{limit.pre}(A,e)$.

Source: derived here.
-/
@[simp]
theorem initialLimitIso_inv (e : ℕᵒᵖ ⥤ ℕᵒᵖ) [e.Initial]
    (A : ℕᵒᵖ ⥤ C) [HasLimit A] :
    (initialLimitIso e A).inv = limit.pre A e := rfl

/-- **Forward initial comparison retains every selected cone leg.**
For an initial $e$, a tower $A$ with a limit and $n\in\mathbb N$,
$\operatorname{initialLimitIso}(e,A).\mathrm{hom};\pi_{e(n)}=\pi_n$.

Source: derived here.
-/
@[reassoc (attr := simp)]
theorem initialLimitIso_hom_π (e : ℕᵒᵖ ⥤ ℕᵒᵖ) [e.Initial]
    (A : ℕᵒᵖ ⥤ C) [HasLimit A] (n : ℕ) :
    (initialLimitIso e A).hom ≫ limit.π A (e.obj (op n)) =
      limit.π (e ⋙ A) (op n) := by
  exact limit.inv_pre_π A e (op n)

end CategoryTheory.Limits.SequentialSubsequence
