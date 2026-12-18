/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCofinalBackChoiceHomotopy

/-!
# Original finite Roos comparisons from actual indexed coefficient maps

A given map between two resampled inverse sequences is transported to the
original product/difference diagrams. The map on cokernels is characterized by
the original finite defect map, and upper-schedule choices are connected by
explicit finite homotopies before taking cokernels.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits.SequentialSubsequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]

/-- **Original degree-zero transfer of an indexed coefficient.**

Here $C$ is preadditive with countable products and $A,B:\mathbb N^{\mathrm{op}}\to C$ are
inverse sequences.
For inverse sequences $A,B$ in $C$, monotone $r,s,t$ with $n\le s(t(n))$,
and an actual map $f:r^*A\to s^*B$, put
$R_f=R_r^A;P(f);R_{\mathrm{back},t}^B:P(A)\to P(B)$.

Source: derived here.
-/
def indexedCofinalProductMap (r s t : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (h : ∀ n, n ≤ s (t n)) {A B : ℕᵒᵖ ⥤ C}
    (f : hr.functor.op ⋙ A ⟶ hs.functor.op ⋙ B) :
    sequentialProduct A ⟶ sequentialProduct B :=
  productRestriction hr.functor.op A ≫ sequentialProductMap f ≫
    cofinalProductBack s t hs ht h B

/-- **Original degree-one transfer of an indexed coefficient.**

Here $C$ is preadditive with countable products and $A,B:\mathbb N^{\mathrm{op}}\to C$ are
inverse sequences.
For $C,A,B,r,s,t,h,f$ above, put
$Q_f=Q_r^A;P(f);Q_{\mathrm{back},t}^B:P(A)\to P(B)$.
The actual finite defect sums, rather than coordinate restriction, occur in degree one.

Source: derived here.
-/
def indexedCofinalDefectMap (r s t : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (h : ∀ n, n ≤ s (t n)) {A B : ℕᵒᵖ ⥤ C}
    (f : hr.functor.op ⋙ A ⟶ hs.functor.op ⋙ B) :
    sequentialProduct A ⟶ sequentialProduct B :=
  defectRestriction r hr A ≫ sequentialProductMap f ≫
    cofinalDefectBack s t hs ht h B

/-- **The actual indexed coefficient preserves the original difference square.**

Here $C$ is preadditive with countable products and $A,B:\mathbb N^{\mathrm{op}}\to C$ are
inverse sequences.
For monotone $r,s$ and a given $f:r^*A\to s^*B$,
$D_A;(Q_r;P(f))=(R_r;P(f));D_{s^*B}$.
This uses only the original finite comparison and naturality of the given $f$.

Source: derived here.
-/
theorem indexedCoefficient_difference (r s : ℕ → ℕ) (hr : Monotone r)
    (hs : Monotone s) {A B : ℕᵒᵖ ⥤ C}
    (f : hr.functor.op ⋙ A ⟶ hs.functor.op ⋙ B) :
    sequentialDifference A ≫ (defectRestriction r hr A ≫ sequentialProductMap f) =
      (productRestriction hr.functor.op A ≫ sequentialProductMap f) ≫
        sequentialDifference (hs.functor.op ⋙ B) := by
  calc
    sequentialDifference A ≫ (defectRestriction r hr A ≫ sequentialProductMap f) =
        productRestriction hr.functor.op A ≫
          (sequentialDifference (hr.functor.op ⋙ A) ≫ sequentialProductMap f) := by
      rw [← Category.assoc, difference_defectRestriction, Category.assoc]
    _ = productRestriction hr.functor.op A ≫
        (sequentialProductMap f ≫ sequentialDifference (hs.functor.op ⋙ B)) := by
      rw [← sequentialDifference_naturality]
    _ = (productRestriction hr.functor.op A ≫ sequentialProductMap f) ≫
        sequentialDifference (hs.functor.op ⋙ B) := (Category.assoc _ _ _).symm

/-- **The two transferred original maps form the full difference square.**

Here $C$ is preadditive with countable products and $A,B:\mathbb N^{\mathrm{op}}\to C$ are
inverse sequences.
For $C,A,B,r,s,t,h,f$ above, $D_A;Q_f=R_f;D_B$.

Source: derived here.
-/
theorem indexedCofinal_difference (r s t : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (h : ∀ n, n ≤ s (t n)) {A B : ℕᵒᵖ ⥤ C}
    (f : hr.functor.op ⋙ A ⟶ hs.functor.op ⋙ B) :
    sequentialDifference A ≫ indexedCofinalDefectMap r s t hr hs ht h f =
      indexedCofinalProductMap r s t hr hs ht h f ≫ sequentialDifference B := by
  suffices he : sequentialDifference A ≫
      ((defectRestriction r hr A ≫ sequentialProductMap f) ≫
        cofinalDefectBack s t hs ht h B) =
    ((productRestriction hr.functor.op A ≫ sequentialProductMap f) ≫
      cofinalProductBack s t hs ht h B) ≫ sequentialDifference B by
    simpa only [indexedCofinalDefectMap, indexedCofinalProductMap, Category.assoc] using he
  calc
    sequentialDifference A ≫
        ((defectRestriction r hr A ≫ sequentialProductMap f) ≫
          cofinalDefectBack s t hs ht h B) =
        (productRestriction hr.functor.op A ≫ sequentialProductMap f) ≫
          (sequentialDifference (hs.functor.op ⋙ B) ≫
            cofinalDefectBack s t hs ht h B) := by
      rw [← Category.assoc, indexedCoefficient_difference, Category.assoc]
    _ = (productRestriction hr.functor.op A ≫ sequentialProductMap f) ≫
        (cofinalProductBack s t hs ht h B ≫ sequentialDifference B) := by
      rw [difference_cofinalDefectBack]
    _ = ((productRestriction hr.functor.op A ≫ sequentialProductMap f) ≫
        cofinalProductBack s t hs ht h B) ≫ sequentialDifference B :=
      (Category.assoc _ _ _).symm

/-- **Actual finite homotopy of indexed transfers under two back choices.**

Here $C$ is preadditive with countable products and $A,B:\mathbb N^{\mathrm{op}}\to C$ are
inverse sequences.
For $f:r^*A\to s^*B$ and monotone upper schedules $t,u$, the original map is
$K_f=Q_r^A;P(f);K_{t,u}^B:P(A)\to P(B)$.

Source: derived here.
-/
def indexedCofinalChoiceHomotopy (r s t u : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t) (hu : Monotone u)
    (htB : ∀ n, n ≤ s (t n)) (huB : ∀ n, n ≤ s (u n))
    {A B : ℕᵒᵖ ⥤ C} (f : hr.functor.op ⋙ A ⟶ hs.functor.op ⋙ B) :
    sequentialProduct A ⟶ sequentialProduct B :=
  defectRestriction r hr A ≫ sequentialProductMap f ≫
    cofinalBackChoiceHomotopy s t u hs ht hu htB huB B

/-- **Degree-zero equation of the transferred finite choice homotopy.**

Here $C$ is preadditive with countable products and $A,B:\mathbb N^{\mathrm{op}}\to C$ are
inverse sequences.
For $C,A,B,r,s,t,u,f$ and the original upper bounds above,
$D_A;K_f=R_{f,u}-R_{f,t}$.

Source: derived here.
-/
theorem indexedCofinalChoiceHomotopy_left (r s t u : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t) (hu : Monotone u)
    (htB : ∀ n, n ≤ s (t n)) (huB : ∀ n, n ≤ s (u n))
    {A B : ℕᵒᵖ ⥤ C} (f : hr.functor.op ⋙ A ⟶ hs.functor.op ⋙ B) :
    sequentialDifference A ≫ indexedCofinalChoiceHomotopy r s t u hr hs ht hu htB huB f =
      indexedCofinalProductMap r s u hr hs hu huB f -
        indexedCofinalProductMap r s t hr hs ht htB f := by
  suffices he : sequentialDifference A ≫
      ((defectRestriction r hr A ≫ sequentialProductMap f) ≫
        cofinalBackChoiceHomotopy s t u hs ht hu htB huB B) =
      indexedCofinalProductMap r s u hr hs hu huB f -
        indexedCofinalProductMap r s t hr hs ht htB f by
    simpa only [indexedCofinalChoiceHomotopy, Category.assoc] using he
  rw [← Category.assoc, indexedCoefficient_difference, Category.assoc,
    cofinalBackChoiceHomotopy_left, Preadditive.comp_sub]
  simp only [indexedCofinalProductMap, Category.assoc]

/-- **Degree-one equation of the transferred finite choice homotopy.**

Here $C$ is preadditive with countable products and $A,B:\mathbb N^{\mathrm{op}}\to C$ are
inverse sequences.
For $C,A,B,r,s,t,u,f$ and the original upper bounds above,
$K_f;D_B=Q_{f,u}-Q_{f,t}$.

Source: derived here.
-/
theorem indexedCofinalChoiceHomotopy_right (r s t u : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t) (hu : Monotone u)
    (htB : ∀ n, n ≤ s (t n)) (huB : ∀ n, n ≤ s (u n))
    {A B : ℕᵒᵖ ⥤ C} (f : hr.functor.op ⋙ A ⟶ hs.functor.op ⋙ B) :
    indexedCofinalChoiceHomotopy r s t u hr hs ht hu htB huB f ≫ sequentialDifference B =
      indexedCofinalDefectMap r s u hr hs hu huB f -
        indexedCofinalDefectMap r s t hr hs ht htB f := by
  suffices he : ((defectRestriction r hr A ≫ sequentialProductMap f) ≫
      cofinalBackChoiceHomotopy s t u hs ht hu htB huB B) ≫ sequentialDifference B =
      indexedCofinalDefectMap r s u hr hs hu huB f -
        indexedCofinalDefectMap r s t hr hs ht htB f by
    simpa only [indexedCofinalChoiceHomotopy, Category.assoc] using he
  rw [Category.assoc, cofinalBackChoiceHomotopy_right, Preadditive.comp_sub]
  simp only [indexedCofinalDefectMap, Category.assoc]

section Cokernels

variable [HasCokernels C]

/-- **The actual cokernel map of an indexed coefficient.**

Here $C$ is preadditive with countable products and $A,B:\mathbb N^{\mathrm{op}}\to C$ are
inverse sequences. Cokernels in $C$ are also assumed.
For $C,A,B,r,s,t,h,f$ above with cokernels, the original map is
$\lambda_f=\lambda_r^A;L^1(f);\operatorname{back}_{s,t}^B:L^1(A)\to L^1(B)$.

Source: derived here.
-/
def indexedCofinalLimOneMap (r s t : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (h : ∀ n, n ≤ s (t n)) {A B : ℕᵒᵖ ⥤ C}
    (f : hr.functor.op ⋙ A ⟶ hs.functor.op ⋙ B) :
    sequentialLimOne A ⟶ sequentialLimOne B :=
  limOneRestriction r hr A ≫ sequentialLimOneMap f ≫ cofinalLimOneBack s t hs ht h B

/-- **The actual cokernel transfer retains its original finite projection equation.**

Here $C$ is preadditive with countable products and $A,B:\mathbb N^{\mathrm{op}}\to C$ are
inverse sequences. Cokernels in $C$ are also assumed.
For $C,A,B,r,s,t,h,f$ above, $\pi_A;\lambda_f=Q_f;\pi_B$.

Source: derived here.
-/
theorem indexedCofinalLimOneMap_projection (r s t : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (h : ∀ n, n ≤ s (t n)) {A B : ℕᵒᵖ ⥤ C}
    (f : hr.functor.op ⋙ A ⟶ hs.functor.op ⋙ B) :
    sequentialLimOneπ A ≫ indexedCofinalLimOneMap r s t hr hs ht h f =
      indexedCofinalDefectMap r s t hr hs ht h f ≫ sequentialLimOneπ B := by
  change sequentialLimOneπ A ≫
      (limOneRestriction r hr A ≫ sequentialLimOneMap f ≫
        cofinalLimOneBack s t hs ht h B) =
    (defectRestriction r hr A ≫ sequentialProductMap f ≫
      cofinalDefectBack s t hs ht h B) ≫ sequentialLimOneπ B
  calc
    sequentialLimOneπ A ≫
        (limOneRestriction r hr A ≫ sequentialLimOneMap f ≫
          cofinalLimOneBack s t hs ht h B) =
        ((sequentialLimOneπ A ≫ limOneRestriction r hr A) ≫ sequentialLimOneMap f) ≫
          cofinalLimOneBack s t hs ht h B := by simp only [Category.assoc]
    _ = ((defectRestriction r hr A ≫ sequentialLimOneπ (hr.functor.op ⋙ A)) ≫
        sequentialLimOneMap f) ≫ cofinalLimOneBack s t hs ht h B := by
      rw [limOneRestriction_projection]
    _ = (defectRestriction r hr A ≫
        (sequentialLimOneπ (hr.functor.op ⋙ A) ≫ sequentialLimOneMap f)) ≫
          cofinalLimOneBack s t hs ht h B := by simp only [Category.assoc]
    _ = (defectRestriction r hr A ≫
        (sequentialProductMap f ≫ sequentialLimOneπ (hs.functor.op ⋙ B))) ≫
          cofinalLimOneBack s t hs ht h B := by rw [sequentialLimOneπ_comp_map]
    _ = (defectRestriction r hr A ≫ sequentialProductMap f) ≫
        (sequentialLimOneπ (hs.functor.op ⋙ B) ≫ cofinalLimOneBack s t hs ht h B) := by
      simp only [Category.assoc]
    _ = (defectRestriction r hr A ≫ sequentialProductMap f) ≫
        (cofinalDefectBack s t hs ht h B ≫ sequentialLimOneπ B) := by
      rw [cofinalDefectBack_projection]
    _ = (defectRestriction r hr A ≫ sequentialProductMap f ≫
        cofinalDefectBack s t hs ht h B) ≫ sequentialLimOneπ B := by
      simp only [Category.assoc]

/-- **The cokernel transfer is independent of the actual upper back-schedule.**

Here $C$ is preadditive with countable products and $A,B:\mathbb N^{\mathrm{op}}\to C$ are
inverse sequences. Cokernels in $C$ are also assumed.
For $C,A,B,r,s,t,u,f$ with the original upper bounds, the two maps
$\lambda_{f,t}$ and $\lambda_{f,u}$ on the actual original cokernels agree.

Source: derived here.
-/
theorem indexedCofinalLimOneMap_choice (r s t u : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t) (hu : Monotone u)
    (htB : ∀ n, n ≤ s (t n)) (huB : ∀ n, n ≤ s (u n))
    {A B : ℕᵒᵖ ⥤ C} (f : hr.functor.op ⋙ A ⟶ hs.functor.op ⋙ B) :
    indexedCofinalLimOneMap r s t hr hs ht htB f =
      indexedCofinalLimOneMap r s u hr hs hu huB f := by
  simp only [indexedCofinalLimOneMap]
  rw [cofinalLimOneBack_choice s t u hs ht hu (fun n => ⟨t n, htB n⟩) htB huB]

/-- **Original coefficient maps are recovered without altering their indices.**

Here $C$ is preadditive with countable products and $A,B:\mathbb N^{\mathrm{op}}\to C$ are
inverse sequences. Cokernels in $C$ are also assumed.
For $\alpha:A\to B$, monotone $r,t$ with $n\le r(t(n))$, the actual indexed
map of $r^*\alpha$ is $L^1(\alpha)$ on the original cokernels.

Source: derived here.
-/
theorem indexedCofinalLimOneMap_recovery (r t : ℕ → ℕ)
    (hr : Monotone r) (ht : Monotone t) (h : ∀ n, n ≤ r (t n))
    {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B) :
    indexedCofinalLimOneMap r r t hr hr ht h (Functor.whiskerLeft hr.functor.op α) =
      sequentialLimOneMap α := by
  rw [indexedCofinalLimOneMap, ← Category.assoc, ← limOneRestriction_naturality,
    Category.assoc, cofinalLimOneBack_left, Category.comp_id]

/-- **Cofinal transport equals the actual comparison through the two original Isos.**

Here $C$ is preadditive with countable products and $A,B:\mathbb N^{\mathrm{op}}\to C$ are
inverse sequences. Cokernels in $C$ are also assumed.
For monotone cofinal $r,s$ and $f:r^*A\to s^*B$, the map is
$e_A^r;L^1(f);(e_B^s)^{-1}$ for every actual upper target back-schedule.

Source: derived here.
-/
theorem indexedCofinalLimOneMap_transport (r s t : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (hcr : ∀ n, ∃ k, n ≤ r k) (hcs : ∀ n, ∃ k, n ≤ s k)
    (h : ∀ n, n ≤ s (t n)) {A B : ℕᵒᵖ ⥤ C}
    (f : hr.functor.op ⋙ A ⟶ hs.functor.op ⋙ B) :
    indexedCofinalLimOneMap r s t hr hs ht h f =
      (cofinalLimOneIso r hr hcr A).hom ≫ sequentialLimOneMap f ≫
        (cofinalLimOneIso s hs hcs B).inv := by
  simpa only [indexedCofinalLimOneMap, cofinalLimOneIso_hom] using
    congrArg (fun b => limOneRestriction r hr A ≫ sequentialLimOneMap f ≫ b)
      (cofinalLimOneBack_eq_inv s t hs ht hcs h B)

/-- **Native original short-complex map of an indexed coefficient.**

Here $C$ is preadditive with countable products and $A,B:\mathbb N^{\mathrm{op}}\to C$ are
inverse sequences. Cokernels in $C$ are also assumed.
For $C,A,B,r,s,t,h,f$ with cokernels, the original product/difference/cokernel
diagrams have the three transferred components $R_f,Q_f,\lambda_f$.

Source: derived here.
-/
def indexedCofinalShortComplexMap (r s t : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (h : ∀ n, n ≤ s (t n)) {A B : ℕᵒᵖ ⥤ C}
    (f : hr.functor.op ⋙ A ⟶ hs.functor.op ⋙ B) :
    ShortComplex.mk (sequentialDifference A) (sequentialLimOneπ A)
        (sequentialDifference_comp_limOneπ A) ⟶
      ShortComplex.mk (sequentialDifference B) (sequentialLimOneπ B)
        (sequentialDifference_comp_limOneπ B) :=
  ShortComplex.homMk (indexedCofinalProductMap r s t hr hs ht h f)
    (indexedCofinalDefectMap r s t hr hs ht h f)
    (indexedCofinalLimOneMap r s t hr hs ht h f)
    (indexedCofinal_difference r s t hr hs ht h f).symm
    (indexedCofinalLimOneMap_projection r s t hr hs ht h f).symm

/-- **Native finite homotopy between indexed maps from different back choices.**

Here $C$ is preadditive with countable products and $A,B:\mathbb N^{\mathrm{op}}\to C$ are
inverse sequences. Cokernels in $C$ are also assumed.
For $C,A,B,r,s,t,u,f$ with cokernels and the original bounds, the two original
three-component maps are homotopic with actual $h_1=K_f$ and the other fields zero.

Source: derived here.
-/
def indexedCofinalShortComplexChoiceHomotopy (r s t u : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t) (hu : Monotone u)
    (htB : ∀ n, n ≤ s (t n)) (huB : ∀ n, n ≤ s (u n))
    {A B : ℕᵒᵖ ⥤ C} (f : hr.functor.op ⋙ A ⟶ hs.functor.op ⋙ B) :
    ShortComplex.Homotopy (indexedCofinalShortComplexMap r s u hr hs hu huB f)
      (indexedCofinalShortComplexMap r s t hr hs ht htB f) where
  h₀ := 0
  h₀_f := zero_comp
  h₁ := indexedCofinalChoiceHomotopy r s t u hr hs ht hu htB huB f
  h₂ := 0
  h₃ := 0
  g_h₃ := comp_zero
  comm₁ := by
    change indexedCofinalProductMap r s u hr hs hu huB f =
      sequentialDifference A ≫ indexedCofinalChoiceHomotopy r s t u hr hs ht hu htB huB f +
        0 + indexedCofinalProductMap r s t hr hs ht htB f
    rw [indexedCofinalChoiceHomotopy_left]
    abel
  comm₂ := by
    change indexedCofinalDefectMap r s u hr hs hu huB f =
      sequentialLimOneπ A ≫ 0 +
        indexedCofinalChoiceHomotopy r s t u hr hs ht hu htB huB f ≫ sequentialDifference B +
          indexedCofinalDefectMap r s t hr hs ht htB f
    rw [comp_zero, zero_add, indexedCofinalChoiceHomotopy_right]
    abel
  comm₃ := by
    change indexedCofinalLimOneMap r s u hr hs hu huB f =
      0 + 0 ≫ sequentialLimOneπ B + indexedCofinalLimOneMap r s t hr hs ht htB f
    simp only [zero_comp, zero_add]
    exact (indexedCofinalLimOneMap_choice r s t u hr hs ht hu htB huB f).symm

end Cokernels

end CategoryTheory.Limits.SequentialSubsequence
