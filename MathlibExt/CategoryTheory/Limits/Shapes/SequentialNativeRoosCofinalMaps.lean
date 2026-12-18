/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosOriginalComponents
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceFiniteComposition
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCofinalBackChoiceHomotopy

/-!
# Actual native original Roos cochain maps of monotone subsequences and back choices

The original restriction and finite-defect maps give an actual cochain
map between the native Roos doubles. The already public product and
defect back-maps give the reverse cochain map. Native term Isos identify
their original product readouts; no cofinal or inverse conclusion is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open CategoryTheory.Limits.SequentialSubsequence

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasCountableProducts C]

/-- **The original product back-map has its actual bonding-coordinate characteristic.**
Here $C$ has countable products, $A$ is an inverse sequence, $s,t$ are monotone and
$h_n:n\le s(t(n))$. For $B=s^*A$,
$R_{\mathrm{back},s,t};\pi_n^A=\pi_{t(n)}^B;A(s(t(n))\to n)$.

Source: derived here.
-/
@[reassoc]
theorem nativeCofinalProductBack_projection (s t : ℕ → ℕ)
    (hs : Monotone s) (ht : Monotone t) (h : ∀ n, n ≤ s (t n))
    (A : ℕᵒᵖ ⥤ C) (n : ℕ) :
    cofinalProductBack s t hs ht h A ≫ Pi.π (fun n : ℕ => A.obj (op n)) n =
      Pi.π (fun n : ℕ => (hs.functor.op ⋙ A).obj (op n)) (t n) ≫
        bonding A n (s (t n)) (h n) := by
  simp only [cofinalProductBack, Category.assoc, sequentialProductMap_π,
    towerRefinement_app, productRestriction_π_assoc]

/-- **Actual native cochain map of an original monotone subsequence.**
Here $C$ is preadditive with a zero object and countable products,
$A:\mathbb N^{\mathrm{op}}\to C$, $s:\mathbb N\to\mathbb N$ is monotone and
$B=s^*A$. The native map $\rho_s:\mathcal R(A)\to\mathcal R(B)$ has original
product components $R_s$ and $Q_s$, with their actual finite-defect square.

Source: derived here.
-/
def nativeRoosRestriction (s : ℕ → ℕ) (hs : Monotone s) (A : ℕᵒᵖ ⥤ C) :
    originalRoosComplex A ⟶ originalRoosComplex (hs.functor.op ⋙ A) :=
  HomologicalComplex.mkHomFromDouble
    (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide : (0 : ℤ) ≠ 1)
    (productRestriction hs.functor.op A ≫ (originalRoosTermZero (hs.functor.op ⋙ A)).inv)
    (defectRestriction s hs A ≫ (originalRoosTermOne (hs.functor.op ⋙ A)).inv)
    (by
      simpa only [originalRoosComplex_d, Category.assoc, Iso.inv_hom_id_assoc] using
        congrArg (fun q => q ≫ (originalRoosTermOne (hs.functor.op ⋙ A)).inv)
          (difference_defectRestriction s hs A).symm)
    (by
      intro k hk
      rw [originalRoosComplex_d_zero_source (hs.functor.op ⋙ A) 1 k (by decide), comp_zero])

/-- **Original degree-zero readout of the actual native subsequence map.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,s,B,\rho_s$ have the preceding data. Then $R_{\rho_s}=R_s$ on the actual products.

Source: derived here.
-/
@[simp]
theorem nativeRoosRestriction_read_zero (s : ℕ → ℕ) (hs : Monotone s) (A : ℕᵒᵖ ⥤ C) :
    originalRoosReadZero (nativeRoosRestriction s hs A) = productRestriction hs.functor.op A := by
  simp only [originalRoosReadZero, nativeRoosRestriction,
    HomologicalComplex.mkHomFromDouble_f₀, originalRoosTermZero, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- **Original degree-one readout of the actual native subsequence map.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,s,B,\rho_s$ have the preceding data. Then $Q_{\rho_s}=Q_s$, with the original
finite-defect product map rather than coordinate restriction in degree one.

Source: derived here.
-/
@[simp]
theorem nativeRoosRestriction_read_one (s : ℕ → ℕ) (hs : Monotone s) (A : ℕᵒᵖ ⥤ C) :
    originalRoosReadOne (nativeRoosRestriction s hs A) = defectRestriction s hs A := by
  simp only [originalRoosReadOne, nativeRoosRestriction,
    HomologicalComplex.mkHomFromDouble_f₁, originalRoosTermOne, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- **Actual native cochain back-map of an original cofinal upper schedule.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,s$ have the preceding data, $t:\mathbb N\to\mathbb N$ is monotone and
$h_n:n\le s(t(n))$. The already public original product and defect back-maps give
$\beta_{s,t}:\mathcal R(s^*A)\to\mathcal R(A)$, with both native squares earned.

Source: derived here.
-/
def nativeRoosBack (s t : ℕ → ℕ) (hs : Monotone s) (ht : Monotone t)
    (h : ∀ n, n ≤ s (t n)) (A : ℕᵒᵖ ⥤ C) :
    originalRoosComplex (hs.functor.op ⋙ A) ⟶ originalRoosComplex A :=
  HomologicalComplex.mkHomFromDouble
    (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide : (0 : ℤ) ≠ 1)
    (cofinalProductBack s t hs ht h A ≫ (originalRoosTermZero A).inv)
    (cofinalDefectBack s t hs ht h A ≫ (originalRoosTermOne A).inv)
    (by
      simpa only [originalRoosComplex_d, Category.assoc, Iso.inv_hom_id_assoc] using
        congrArg (fun q => q ≫ (originalRoosTermOne A).inv)
          (difference_cofinalDefectBack s t hs ht h A).symm)
    (by
      intro k hk
      rw [originalRoosComplex_d_zero_source A 1 k (by decide), comp_zero])

/-- **The native cochain back-map retains the original degree-zero back-map.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,s,t,h,\beta_{s,t}$ have the preceding data. Then
$R_{\beta_{s,t}}=R_{\mathrm{back},s,t}$ on the actual original products.

Source: derived here.
-/
@[simp]
theorem nativeRoosBack_read_zero (s t : ℕ → ℕ) (hs : Monotone s) (ht : Monotone t)
    (h : ∀ n, n ≤ s (t n)) (A : ℕᵒᵖ ⥤ C) :
    originalRoosReadZero (nativeRoosBack s t hs ht h A) = cofinalProductBack s t hs ht h A := by
  simp only [originalRoosReadZero, nativeRoosBack, HomologicalComplex.mkHomFromDouble_f₀,
    originalRoosTermZero, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id, Category.id_comp]

/-- **The native cochain back-map retains the original degree-one back-map.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,s,t,h,\beta_{s,t}$ have the preceding data. Then
$Q_{\beta_{s,t}}=Q_{\mathrm{back},s,t}$ on the actual original defect products.

Source: derived here.
-/
@[simp]
theorem nativeRoosBack_read_one (s t : ℕ → ℕ) (hs : Monotone s) (ht : Monotone t)
    (h : ∀ n, n ≤ s (t n)) (A : ℕᵒᵖ ⥤ C) :
    originalRoosReadOne (nativeRoosBack s t hs ht h A) = cofinalDefectBack s t hs ht h A := by
  simp only [originalRoosReadOne, nativeRoosBack, HomologicalComplex.mkHomFromDouble_f₁,
    originalRoosTermOne, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id, Category.id_comp]

/-- **The actual native identity subsequence map is the native complex identity.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C$ has the preceding hypotheses and $A$ is an inverse sequence. Then
$\rho_{\mathrm{id}}=1_{\mathcal R(A)}$, proved from both actual original product readouts.

Source: derived here.
-/
theorem nativeRoosRestriction_id (A : ℕᵒᵖ ⥤ C) :
    nativeRoosRestriction id monotone_id A = 𝟙 (originalRoosComplex A) := by
  apply originalRoosRead_faithful
  · simp only [nativeRoosRestriction_read_zero, originalRoosReadZero_id,
      productRestriction_id]
  · simp only [nativeRoosRestriction_read_one, originalRoosReadOne_id,
      defectRestriction_id]

/-- **Actual native original subsequence cochain maps compose in the original schedule order.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A$ have the preceding data and $s,t$ are monotone. Then
$\rho_s^A;\rho_t^{s^*A}=\rho_{s\circ t}^A$, with actual original product and finite-defect maps.

Source: derived here.
-/
theorem nativeRoosRestriction_comp (s t : ℕ → ℕ) (hs : Monotone s) (ht : Monotone t)
    (A : ℕᵒᵖ ⥤ C) :
    nativeRoosRestriction s hs A ≫ nativeRoosRestriction t ht (hs.functor.op ⋙ A) =
      nativeRoosRestriction (s ∘ t) (hs.comp ht) A := by
  apply originalRoosRead_faithful
  · simp only [originalRoosReadZero_comp, nativeRoosRestriction_read_zero,
      productRestriction_comp]
  · simp only [originalRoosReadOne_comp, nativeRoosRestriction_read_one,
      defectRestriction_comp]

/-- **Actual original native subsequence maps are natural in arbitrary tower coefficients.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C$ has the preceding hypotheses, $s$ is monotone and $f:A\to B$ is an actual
inverse-sequence map. Then $\mathcal R(f);\rho_s^B=\rho_s^A;\mathcal R(s^*f)$.

Source: derived here.
-/
theorem nativeRoosRestriction_naturality (s : ℕ → ℕ) (hs : Monotone s)
    {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B) :
    originalRoosComplexMap f ≫ nativeRoosRestriction s hs B =
      nativeRoosRestriction s hs A ≫
        originalRoosComplexMap (Functor.whiskerLeft hs.functor.op f) := by
  apply originalRoosRead_faithful
  · simp only [originalRoosReadZero_comp, originalRoosReadZero_coefficient,
      nativeRoosRestriction_read_zero, productRestriction_naturality]
  · simp only [originalRoosReadOne_comp, originalRoosReadOne_coefficient,
      nativeRoosRestriction_read_one, defectRestriction_naturality]

end CategoryTheory.Limits
