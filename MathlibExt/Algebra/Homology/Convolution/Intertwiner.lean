/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Convolution.Differential

/-!
# Degree-zero intertwiners between raw twisting cochains

The mixed operator has different degree-one cochains on its two sides. Its
product rule composes actual intertwiner equations. Such an equation also
intertwines the two curvatures, without a Maurer–Cartan assumption on either
twisting cochain.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u v w

namespace CochainComplex.Convolution

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasZeroObject V]
  [MonoidalCategory V] [MonoidalPreadditive V]
  {C A : CochainComplex V ℤ}
  [∀ (X Y : GradedObject ℤ V), GradedObject.HasTensor X Y]
  [∀ (X : V), PreservesColimit (Functor.empty.{0} V)
    ((curriedTensor V).obj X)]
  [∀ (X : V), PreservesColimit (Functor.empty.{0} V)
    ((curriedTensor V).flip.obj X)]
  [∀ (W X Y Z : GradedObject ℤ V), GradedObject.HasTensor₄ObjExt W X Y Z]
  [∀ (X Y Z : GradedObject ℤ V), GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ (X Y Z : GradedObject ℤ V), GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [MonObj A] [ComonObj C]

/-- The raw mixed operator, with target twist σ and source twist τ. -/
def mixedTwistedDifferential {n : ℤ} (σ τ : HomComplex.Cochain C A 1)
    (f : HomComplex.Cochain C A n) : HomComplex.Cochain C A (n + 1) :=
  HomComplex.δ n (n + 1) f +
    cast (congrArg (HomComplex.Cochain C A) (add_comm (1 : ℤ) n)) (conv σ f) -
    n.negOnePow • conv f τ

/-- Equal source and target twists recover the original raw operator. -/
theorem mixedTwistedDifferential_self {n : ℤ} (τ : HomComplex.Cochain C A 1)
    (f : HomComplex.Cochain C A n) :
    mixedTwistedDifferential τ τ f = twistedDifferential τ f := rfl

private theorem cochainCast_v {a b : ℤ} (h : a = b)
    (f : HomComplex.Cochain C A a) (r s : ℤ) (hrs : r + b = s) :
    (cast (congrArg (HomComplex.Cochain C A) h) f).v r s hrs =
      f.v r s (by omega) := by
  subst h
  rfl

private theorem cochainCast_zero {a b : ℤ} (h : a = b) :
    cast (congrArg (HomComplex.Cochain C A) h)
      (0 : HomComplex.Cochain C A a) = (0 : HomComplex.Cochain C A b) := by
  subst h
  rfl

private theorem convCast_left {a b n : ℤ} (h : a = b)
    (f : HomComplex.Cochain C A a) (g : HomComplex.Cochain C A n) :
    conv (cast (congrArg (HomComplex.Cochain C A) h) f) g =
      cast (congrArg (HomComplex.Cochain C A) (congrArg (· + n) h)) (conv f g) := by
  subst h
  rfl

private theorem convCast_right {m a b : ℤ} (h : a = b)
    (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A a) :
    conv f (cast (congrArg (HomComplex.Cochain C A) h) g) =
      cast (congrArg (HomComplex.Cochain C A) (congrArg (m + ·) h)) (conv f g) := by
  subst h
  rfl

private theorem conv_neg_left {m n : ℤ} (f : HomComplex.Cochain C A m)
    (g : HomComplex.Cochain C A n) : conv (-f) g = -conv f g := by
  apply eq_neg_of_add_eq_zero_left
  rw [← conv_add_left, neg_add_cancel, conv_zero_left]

private theorem conv_neg_right {m n : ℤ} (f : HomComplex.Cochain C A m)
    (g : HomComplex.Cochain C A n) : conv f (-g) = -conv f g := by
  apply eq_neg_of_add_eq_zero_left
  rw [← conv_add_right, neg_add_cancel, conv_zero_right]

private theorem conv_sub_left {m n : ℤ} (f g : HomComplex.Cochain C A m)
    (h : HomComplex.Cochain C A n) : conv (f - g) h = conv f h - conv g h := by
  rw [sub_eq_add_neg, conv_add_left, conv_neg_left, sub_eq_add_neg]

private theorem conv_sub_right {m n : ℤ} (f : HomComplex.Cochain C A m)
    (g h : HomComplex.Cochain C A n) : conv f (g - h) = conv f g - conv f h := by
  rw [sub_eq_add_neg, conv_add_right, conv_neg_right, sub_eq_add_neg]

private theorem conv_v {m n : ℤ} (f : HomComplex.Cochain C A m)
    (g : HomComplex.Cochain C A n) (r s : ℤ) (hrs : r + (m + n) = s) :
    (conv f g).v r s hrs = (ComonObj.comul (X := C)).f r ≫
      (HomComplex.Cochain.tensor f g).v r s hrs ≫ (MonObj.mul (X := A)).f s := by
  unfold conv
  rw [HomComplex.Cochain.comp_v _ _ _ r s s hrs (add_zero s),
    HomComplex.Cochain.comp_v _ _ _ r r s (add_zero r) hrs,
    HomComplex.Cochain.ofHom_v, HomComplex.Cochain.ofHom_v, Category.assoc]

private theorem conv_leibniz_v {m n : ℤ} (f : HomComplex.Cochain C A m)
    (g : HomComplex.Cochain C A n) (r s : ℤ) (hrs : r + (m + n + 1) = s) :
    (HomComplex.δ (m + n) (m + n + 1) (conv f g)).v r s hrs =
      (conv (HomComplex.δ m (m + 1) f) g).v r s (by omega) +
        m.negOnePow • (conv f (HomComplex.δ n (n + 1) g)).v r s (by omega) := by
  have h := HomComplex.Cochain.congr_v (conv_leibniz f g) r s hrs
  simpa only [HomComplex.Cochain.add_v, HomComplex.Cochain.units_smul_v,
    HomComplex.Cochain.comp_zero_cochain_v, HomComplex.Cochain.zero_cochain_comp_v,
    HomComplex.Cochain.ofHom_v, conv_v, Category.assoc] using h

private theorem conv_assoc_v {m n k : ℤ} (f : HomComplex.Cochain C A m)
    (g : HomComplex.Cochain C A n) (h : HomComplex.Cochain C A k)
    (r s : ℤ) (hrs : r + ((m + n) + k) = s) :
    (conv (conv f g) h).v r s hrs =
      (conv f (conv g h)).v r s (by omega) := by
  have hAssoc := HomComplex.Cochain.congr_v (conv_assoc f g h) r s (by omega)
  simpa only [cochainCast_v] using hAssoc

/-- The middle twist cancels in the signed product rule for three arbitrary
twists. All products are identified in degree `m + n + 1`. -/
theorem mixedTwistedDifferential_product {m n : ℤ}
    (σ ρ τ : HomComplex.Cochain C A 1)
    (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n) :
    mixedTwistedDifferential σ τ (conv f g) =
      cast (congrArg (HomComplex.Cochain C A)
        (show (m + 1) + n = m + n + 1 by omega))
          (conv (mixedTwistedDifferential σ ρ f) g) +
      m.negOnePow • cast (congrArg (HomComplex.Cochain C A)
        (show m + (n + 1) = m + n + 1 by omega))
          (conv f (mixedTwistedDifferential ρ τ g)) := by
  unfold mixedTwistedDifferential
  rw [conv_sub_left, conv_add_left, conv_smul_left, conv_sub_right,
    conv_add_right, conv_smul_right, convCast_left, convCast_right]
  apply HomComplex.Cochain.ext
  intro r s hrs
  simp only [HomComplex.Cochain.add_v, HomComplex.Cochain.sub_v,
    HomComplex.Cochain.units_smul_v, cochainCast_v, conv_leibniz_v,
    conv_assoc_v, smul_add, smul_sub, smul_smul, ← Int.negOnePow_add]
  abel

/-- Actual degree-zero intertwiner equations compose by convolution. -/
theorem mixedTwistedDifferential_intertwiner_comp
    (σ ρ τ : HomComplex.Cochain C A 1) (u v : HomComplex.Cochain C A 0)
    (hu : mixedTwistedDifferential σ τ u = 0)
    (hv : mixedTwistedDifferential ρ σ v = 0) :
    mixedTwistedDifferential ρ τ (conv v u) = 0 := by
  have h := mixedTwistedDifferential_product ρ σ τ v u
  simpa only [hu, hv, conv_zero_left, conv_zero_right, cochainCast_zero,
    Int.negOnePow_zero, one_smul, zero_add] using h

/-- An actual degree-zero intertwiner also intertwines the two raw curvatures.
No Maurer–Cartan equation is assumed. -/
theorem twistingCurvature_intertwines (σ τ : HomComplex.Cochain C A 1)
    (u : HomComplex.Cochain C A 0)
    (hu : mixedTwistedDifferential σ τ u = 0) :
    conv (twistingCurvature σ) u = conv u (twistingCurvature τ) := by
  change HomComplex.δ 0 1 u + conv σ u - (0 : ℤ).negOnePow • conv u τ = 0 at hu
  simp only [Int.negOnePow_zero, one_smul] at hu
  have hδu : HomComplex.δ 0 1 u = conv u τ - conv σ u :=
    (eq_sub_iff_add_eq).2 (sub_eq_zero.mp hu)
  have hR : HomComplex.δ 1 2 (conv u τ) =
      conv (HomComplex.δ 0 1 u) τ + conv u (HomComplex.δ 1 2 τ) := by
    simpa only [Int.negOnePow_zero, one_smul] using conv_leibniz u τ
  have hL : HomComplex.δ 1 2 (conv σ u) =
      conv (HomComplex.δ 1 2 σ) u - conv σ (HomComplex.δ 0 1 u) := by
    simpa only [Int.negOnePow_one, Units.neg_smul, one_smul, sub_eq_add_neg] using
      conv_leibniz σ u
  have h := congrArg (HomComplex.δ 1 2) hδu
  rw [HomComplex.δ_δ, HomComplex.δ_sub, hR, hL] at h
  simp only [hδu, conv_sub_left, conv_sub_right] at h
  have hA : conv (conv u τ) τ = conv u (conv τ τ) := by
    simpa using conv_assoc u τ τ
  have hB : conv (conv σ u) τ = conv σ (conv u τ) := by
    simpa using conv_assoc σ u τ
  have hC : conv (conv σ σ) u = conv σ (conv σ u) := by
    simpa using conv_assoc σ σ u
  rw [hA, hB, ← hC] at h
  have hzero : conv u (HomComplex.δ 1 2 τ) + conv u (conv τ τ) -
      (conv (HomComplex.δ 1 2 σ) u + conv (conv σ σ) u) = 0 := by
    convert h.symm using 1 <;> abel
  unfold twistingCurvature
  rw [conv_add_left, conv_add_right]
  exact (sub_eq_zero.mp hzero).symm

private theorem mixedTwistedDifferential_cast {a b : ℤ} (h : a = b)
    (σ τ : HomComplex.Cochain C A 1) (f : HomComplex.Cochain C A a) :
    mixedTwistedDifferential σ τ (cast (congrArg (HomComplex.Cochain C A) h) f) =
      cast (congrArg (HomComplex.Cochain C A) (congrArg (· + 1) h))
        (mixedTwistedDifferential σ τ f) := by
  subst h
  rfl

/-- Conjugate a homogeneous cochain using two actual degree-zero cochains.
Invertibility is not needed to define this map. -/
def twistConjugate {n : ℤ} (u v : HomComplex.Cochain C A 0)
    (f : HomComplex.Cochain C A n) : HomComplex.Cochain C A n :=
  cast (congrArg (HomComplex.Cochain C A) (show (0 + n) + 0 = n by omega))
    (conv (conv u f) v)

/-- Left and right intertwiner equations earn change-of-twist compatibility
for the original raw operator. No Maurer–Cartan equation is assumed. -/
theorem twistConjugate_twistedDifferential {n : ℤ}
    (σ τ : HomComplex.Cochain C A 1) (u v : HomComplex.Cochain C A 0)
    (hu : mixedTwistedDifferential σ τ u = 0)
    (hv : mixedTwistedDifferential τ σ v = 0) (f : HomComplex.Cochain C A n) :
    twistedDifferential σ (twistConjugate u v f) =
      twistConjugate u v (twistedDifferential τ f) := by
  unfold twistConjugate
  rw [← mixedTwistedDifferential_self σ, mixedTwistedDifferential_cast,
    mixedTwistedDifferential_product σ τ σ, mixedTwistedDifferential_product σ τ τ]
  simp only [hu, hv, mixedTwistedDifferential_self, conv_zero_left,
    conv_zero_right, cochainCast_zero, Int.negOnePow_zero, one_smul,
    smul_zero, zero_add, add_zero]
  rw [convCast_left]
  apply HomComplex.Cochain.ext
  intro r s hrs
  simp only [cochainCast_v]

/-- Two degree-zero changes compose in their actual left and right orders. -/
theorem twistConjugate_comp {n : ℤ}
    (u₁ v₁ u₂ v₂ : HomComplex.Cochain C A 0) (f : HomComplex.Cochain C A n) :
    twistConjugate u₂ v₂ (twistConjugate u₁ v₁ f) =
      twistConjugate (conv u₂ u₁) (conv v₁ v₂) f := by
  unfold twistConjugate
  rw [convCast_right, convCast_left]
  apply HomComplex.Cochain.ext
  intro r s hrs
  simp only [cochainCast_v, conv_assoc_v]

/-- The same change of twist transports curvature with the actual left-right
product. For a convolution inverse pair this product is the convolution unit. -/
theorem twistConjugate_curvature (σ τ : HomComplex.Cochain C A 1)
    (u v : HomComplex.Cochain C A 0)
    (hu : mixedTwistedDifferential σ τ u = 0) :
    twistConjugate u v (twistingCurvature τ) =
      conv (twistingCurvature σ) (conv u v) := by
  change conv (conv u (twistingCurvature τ)) v =
    conv (twistingCurvature σ) (conv u v)
  rw [← twistingCurvature_intertwines σ τ u hu]
  simpa using conv_assoc (twistingCurvature σ) u v

end CochainComplex.Convolution
