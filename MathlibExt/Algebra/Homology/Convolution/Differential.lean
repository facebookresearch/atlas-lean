/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
  Author: @toskua, Avocado
-/
module

public import MathlibExt.Algebra.Homology.Convolution.Laws

/-!
# Curvature of the two-sided twisting differential

For an arbitrary degree-one cochain τ, the original Hom differential and convolution
form Dτ(f) = δf + τ⋆f − (−1)^n f⋆τ. Its square is the commutator with the actual
curvature δτ + τ⋆τ. The Maurer–Cartan equation is used only to conclude square-zero.
There is no augmentation or coaugmentation in the raw operator or curvature identity.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

universe u v

namespace CochainComplex.Convolution

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasZeroObject V]
  [MonoidalCategory V] [MonoidalPreadditive V]
  {C A : CochainComplex V ℤ}

variable [∀ (X₁ X₂ : GradedObject ℤ V), GradedObject.HasTensor X₁ X₂]
variable [∀ (X : V), PreservesColimit (Functor.empty.{0} V)
  ((curriedTensor V).obj X)]
variable [∀ (X : V), PreservesColimit (Functor.empty.{0} V)
  ((curriedTensor V).flip.obj X)]
variable [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ V),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ V),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ V),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

variable [MonObj A] [ComonObj C]

/-- Let V be a preadditive monoidal category, C a cochain coalgebra and A a cochain algebra
with the stated native tensor structure. Use all required graded tensor coproducts, zero-object
preservation in both variables,
the two triple-coproduct conditions, and fourfold tensor extensionality. Write Hom^n(C,A) for
the degree-n cochains and f⋆g=μ_A(f⊗g)Δ_C for convolution. For τ of degree one and f of degree
n, put D_τ(f)=δf+τ⋆f-(-1)^n f⋆τ, with the left product transported from 1+n to n+1. Here
δf=d_Af+(-1)^{n+1}fd_C and ⋆ has Koszul factor (-1)^{|g|p}. The operator D_τ maps Hom^n(C,A) to
Hom^{n+1}(C,A) for every integer n. -/
noncomputable def twistedDifferential {n : ℤ}
    (τ : HomComplex.Cochain C A 1) (f : HomComplex.Cochain C A n) :
    HomComplex.Cochain C A (n + 1) :=
  HomComplex.δ n (n + 1) f +
    cast (congrArg (HomComplex.Cochain C A) (add_comm (1 : ℤ) n)) (conv τ f) -
    n.negOnePow • conv f τ

/-- Let V be a preadditive monoidal category, C a cochain coalgebra and A a cochain algebra
with the stated native tensor structure. Use all required graded tensor coproducts, zero-object
preservation in both variables,
the two triple-coproduct conditions, and fourfold tensor extensionality. Write Hom^n(C,A) for
the degree-n cochains and f⋆g=μ_A(f⊗g)Δ_C for convolution. For τ of degree one and f of degree
n, put D_τ(f)=δf+τ⋆f-(-1)^n f⋆τ, with the left product transported from 1+n to n+1. Here
δf=d_Af+(-1)^{n+1}fd_C and ⋆ has Koszul factor (-1)^{|g|p}. For p+(n+1)=q, the map C_p→A_q is
(δf)_{p,q}+(τ⋆f)_{p,q}-(-1)^n(f⋆τ)_{p,q}, using the canonical identification of the left-product
degree. -/
@[simp]
theorem twistedDifferential_v {n : ℤ}
    (τ : HomComplex.Cochain C A 1) (f : HomComplex.Cochain C A n)
    (p q : ℤ) (hpq : p + (n + 1) = q) :
    (twistedDifferential τ f).v p q hpq =
      (HomComplex.δ n (n + 1) f).v p q hpq +
        (cast (congrArg (HomComplex.Cochain C A) (add_comm (1 : ℤ) n))
          (conv τ f)).v p q hpq -
        n.negOnePow • (conv f τ).v p q hpq := rfl

/-- Let V be a preadditive monoidal category, C a cochain coalgebra and A a cochain algebra
with the stated native tensor structure. Use all required graded tensor coproducts, zero-object
preservation in both variables,
the two triple-coproduct conditions, and fourfold tensor extensionality. Write Hom^n(C,A) for
the degree-n cochains and f⋆g=μ_A(f⊗g)Δ_C for convolution. For τ of degree one and f of degree
n, put D_τ(f)=δf+τ⋆f-(-1)^n f⋆τ, with the left product transported from 1+n to n+1. Here
δf=d_Af+(-1)^{n+1}fd_C and ⋆ has Koszul factor (-1)^{|g|p}. For every τ of degree one and every
n∈ℤ, D_τ(0)=0 in Hom^{n+1}(C,A). This needs no Maurer–Cartan hypothesis on τ. -/
theorem twistedDifferential_zero {n : ℤ}
    (τ : HomComplex.Cochain C A 1) :
    twistedDifferential τ (0 : HomComplex.Cochain C A n) = 0 := by
  unfold twistedDifferential
  rw [HomComplex.δ_zero, conv_zero_right, conv_zero_left]
  have hcast0_general : ∀ {a b : ℤ} (hab : a = b),
      cast (congrArg (HomComplex.Cochain C A) hab)
        (0 : HomComplex.Cochain C A a) =
        (0 : HomComplex.Cochain C A b) := by
    intro a b hab
    subst hab
    rfl
  have hcast0 : cast
      (congrArg (HomComplex.Cochain C A) (add_comm (1 : ℤ) n))
      (0 : HomComplex.Cochain C A (1 + n)) = 0 := by
    exact hcast0_general (add_comm (1 : ℤ) n)
  rw [hcast0, smul_zero, add_zero, sub_zero]

/-- The actual degree-two curvature of an arbitrary degree-one cochain. -/
noncomputable def twistingCurvature (τ : HomComplex.Cochain C A 1) :
    HomComplex.Cochain C A (1 + 1) :=
  HomComplex.δ 1 (1 + 1) τ + conv τ τ

/-- The square of the two-sided twisted operator is the commutator with its
actual curvature. The two products are identified in degree `(n + 1) + 1`. -/
theorem twistedDifferential_sq_curvature {n : ℤ}
    (τ : HomComplex.Cochain C A 1) (f : HomComplex.Cochain C A n) :
    twistedDifferential τ (twistedDifferential τ f) =
      cast (congrArg (HomComplex.Cochain C A)
        (show (1 + 1) + n = (n + 1) + 1 by omega)) (conv (twistingCurvature τ) f) -
      cast (congrArg (HomComplex.Cochain C A)
        (show n + (1 + 1) = (n + 1) + 1 by omega)) (conv f (twistingCurvature τ)) := by
  unfold twistedDifferential twistingCurvature
  have h1 : (1 : ℤ) + n = n + 1 := add_comm 1 n
  have h2 : (1 : ℤ) + (n + 1) = (n + 1) + 1 := add_comm 1 (n + 1)
  have hdeg : (n + 1) + 1 = n + (1 + 1) := add_assoc n 1 1
  have hsucc : (n + 1).negOnePow = -n.negOnePow := Int.negOnePow_succ n
  have hsq : n.negOnePow * n.negOnePow = 1 := by
    rw [← Int.negOnePow_add]
    have h2n : n + n = 2 * n := by omega
    rw [h2n, Int.negOnePow_two_mul]
  have hsq_smul : ∀ (x : HomComplex.Cochain C A ((n + 1) + 1)),
      n.negOnePow • (n.negOnePow • x) = x := by
    intro x
    rw [smul_smul, hsq, one_smul]
  have hδδ : HomComplex.δ (n + 1) ((n + 1) + 1)
      (HomComplex.δ n (n + 1) f) = 0 :=
    HomComplex.δ_δ n (n + 1) ((n + 1) + 1) f
  have hLeibR := conv_leibniz f τ
  have hLeibL := conv_leibniz τ f
  have hAssocR := conv_assoc f τ τ
  have hAssocL := conv_assoc τ τ f
  have hAssocM := conv_assoc τ f τ
  -- Convolution negates and subtracts in each factor, from additivity.
  have hconv_neg_left : ∀ (x : HomComplex.Cochain C A (n + 1)),
      conv (-x) τ = -conv x τ := by
    intro x
    have h0 : conv (-x) τ + conv x τ = 0 := by
      rw [← conv_add_left, neg_add_cancel, conv_zero_left]
    exact eq_neg_of_add_eq_zero_left h0
  have hconv_sub_left : ∀ (a b : HomComplex.Cochain C A (n + 1)),
      conv (a - b) τ = conv a τ - conv b τ := by
    intro a b
    rw [sub_eq_add_neg, conv_add_left, hconv_neg_left, sub_eq_add_neg]
  have hconv_neg_right : ∀ (y : HomComplex.Cochain C A (n + 1)),
      conv τ (-y) = -conv τ y := by
    intro y
    have h0 : conv τ (-y) + conv τ y = 0 := by
      rw [← conv_add_right, neg_add_cancel, conv_zero_right]
    exact eq_neg_of_add_eq_zero_left h0
  have hconv_sub_right : ∀ (a b : HomComplex.Cochain C A (n + 1)),
      conv τ (a - b) = conv τ a - conv τ b := by
    intro a b
    rw [sub_eq_add_neg, conv_add_right, hconv_neg_right, sub_eq_add_neg]
  -- Casts distribute over sums by cases via `cases; rfl`.
  have hcast_add : ∀ {a b : ℤ} (hab : a = b)
      (x y : HomComplex.Cochain C A a),
      cast (congrArg (HomComplex.Cochain C A) hab) (x + y) =
        cast (congrArg (HomComplex.Cochain C A) hab) x +
          cast (congrArg (HomComplex.Cochain C A) hab) y := by
    intro a b hab x y
    cases hab
    rfl
  have hcast_sub : ∀ {a b : ℤ} (hab : a = b)
      (x y : HomComplex.Cochain C A a),
      cast (congrArg (HomComplex.Cochain C A) hab) (x - y) =
        cast (congrArg (HomComplex.Cochain C A) hab) x -
          cast (congrArg (HomComplex.Cochain C A) hab) y := by
    intro a b hab x y
    cases hab
    rfl
  have hcast_smul : ∀ {a b : ℤ} (hab : a = b) (k : ℤˣ)
      (x : HomComplex.Cochain C A a),
      cast (congrArg (HomComplex.Cochain C A) hab) (k • x) =
        k • cast (congrArg (HomComplex.Cochain C A) hab) x := by
    intro a b hab k x
    cases hab
    rfl
  have hcast_cast : ∀ {a b c : ℤ} (h1 : a = b) (h2 : b = c)
      (x : HomComplex.Cochain C A a),
      cast (congrArg (HomComplex.Cochain C A) h2)
        (cast (congrArg (HomComplex.Cochain C A) h1) x) =
        cast (congrArg (HomComplex.Cochain C A) (Eq.trans h1 h2)) x := by
    intro a b c h1 h2 x
    cases h1
    cases h2
    rfl
  -- Inner left leg as an ordinary cochain in degree `n + 1`.
  -- General `δ`-cast bridge proved by `subst` on generic equality, applied
  -- with the specific `h1` to avoid `cases` on compound integer equality.
  have hLc_general : ∀ {a b : ℤ} (hab : a = b)
      (g : HomComplex.Cochain C A a),
      HomComplex.δ b (b + 1)
        (cast (congrArg (HomComplex.Cochain C A) hab) g) =
        cast (congrArg (HomComplex.Cochain C A) (congrArg (· + 1) hab))
          (HomComplex.δ a (a + 1) g) := by
    intro a b hab g
    subst hab
    rfl
  have hLc : ∀ (g : HomComplex.Cochain C A (1 + n)),
      HomComplex.δ (n + 1) ((n + 1) + 1)
        (cast (congrArg (HomComplex.Cochain C A) h1) g) =
        cast (congrArg (HomComplex.Cochain C A) (congrArg (· + 1) h1))
          (HomComplex.δ (1 + n) ((1 + n) + 1) g) := by
    intro g
    exact hLc_general h1 g
  -- Outer expansions of `δ`, left convolution, and right convolution.
  have hδ_outer : HomComplex.δ (n + 1) ((n + 1) + 1)
        (HomComplex.δ n (n + 1) f +
          cast (congrArg (HomComplex.Cochain C A) h1) (conv τ f) -
          n.negOnePow • conv f τ) =
        HomComplex.δ (n + 1) ((n + 1) + 1) (HomComplex.δ n (n + 1) f) +
          HomComplex.δ (n + 1) ((n + 1) + 1)
            (cast (congrArg (HomComplex.Cochain C A) h1) (conv τ f)) -
          n.negOnePow • HomComplex.δ (n + 1) ((n + 1) + 1) (conv f τ) := by
    rw [HomComplex.δ_sub, HomComplex.δ_add, HomComplex.δ_units_smul]
  have hconvL_outer : conv τ
        (HomComplex.δ n (n + 1) f +
          cast (congrArg (HomComplex.Cochain C A) h1) (conv τ f) -
          n.negOnePow • conv f τ) =
        conv τ (HomComplex.δ n (n + 1) f) +
          conv τ (cast (congrArg (HomComplex.Cochain C A) h1) (conv τ f)) -
          n.negOnePow • conv τ (conv f τ) := by
    rw [hconv_sub_right, conv_add_right, conv_smul_right]
  have hconvR_outer : conv
        (HomComplex.δ n (n + 1) f +
          cast (congrArg (HomComplex.Cochain C A) h1) (conv τ f) -
          n.negOnePow • conv f τ) τ =
        conv (HomComplex.δ n (n + 1) f) τ +
          conv (cast (congrArg (HomComplex.Cochain C A) h1) (conv τ f)) τ -
          n.negOnePow • conv (conv f τ) τ := by
    rw [hconv_sub_left, conv_add_left, conv_smul_left]
  -- Leibniz in curvature-ready cochain form for the two-sided differential.
  have hT1R : (((HomComplex.Cochain.ofHom (ComonObj.comul (X := C))).comp
        (HomComplex.Cochain.tensor (HomComplex.δ n (n + 1) f) τ) (zero_add ((n + 1) + 1))).comp
        (HomComplex.Cochain.ofHom (MonObj.mul (X := A))) (add_zero ((n + 1) + 1))) =
      conv (HomComplex.δ n (n + 1) f) τ := rfl
  -- Component transport for degree casts, following green Cobar `hgen`/`hYgen`
  -- and `TwistingConvolutionMonoid` `cochain_cast_v`: generic variable-equality
  -- `subst` bridge, applied with specific equalities below.
  have hcast_v : ∀ {a b : ℤ} (hab : a = b)
      (z : HomComplex.Cochain C A a) (r s : ℤ) (hrs : r + b = s),
      (cast (congrArg (HomComplex.Cochain C A) hab) z).v r s hrs =
        z.v r s (by omega) := by
    intro a b hab z r s hrs
    subst hab
    rfl
  have hT2R : ((((HomComplex.Cochain.ofHom (ComonObj.comul (X := C))).comp
        (HomComplex.Cochain.tensor f (HomComplex.δ 1 (1 + 1) τ))
        (by omega : (0 : ℤ) + (n + (1 + 1)) = (n + 1) + 1)).comp
        (HomComplex.Cochain.ofHom (MonObj.mul (X := A)))
        (by omega : ((n + 1) + 1) + 0 = (n + 1) + 1)) :
        HomComplex.Cochain C A ((n + 1) + 1)) =
      cast (congrArg (HomComplex.Cochain C A) (hdeg.symm))
        (conv f (HomComplex.δ 1 (1 + 1) τ)) := by
    apply HomComplex.Cochain.ext
    intro r s hrs
    rw [hcast_v hdeg.symm (conv f (HomComplex.δ 1 (1 + 1) τ)) r s hrs]
    unfold conv
    rw [HomComplex.Cochain.comp_v _ _ _ r s s (by omega) (add_zero s),
      HomComplex.Cochain.comp_v _ _ _ r r s (add_zero r) (by omega),
      HomComplex.Cochain.comp_v _ _ _ r s s (by omega) (add_zero s),
      HomComplex.Cochain.comp_v _ _ _ r r s (add_zero r) (by omega)]
  have hLeibR_expand : HomComplex.δ (n + 1) ((n + 1) + 1) (conv f τ) =
      conv (HomComplex.δ n (n + 1) f) τ +
        n.negOnePow • cast
          (congrArg (HomComplex.Cochain C A) (hdeg.symm))
          (conv f (HomComplex.δ 1 (1 + 1) τ)) := by
    rw [hLeibR, hT1R, hT2R]
  have hAssocR_rev : conv (conv f τ) τ =
      cast (congrArg (HomComplex.Cochain C A) (hdeg.symm))
        (conv f (conv τ τ)) := by
    apply HomComplex.Cochain.ext
    intro r s hrs
    rw [hcast_v hdeg.symm (conv f (conv τ τ)) r s hrs]
    have hA := HomComplex.Cochain.congr_v hAssocR r s
      (by omega : r + (n + (1 + 1)) = s)
    rw [hcast_v (add_assoc n 1 1) (conv (conv f τ) τ) r s
      (by omega : r + (n + (1 + 1)) = s)] at hA
    exact hA
  -- Left Leibniz with the `1 + n` to `n + 1` bridge folded in.
  -- Keeps the `(1 : ℤ).negOnePow` scalar for the final `simp` + `abel`
  -- normalization.
  have hLeibL_bridge : HomComplex.δ (n + 1) ((n + 1) + 1)
        (cast (congrArg (HomComplex.Cochain C A) h1) (conv τ f)) =
        cast (congrArg (HomComplex.Cochain C A) (show (1 + 1) + n = (n + 1) + 1 by omega))
          (conv (HomComplex.δ 1 (1 + 1) τ) f) +
        (1 : ℤ).negOnePow • cast
          (congrArg (HomComplex.Cochain C A) (show 1 + (n + 1) = (n + 1) + 1 by omega))
          (conv τ (HomComplex.δ n (n + 1) f)) := by
    rw [hLc, hLeibL, hcast_add (congrArg (· + 1) h1),
      hcast_smul (congrArg (· + 1) h1)]
    have hA : ((((HomComplex.Cochain.ofHom (ComonObj.comul (X := C))).comp
        (HomComplex.Cochain.tensor (HomComplex.δ 1 (1 + 1) τ) f)
        (by omega : (0 : ℤ) + ((1 + 1) + n) = (1 + n) + 1)).comp
        (HomComplex.Cochain.ofHom (MonObj.mul (X := A)))
        (by omega : ((1 + n) + 1) + 0 = (1 + n) + 1)) :
        HomComplex.Cochain C A ((1 + n) + 1)) =
      cast (congrArg (HomComplex.Cochain C A) (show (1 + 1) + n = (1 + n) + 1 by omega))
        (conv (HomComplex.δ 1 (1 + 1) τ) f) := by
      apply HomComplex.Cochain.ext
      intro r s hrs
      rw [hcast_v (show (1 + 1) + n = (1 + n) + 1 by omega)
        (conv (HomComplex.δ 1 (1 + 1) τ) f) r s hrs]
      unfold conv
      rw [HomComplex.Cochain.comp_v _ _ _ r s s (by omega) (add_zero s),
        HomComplex.Cochain.comp_v _ _ _ r r s (add_zero r) (by omega),
        HomComplex.Cochain.comp_v _ _ _ r s s (by omega) (add_zero s),
        HomComplex.Cochain.comp_v _ _ _ r r s (add_zero r) (by omega)]
    have hB : ((((HomComplex.Cochain.ofHom (ComonObj.comul (X := C))).comp
        (HomComplex.Cochain.tensor τ (HomComplex.δ n (n + 1) f))
        (by omega : (0 : ℤ) + (1 + (n + 1)) = (1 + n) + 1)).comp
        (HomComplex.Cochain.ofHom (MonObj.mul (X := A)))
        (by omega : ((1 + n) + 1) + 0 = (1 + n) + 1)) :
        HomComplex.Cochain C A ((1 + n) + 1)) =
      cast (congrArg (HomComplex.Cochain C A) (show 1 + (n + 1) = (1 + n) + 1 by omega))
        (conv τ (HomComplex.δ n (n + 1) f)) := by
      apply HomComplex.Cochain.ext
      intro r s hrs
      rw [hcast_v (show 1 + (n + 1) = (1 + n) + 1 by omega)
        (conv τ (HomComplex.δ n (n + 1) f)) r s hrs]
      unfold conv
      rw [HomComplex.Cochain.comp_v _ _ _ r s s (by omega) (add_zero s),
        HomComplex.Cochain.comp_v _ _ _ r r s (add_zero r) (by omega),
        HomComplex.Cochain.comp_v _ _ _ r s s (by omega) (add_zero s),
        HomComplex.Cochain.comp_v _ _ _ r r s (add_zero r) (by omega)]
    rw [hA, hB,
      hcast_cast (show (1 + 1) + n = (1 + n) + 1 by omega) (congrArg (· + 1) h1) _,
      hcast_cast (show 1 + (n + 1) = (1 + n) + 1 by omega) (congrArg (· + 1) h1) _]
  -- The mixed middle associativity cancels the cross terms.
  have hMid : conv τ (conv f τ) =
      cast (congrArg (HomComplex.Cochain C A) (show (1 + n) + 1 = 1 + (n + 1) by omega))
        (conv (conv τ f) τ) := by
    apply HomComplex.Cochain.ext
    intro r s hrs
    rw [hcast_v (show (1 + n) + 1 = 1 + (n + 1) by omega)
      (conv (conv τ f) τ) r s hrs]
    have hA := HomComplex.Cochain.congr_v hAssocM r s
      (by omega : r + (1 + (n + 1)) = s)
    rw [hcast_v (show (1 + n) + 1 = 1 + (n + 1) by omega) (conv (conv τ f) τ) r s
      (by omega : r + (1 + (n + 1)) = s)] at hA
    exact hA.symm
  -- Expand the square and cancel only the mixed terms.
  -- The two curvature products are retained.
  calc HomComplex.δ (n + 1) ((n + 1) + 1)
          (HomComplex.δ n (n + 1) f +
            cast (congrArg (HomComplex.Cochain C A) h1) (conv τ f) -
            n.negOnePow • conv f τ) +
          cast (congrArg (HomComplex.Cochain C A) h2)
            (conv τ (HomComplex.δ n (n + 1) f +
              cast (congrArg (HomComplex.Cochain C A) h1) (conv τ f) -
              n.negOnePow • conv f τ)) -
          (n + 1).negOnePow • conv
            (HomComplex.δ n (n + 1) f +
              cast (congrArg (HomComplex.Cochain C A) h1) (conv τ f) -
              n.negOnePow • conv f τ) τ
        = (0 +
          (cast (congrArg (HomComplex.Cochain C A) (show (1 + 1) + n = (n + 1) + 1 by omega))
            (conv (HomComplex.δ 1 (1 + 1) τ) f) +
          (1 : ℤ).negOnePow • cast
            (congrArg (HomComplex.Cochain C A) (show 1 + (n + 1) = (n + 1) + 1 by omega))
            (conv τ (HomComplex.δ n (n + 1) f))) -
          n.negOnePow • conv (HomComplex.δ n (n + 1) f) τ -
          cast (congrArg (HomComplex.Cochain C A) hdeg.symm)
            (conv f (HomComplex.δ 1 (1 + 1) τ)) +
          cast (congrArg (HomComplex.Cochain C A) h2)
            (conv τ (HomComplex.δ n (n + 1) f)) +
          cast (congrArg (HomComplex.Cochain C A) h2)
            (conv τ (cast (congrArg (HomComplex.Cochain C A) h1) (conv τ f))) -
          cast (congrArg (HomComplex.Cochain C A) h2)
            (n.negOnePow • conv τ (conv f τ))) -
          (n + 1).negOnePow •
            (conv (HomComplex.δ n (n + 1) f) τ +
              conv (cast (congrArg (HomComplex.Cochain C A) h1) (conv τ f)) τ -
              n.negOnePow • conv (conv f τ) τ) := by
          rw [hδ_outer, hδδ, hLeibL_bridge, hLeibR_expand, hconvL_outer,
            hconvR_outer, hcast_sub h2, hcast_add h2, hcast_smul h2]
          simp only [zero_add, smul_add, smul_sub, hsq_smul, hsucc,
            Units.neg_smul]
          abel
      _ = cast (congrArg (HomComplex.Cochain C A)
            (show (1 + 1) + n = (n + 1) + 1 by omega))
              (conv (HomComplex.δ 1 (1 + 1) τ + conv τ τ) f) -
          cast (congrArg (HomComplex.Cochain C A) hdeg.symm)
              (conv f (HomComplex.δ 1 (1 + 1) τ + conv τ τ)) := by
          have hsign1 : (1 : ℤ).negOnePow = -1 := by decide
          rw [hsucc, hsign1, Units.neg_smul, one_smul]
          have hconv_cast_right : ∀ {a b : ℤ} (hab : a = b)
              (x : HomComplex.Cochain C A a),
              conv τ (cast (congrArg (HomComplex.Cochain C A) hab) x) =
              cast (congrArg (HomComplex.Cochain C A) (congrArg (1 + ·) hab))
                (conv τ x) := by
            intro a b hab x
            subst hab
            rfl
          have hconv_cast_left : ∀ {a b : ℤ} (hab : a = b)
              (x : HomComplex.Cochain C A a),
              conv (cast (congrArg (HomComplex.Cochain C A) hab) x) τ =
              cast (congrArg (HomComplex.Cochain C A) (congrArg (· + 1) hab))
                (conv x τ) := by
            intro a b hab x
            subst hab
            rfl
          have hTauLc : conv τ (cast (congrArg (HomComplex.Cochain C A) h1) (conv τ f)) =
              cast (congrArg (HomComplex.Cochain C A) (show 1 + (1 + n) = 1 + (n + 1) by omega))
                (conv τ (conv τ f)) := by
            exact hconv_cast_right h1 (conv τ f)
          have hLcTau : conv (cast (congrArg (HomComplex.Cochain C A) h1) (conv τ f)) τ =
              cast (congrArg (HomComplex.Cochain C A) (show (1 + n) + 1 = (n + 1) + 1 by omega))
                (conv (conv τ f) τ) := by
            exact hconv_cast_left h1 (conv τ f)
          have hAssocL : cast
              (congrArg (HomComplex.Cochain C A) (show (1 + 1) + n = 1 + (1 + n) by omega))
              (conv (conv τ τ) f) =
              conv τ (conv τ f) := by
            exact hAssocL
          rw [hTauLc, hLcTau, hMid, hAssocR_rev] at *
          simp only [smul_add, smul_sub, Units.neg_smul,
            sub_neg_eq_add, hsq_smul] at *
          -- Merge the degree transports before factoring the two curvatures.
          have hM0eq : cast (congrArg (HomComplex.Cochain C A) h2)
                (n.negOnePow • cast (congrArg (HomComplex.Cochain C A)
                  (show (1 + n) + 1 = 1 + (n + 1) by omega)) (conv (conv τ f) τ)) =
              n.negOnePow • cast (congrArg (HomComplex.Cochain C A)
                (show (1 + n) + 1 = (n + 1) + 1 by omega)) (conv (conv τ f) τ) := by
            rw [hcast_smul h2, hcast_cast _ h2 _]; omega
          have hLcurvature : cast (congrArg (HomComplex.Cochain C A)
                  (show (1 + 1) + n = (n + 1) + 1 by omega))
                (conv (HomComplex.δ 1 (1 + 1) τ) f) +
              cast (congrArg (HomComplex.Cochain C A) h2)
                (cast (congrArg (HomComplex.Cochain C A) (congrArg (1 + ·) h1))
                  (conv τ (conv τ f))) =
              cast (congrArg (HomComplex.Cochain C A)
                (show (1 + 1) + n = (n + 1) + 1 by omega))
                  (conv (HomComplex.δ 1 (1 + 1) τ + conv τ τ) f) := by
            rw [← hAssocL,
              hcast_cast (show (1 + 1) + n = 1 + (1 + n) by omega)
                (congrArg (1 + ·) h1) _,
              hcast_cast (show (1 + 1) + n = 1 + (n + 1) by omega) h2 _,
              ← hcast_add (show (1 + 1) + n = (n + 1) + 1 by omega),
              ← conv_add_left]
          have hRcurvature : cast (congrArg (HomComplex.Cochain C A) hdeg.symm)
                (conv f (HomComplex.δ 1 (1 + 1) τ)) +
              cast (congrArg (HomComplex.Cochain C A) hdeg.symm)
                (conv f (conv τ τ)) =
              cast (congrArg (HomComplex.Cochain C A) hdeg.symm)
                (conv f (HomComplex.δ 1 (1 + 1) τ + conv τ τ)) := by
            rw [← hcast_add hdeg.symm, ← conv_add_right]
          rw [← hLcurvature, ← hRcurvature, hM0eq]
          abel

private theorem cochainCast_zero {a b : ℤ} (h : a = b) :
    cast (congrArg (HomComplex.Cochain C A) h)
      (0 : HomComplex.Cochain C A a) = (0 : HomComplex.Cochain C A b) := by
  subst h
  rfl

/-- The Maurer–Cartan equation makes the raw twisted operator square-zero. -/
theorem twistedDifferential_sq_zero {n : ℤ}
    (τ : HomComplex.Cochain C A 1) (f : HomComplex.Cochain C A n)
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0) :
    twistedDifferential τ (twistedDifferential τ f) = 0 := by
  rw [twistedDifferential_sq_curvature]
  simp only [twistingCurvature, hMC, conv_zero_left, conv_zero_right,
    cochainCast_zero, sub_zero]

end CochainComplex.Convolution
