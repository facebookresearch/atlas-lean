/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import MathlibExt.Algebra.Homology.TensorSignsDownInt
public import Lean.Elab.Tactic.Omega

/-!
# Cochains into a product total

The product total is the unop of the native total in the opposite category.
The coordinate interchange uses (-1)^(i*r), where i is the domain degree.
The full r:Int coordinate presentation also applies to a nonnegative axis
extended by zero; no exactness or acyclicity assumption is used here.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
open CochainComplex.HomComplex
universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable (K : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [K.HasTotal (ComplexShape.down ℤ)] (L : CochainComplex C ℤ)

abbrev physicalProductTotal : CochainComplex C ℤ :=
  (K.total (ComplexShape.down ℤ)).unop

abbrev physicalRow (r : ℤ) : CochainComplex C ℤ := (K.flip.X r).unop

/-- The actual product projection is the unop of the native total summand inclusion. -/
def physicalProductTotalπ (q r t : ℤ) (h : q + r = t) :
    (physicalProductTotal K).X t ⟶ (physicalRow K r).X q :=
  (K.ιTotal (ComplexShape.down ℤ) q r t (by change q + r = t; exact h)).unop

abbrev rowCochainFamily (n : ℤ) :=
  ∀ r : ℤ, Cochain L (physicalRow K r) (n - r)

/-- Forward product/Hom interchange on actual cochain coordinates. -/
def homProductTotalToRows (n : ℤ)
    (z : Cochain L (physicalProductTotal K) n) : rowCochainFamily K L n :=
  fun r => Cochain.mk (fun i q hiq =>
    (i * r).negOnePow • (z.v i (i + n) rfl ≫
      physicalProductTotalπ K q r (i + n) (by omega)))

/-- The inverse uses the native opposite totalDesc, hence the actual product universal property. -/
def homProductTotalFromRows (n : ℤ) (w : rowCochainFamily K L n) :
    Cochain L (physicalProductTotal K) n :=
  Cochain.mk (fun i t hit =>
    (K.totalDesc (c₁₂ := ComplexShape.down ℤ)
      (fun q r h => ((i * r).negOnePow • (w r).v i q (by
        change q + r = t at h
        omega)).op)).unop)

/-- The sign is its own inverse, as an actual unit acting on Hom groups. -/
lemma interchangeSign_sq (a : ℤ) : a.negOnePow * a.negOnePow = 1 := by
  rw [← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul]

/-- Evaluation of the inverse at a product coordinate is the supplied signed morphism. -/
theorem homProductTotalFromRows_v_π (n : ℤ) (w : rowCochainFamily K L n)
    (i q r : ℤ) (h : i + (n - r) = q) :
    (homProductTotalFromRows K L n w).v i (i + n) rfl ≫
        physicalProductTotalπ K q r (i + n) (by omega) =
      (i * r).negOnePow • (w r).v i q h := by
  have ht : q + r = i + n := by omega
  have hc := K.ι_totalDesc (c₁₂ := ComplexShape.down ℤ)
    (f := fun q r hq => ((i * r).negOnePow • (w r).v i q (by
      change q + r = i + n at hq
      omega)).op) q r (by change q + r = i + n; exact ht)
  simp only [homProductTotalFromRows, Cochain.mk_v, physicalProductTotalπ,
    physicalRow, HomologicalComplex.unop_X, HomologicalComplex₂.flip_X_X]
  have hu := congrArg Quiver.Hom.unop hc
  simpa only [unop_comp, Quiver.Hom.unop_op, Quiver.Hom.op_unop] using hu

/-- The forward map after the constructed inverse recovers every row coordinate. -/
theorem homProductTotalToRows_fromRows (n : ℤ) (w : rowCochainFamily K L n) :
    homProductTotalToRows K L n (homProductTotalFromRows K L n w) = w := by
  funext r
  apply Cochain.ext
  intro i q hiq
  change (i * r).negOnePow •
    ((homProductTotalFromRows K L n w).v i (i + n) rfl ≫
      physicalProductTotalπ K q r (i + n) (by omega)) = (w r).v i q hiq
  rw [homProductTotalFromRows_v_π]
  rw [smul_smul, interchangeSign_sq, one_smul]

/-- The inverse after the forward map recovers every actual total-product projection. -/
theorem homProductTotalFromRows_toRows (n : ℤ)
    (z : Cochain L (physicalProductTotal K) n) :
    homProductTotalFromRows K L n (homProductTotalToRows K L n z) = z := by
  apply Cochain.ext
  intro i t hit
  subst t
  apply Quiver.Hom.op_inj
  apply HomologicalComplex₂.total.hom_ext
  intro q r hqr
  apply Quiver.Hom.unop_inj
  have hiq : i + (n - r) = q := by
    change q + r = i + n at hqr
    omega
  have h := homProductTotalFromRows_v_π K L n
    (homProductTotalToRows K L n z) i q r hiq
  simp only [physicalRow, HomologicalComplex.unop_X, HomologicalComplex₂.flip_X_X] at h
  unfold homProductTotalToRows at h
  rw [Cochain.mk_v] at h
  rw [smul_smul, interchangeSign_sq, one_smul] at h
  simpa only [unop_comp, Quiver.Hom.unop_op, Quiver.Hom.op_unop,
    physicalProductTotalπ] using h

/-- The cochain-group interchange has constructed inverse maps and is additive. -/
def homProductTotalCochainEquiv (n : ℤ) :
    Cochain L (physicalProductTotal K) n ≃+ rowCochainFamily K L n where
  toFun := homProductTotalToRows K L n
  invFun := homProductTotalFromRows K L n
  left_inv := homProductTotalFromRows_toRows K L n
  right_inv := homProductTotalToRows_fromRows K L n
  map_add' z w := by
    funext r
    apply Cochain.ext
    intro i q hiq
    change (homProductTotalToRows K L n (z + w) r).v i q hiq =
      ((homProductTotalToRows K L n z r) + (homProductTotalToRows K L n w r)).v i q hiq
    simp only [homProductTotalToRows, Cochain.mk_v, Cochain.add_v,
      Preadditive.add_comp, Linear.units_smul_comp, smul_add]

/-- The native Hom differential's domain-precomposition sign after interchange. -/
lemma interchangeSign_domain (i r n β : ℤ) (h : n = β + r) :
    (n + 1).negOnePow * (i * r).negOnePow =
      (β + 1).negOnePow * ((i + 1) * r).negOnePow := by
  rw [← Int.negOnePow_add, ← Int.negOnePow_add]
  congr 1
  rw [h]
  ring

/-- The target vertical sign uses domain i, leaving exactly the Hom-row degree β. -/
lemma interchangeSign_vertical (i r β : ℤ) :
    (i * r).negOnePow * (i + β).negOnePow =
      β.negOnePow * (i * (r - 1)).negOnePow := by
  rw [← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
  exact ⟨i, by ring⟩

end HomologicalComplex₂


namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable (K : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [K.HasTotal (ComplexShape.down ℤ)] (L : CochainComplex C ℤ)

/-- The unsigned actual resolution map from physical row r-1 to row r. -/
def physicalRowStep (r : ℤ) : physicalRow K (r - 1) ⟶ physicalRow K r :=
  (HomologicalComplex.unopFunctor C (ComplexShape.down ℤ)).map
    (Quiver.Hom.op (K.flip.d r (r - 1)))

@[simp]
theorem physicalRowStep_f (r q : ℤ) :
    (physicalRowStep K r).f q = ((K.X q).d r (r - 1)).unop := rfl

/-- The coordinate formula accepts any earned total-degree equality,
so arithmetic transports do not rewrite a sealed cochain target. -/
theorem homProductTotalToRows_v (n : ℤ)
    (z : Cochain L (physicalProductTotal K) n) (r i q : ℤ)
    (hiq : i + (n - r) = q) (t : ℤ) (hit : i + n = t) :
    (homProductTotalToRows K L n z r).v i q hiq =
      (i * r).negOnePow • (z.v i t hit ≫ physicalProductTotalπ K q r t (by omega)) := by
  subst t
  rfl

private lemma unop_int_unit_smul {A B : Cᵒᵖ} (u : ℤˣ) (f : A ⟶ B) :
    (u • f).unop = u • f.unop := rfl

/-- Unopping the native total differential gives the two actual product-coordinate terms. -/
theorem physicalProductTotal_d_π (t t' : ℤ) (htt' : t + 1 = t')
    (q r : ℤ) (hqr : q + r = t') :
    (physicalProductTotal K).d t t' ≫ physicalProductTotalπ K q r t' hqr =
      physicalProductTotalπ K (q - 1) r t (by omega) ≫ (physicalRow K r).d (q - 1) q +
        q.negOnePow • (physicalProductTotalπ K q (r - 1) t (by omega) ≫
          (physicalRowStep K r).f q) := by
  have hq : (ComplexShape.down ℤ).Rel q (q - 1) := by
    change q - 1 + 1 = q
    omega
  have hr : (ComplexShape.down ℤ).Rel r (r - 1) := by
    change r - 1 + 1 = r
    omega
  have hd1 := K.d₁_eq (ComplexShape.down ℤ) hq r t
    (by change q - 1 + r = t; omega)
  have hd2 := K.d₂_eq (ComplexShape.down ℤ) q hr t
    (by change q + (r - 1) = t; omega)
  have htotal :
      K.ιTotal (ComplexShape.down ℤ) q r t' (by change q + r = t'; exact hqr) ≫
          (K.total (ComplexShape.down ℤ)).d t' t =
        (K.d q (q - 1)).f r ≫
          K.ιTotal (ComplexShape.down ℤ) (q - 1) r t (by change q - 1 + r = t; omega) +
        q.negOnePow • ((K.X q).d r (r - 1) ≫
          K.ιTotal (ComplexShape.down ℤ) q (r - 1) t (by change q + (r - 1) = t; omega)) := by
    change K.ιTotal (ComplexShape.down ℤ) q r t' _ ≫
      (K.D₁ (ComplexShape.down ℤ) t' t + K.D₂ (ComplexShape.down ℤ) t' t) = _
    rw [Preadditive.comp_add, K.ι_D₁, K.ι_D₂, hd1, hd2]
    change (1 : ℤˣ) • _ + (ComplexShape.down ℤ).ε q • _ = _
    rw [one_smul, ComplexShape.ε_down_ℤ]
  have hrow : (physicalRow K r).d (q - 1) q = ((K.d q (q - 1)).f r).unop := by
    simpa only [physicalRow, HomologicalComplex.unop_d, HomologicalComplex₂.flip_X_d] using
      (rfl : ((K.d q (q - 1)).f r).unop = ((K.d q (q - 1)).f r).unop)
  rw [hrow, physicalRowStep_f]
  simp only [physicalProductTotal, physicalProductTotalπ, physicalRow,
    HomologicalComplex.unop_X, HomologicalComplex₂.flip_X_X]
  simpa only [physicalProductTotal, physicalProductTotalπ, physicalRow,
    HomologicalComplex.unop_X, HomologicalComplex.unop_d,
    HomologicalComplex₂.flip_X_X, HomologicalComplex₂.flip_X_d,
    unop_comp, unop_add, unop_int_unit_smul] using congrArg Quiver.Hom.unop htotal

private lemma comp_ofHom_v_of_eq
    {A B D : CochainComplex C ℤ} {a b : ℤ} (z : Cochain A B a) (f : B ⟶ D)
    (hab : a + 0 = b) (i q : ℤ) (hiq : i + b = q) :
    (z.comp (Cochain.ofHom f) hab).v i q hiq =
      z.v i q (by omega) ≫ f.f q := by
  simpa only [Cochain.ofHom_v] using
    Cochain.comp_v z (Cochain.ofHom f) hab i q q (by omega) (add_zero q)

/-- The full integer-row differential equation for the Hom/product-total interchange.
The predecessor term uses the unsigned actual row map; negative-row vanishing is not an input. -/
theorem homProductTotalToRows_δ (n : ℤ)
    (z : Cochain L (physicalProductTotal K) n) (r : ℤ) :
    homProductTotalToRows K L (n + 1) (δ n (n + 1) z) r =
      δ (n - r) ((n + 1) - r) (homProductTotalToRows K L n z r) +
        (n - r + 1).negOnePow •
          ((homProductTotalToRows K L n z (r - 1)).comp
            (Cochain.ofHom (physicalRowStep K r)) (by omega)) := by
  apply Cochain.ext
  intro i q hiq
  have hleft := homProductTotalToRows_v K L (n + 1) (δ n (n + 1) z)
    r i q hiq (i + (n + 1)) rfl
  have hrow0 := homProductTotalToRows_v K L n z r i (q - 1)
    (by omega) (i + n) rfl
  have hrow1 := homProductTotalToRows_v K L n z r (i + 1) q
    (by omega) (i + (n + 1)) (by omega)
  have hprev := homProductTotalToRows_v K L n z (r - 1) i q
    (by omega) (i + n) rfl
  have hm : n - r + 1 = (n + 1) - r := by omega
  have hdom : (i * r).negOnePow * (n + 1).negOnePow =
      ((n + 1) - r).negOnePow * ((i + 1) * r).negOnePow := by
    calc
      (i * r).negOnePow * (n + 1).negOnePow =
          (n + 1).negOnePow * (i * r).negOnePow := mul_comm _ _
      _ = _ := by
        simpa only [hm] using interchangeSign_domain i r n (n - r) (by omega)
  have hvert : (i * r).negOnePow * q.negOnePow =
      ((n + 1) - r).negOnePow * (i * (r - 1)).negOnePow := by
    have hq : q = i + ((n + 1) - r) := hiq.symm
    rw [hq]
    exact interchangeSign_vertical i r ((n + 1) - r)
  rw [hleft, Cochain.add_v, Cochain.units_smul_v]
  rw [δ_v n (n + 1) rfl z i (i + (n + 1)) rfl (i + n) (i + 1) (by omega) rfl]
  rw [δ_v (n - r) ((n + 1) - r) (by omega)
    (homProductTotalToRows K L n z r) i q hiq (q - 1) (i + 1) rfl rfl]
  rw [comp_ofHom_v_of_eq, hrow0, hrow1, hprev]
  simp only [Preadditive.add_comp, Linear.units_smul_comp, Category.assoc]
  rw [physicalProductTotal_d_π K (i + n) (i + (n + 1)) (by omega) q r (by omega)]
  simp only [Preadditive.comp_add, Preadditive.add_comp, Linear.comp_units_smul, Linear.units_smul_comp,
    smul_add, smul_smul, Category.assoc, hm]
  rw [hdom, hvert]
  abel

end HomologicalComplex₂
