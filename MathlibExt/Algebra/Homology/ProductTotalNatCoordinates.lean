/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import MathlibExt.Algebra.Homology.TensorSignsDownInt
public meta import Mathlib.Tactic

/-!
# Natural resolution coordinates of the original product total

The unop of a given total in the opposite category is the product of its
original diagonal cells. When the second degree is zero below zero, the
actual positive-resolution projections give a limiting Nat-indexed fan.
The native total injections and `totalDesc` earn this product comparison.
The first degree and total degree remain arbitrary integers.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

universe uC vC

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]

/-- The original cell in total degree `n` and nonnegative second degree `r`. -/
def productTotalNatFamily (n : ℤ) (r : ℕ) : C :=
  Opposite.unop ((M.X (n - (r : ℤ))).X (r : ℤ))

/-- The original total injection, read as a product projection after unop. -/
def productTotalProjection (p q n : ℤ) (hpq : p + q = n) :
    ((M.total (.down ℤ)).unop).X n ⟶ Opposite.unop ((M.X p).X q) :=
  (M.ιTotal (.down ℤ) p q n hpq).unop

/-- The actual projection onto the original nonnegative resolution cell. -/
def productTotalNatProjection (n : ℤ) (r : ℕ) :
    ((M.total (.down ℤ)).unop).X n ⟶ productTotalNatFamily M n r :=
  productTotalProjection M (n - (r : ℤ)) (r : ℤ) n (by omega)

/-- The given total term and its actual positive-resolution projections. -/
def productTotalNatFan (n : ℤ) : Fan (productTotalNatFamily M n) :=
  Fan.mk (((M.total (.down ℤ)).unop).X n) (productTotalNatProjection M n)

/-- Extend the original positive cone to every diagonal summand,
using zero only in negative second degrees. -/
def productTotalNatDescRow (n : ℤ) (s : Fan (productTotalNatFamily M n))
    (p q : ℤ) (hpq : p + q = n) : (M.X p).X q ⟶ Opposite.op s.pt :=
  if hq : 0 ≤ q then
    eqToHom (show (M.X p).X q =
        (M.X (n - (q.toNat : ℤ))).X (q.toNat : ℤ) from by
      rw [Int.toNat_of_nonneg hq]
      have hp : p = n - q := by omega
      rw [hp]) ≫ (s.proj q.toNat).op
  else 0

/-- Each positive descender row is the literal original cone projection. -/
@[simp]
theorem productTotalNatDescRow_nat (n : ℤ) (s : Fan (productTotalNatFamily M n)) (r : ℕ) :
    productTotalNatDescRow M n s (n - (r : ℤ)) (r : ℤ) (by omega) = (s.proj r).op := by
  simp [productTotalNatDescRow]

/-- The native total descender gives the original cone map into the product total. -/
def productTotalNatLift (n : ℤ) (s : Fan (productTotalNatFamily M n)) :
    s.pt ⟶ ((M.total (.down ℤ)).unop).X n :=
  (M.totalDesc (fun p q hpq => productTotalNatDescRow M n s p q hpq)).unop

/-- The computed native descender retains every original positive projection. -/
@[reassoc (attr := simp)]
theorem productTotalNatLift_projection (n : ℤ) (s : Fan (productTotalNatFamily M n)) (r : ℕ) :
    productTotalNatLift M n s ≫ productTotalNatProjection M n r = s.proj r := by
  have h := M.ι_totalDesc (c₁₂ := .down ℤ) (i₁₂ := n)
    (fun p q hpq => productTotalNatDescRow M n s p q hpq)
    (n - (r : ℤ)) (r : ℤ) (by change n - (r : ℤ) + (r : ℤ) = n; omega)
  simpa only [productTotalNatLift, productTotalNatProjection, productTotalProjection,
    CategoryTheory.unop_comp, productTotalNatDescRow_nat, Quiver.Hom.unop_op] using
      congrArg Quiver.Hom.unop h

/-- Vanishing in negative resolution degree earns the Nat-product
universal property of the actual original total term. -/
def productTotalNatFanIsLimit
    (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q)) (n : ℤ) :
    IsLimit (productTotalNatFan M n) :=
  Fan.IsLimit.mk _ (productTotalNatLift M n)
    (fun s r => productTotalNatLift_projection M n s r)
    (fun s m hm => by
      have h : m.op = M.totalDesc (fun p q hpq => productTotalNatDescRow M n s p q hpq) := by
        apply HomologicalComplex₂.total.hom_ext (.down ℤ)
        intro p q hpq
        by_cases hq : 0 ≤ q
        · lift q to ℕ using hq
          have hp : p = n - (q : ℤ) := by
            change p + (q : ℤ) = n at hpq
            omega
          subst p
          rw [M.ι_totalDesc]
          simpa only [productTotalNatFan, productTotalNatProjection, productTotalProjection,
            CategoryTheory.op_comp, Quiver.Hom.op_unop, productTotalNatDescRow_nat] using
              congrArg Quiver.Hom.op (hm q)
        · exact (hneg p q (lt_of_not_ge hq)).eq_of_src _ _
      simpa only [productTotalNatLift, Quiver.Hom.unop_op] using congrArg Quiver.Hom.unop h)

/-- The supplied total and actual negative-resolution vanishing provide
the countable product of the original diagonal cells. -/
def productTotalNatHasProduct
    (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q)) (n : ℤ) :
    HasProduct (productTotalNatFamily M n) :=
  HasLimit.mk ⟨productTotalNatFan M n, productTotalNatFanIsLimit M hneg n⟩

section ProductChart

variable (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))

local instance productTotalNatFamily_hasProduct (n : ℤ) : HasProduct (productTotalNatFamily M n) :=
  productTotalNatHasProduct M hneg n

include hneg in
/-- The actual original total term has its earned Nat-indexed product chart. -/
def productTotalNatTermIso (n : ℤ) :
    ((M.total (.down ℤ)).unop).X n ≅ ∏ᶜ (productTotalNatFamily M n) :=
  IsLimit.conePointUniqueUpToIso (productTotalNatFanIsLimit M hneg n)
    (productIsProduct (productTotalNatFamily M n))

/-- Every chart component is the original native total projection. -/
@[reassoc (attr := simp)]
theorem productTotalNatTermIso_hom_π (n : ℤ) (r : ℕ) :
    (productTotalNatTermIso M hneg n).hom ≫ Pi.π (productTotalNatFamily M n) r =
      productTotalNatProjection M n r :=
  IsLimit.conePointUniqueUpToIso_hom_comp (productTotalNatFanIsLimit M hneg n)
    (productIsProduct (productTotalNatFamily M n)) (Discrete.mk r)

end ProductChart

end HomologicalComplex₂
