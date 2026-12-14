/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalNatCoordinates

/-!
# The original signed differential in resolution product coordinates

The native horizontal and vertical total differentials give the two
original incoming cell coordinates after unop. In resolution degree zero
the negative vertical cell vanishes. In each successor resolution degree
the only earlier coordinate is its immediate predecessor, with the native
integer sign of the original first degree.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

universe uC vC

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]

/-- The two native total summand equations retain the original
horizontal coordinate and signed vertical coordinate. -/
theorem ιTotal_d_downInt (n p q : ℤ) (hpq : p + q = n + 1) :
    M.ιTotal (.down ℤ) p q (n + 1) hpq ≫ (M.total (.down ℤ)).d (n + 1) n =
      (M.d p (p - 1)).f q ≫ M.ιTotal (.down ℤ) (p - 1) q n
          (by change p - 1 + q = n; omega) +
        p.negOnePow • ((M.X p).d q (q - 1) ≫
          M.ιTotal (.down ℤ) p (q - 1) n (by change p + (q - 1) = n; omega)) := by
  change M.ιTotal (.down ℤ) p q (n + 1) hpq ≫
      (M.D₁ (.down ℤ) (n + 1) n + M.D₂ (.down ℤ) (n + 1) n) = _
  rw [Preadditive.comp_add, M.ι_D₁ (.down ℤ) (n + 1) n p q hpq,
    M.ι_D₂ (.down ℤ) (n + 1) n p q hpq]
  have h₁ : (ComplexShape.down ℤ).Rel p (p - 1) := by change p - 1 + 1 = p; omega
  have h₂ : (ComplexShape.down ℤ).Rel q (q - 1) := by change q - 1 + 1 = q; omega
  rw [M.d₁_eq (.down ℤ) h₁ q n (by change p - 1 + q = n; omega),
    M.d₂_eq (.down ℤ) p h₂ n (by change p + (q - 1) = n; omega)]
  change (1 : ℤˣ) • ((M.d p (p - 1)).f q ≫
      M.ιTotal (.down ℤ) (p - 1) q n _) +
      p.negOnePow • ((M.X p).d q (q - 1) ≫ M.ιTotal (.down ℤ) p (q - 1) n _) = _
  rw [one_smul]

/-- Unop of the actual total summand equations gives the two finite
incoming coordinates of the original cochain differential. -/
@[reassoc]
theorem productTotalProjection_d (n p q : ℤ) (hpq : p + q = n + 1) :
    ((M.total (.down ℤ)).unop).d n (n + 1) ≫ productTotalProjection M p q (n + 1) hpq =
      productTotalProjection M (p - 1) q n (by omega) ≫ ((M.d p (p - 1)).f q).unop +
        productTotalProjection M p (q - 1) n (by omega) ≫
          (p.negOnePow • (M.X p).d q (q - 1)).unop := by
  have h := ιTotal_d_downInt M n p q hpq
  rw [← Linear.units_smul_comp] at h
  simpa only [productTotalProjection, CategoryTheory.unop_comp, CategoryTheory.unop_add] using
    congrArg Quiver.Hom.unop h

/-- The actual horizontal morphism between the two original total-degree cells. -/
def productTotalNatHorizontal (n : ℤ) (r : ℕ) :
    productTotalNatFamily M n r ⟶ productTotalNatFamily M (n + 1) r :=
  ((M.d (n + 1 - (r : ℤ)) (n - (r : ℤ))).f (r : ℤ)).unop

/-- The actual vertical morphism retains its original first-degree sign
and the canonical equality of the original total-degree cell indices. -/
def productTotalNatVertical (n : ℤ) (r : ℕ) :
    productTotalNatFamily M n r ⟶ productTotalNatFamily M (n + 1) (r + 1) :=
  ((n - (r : ℤ)).negOnePow • (M.X (n - (r : ℤ))).d ((r + 1 : ℕ) : ℤ) (r : ℤ)).unop ≫
    eqToHom (by simp only [productTotalNatFamily, Nat.cast_add, Nat.cast_one, add_sub_add_right])

/-- In degree zero the original negative-resolution cell contributes zero,
so the native cochain differential retains exactly the horizontal coordinate. -/
@[reassoc]
theorem productTotalNatProjection_d_zero
    (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q)) (n : ℤ) :
    ((M.total (.down ℤ)).unop).d n (n + 1) ≫ productTotalNatProjection M (n + 1) 0 =
      productTotalNatProjection M n 0 ≫ productTotalNatHorizontal M n 0 := by
  have h := productTotalProjection_d M n (n + 1) 0 (by omega)
  have hv : (M.X (n + 1)).d 0 (-1) = 0 :=
    (hneg (n + 1) (-1) (by omega)).eq_zero_of_tgt _
  simpa [productTotalNatProjection, productTotalNatHorizontal, productTotalProjection, hv] using h

/-- In a positive resolution degree the original differential has exactly
the same-degree horizontal row and immediate-predecessor signed vertical row. -/
@[reassoc]
theorem productTotalNatProjection_d_succ (n : ℤ) (r : ℕ) :
    ((M.total (.down ℤ)).unop).d n (n + 1) ≫ productTotalNatProjection M (n + 1) (r + 1) =
      productTotalNatProjection M n (r + 1) ≫ productTotalNatHorizontal M n (r + 1) +
        productTotalNatProjection M n r ≫ productTotalNatVertical M n r := by
  have h := productTotalProjection_d M n (n - (r : ℤ)) ((r + 1 : ℕ) : ℤ) (by omega)
  simpa only [productTotalNatProjection, productTotalNatHorizontal, productTotalNatVertical,
    productTotalNatFamily, Nat.cast_add, Nat.cast_one, add_sub_add_right,
    sub_add_eq_sub_sub, add_sub_cancel_right, eqToHom_refl, Category.comp_id] using h

section ProductChart

variable (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))

local instance productTotalNatFamily_hasProduct (n : ℤ) : HasProduct (productTotalNatFamily M n) :=
  productTotalNatHasProduct M hneg n

/-- The earned product chart retains the actual zero-resolution differential row. -/
@[reassoc]
theorem productTotalNatTermIso_d_zero (n : ℤ) :
    ((M.total (.down ℤ)).unop).d n (n + 1) ≫ (productTotalNatTermIso M hneg (n + 1)).hom ≫
        Pi.π (productTotalNatFamily M (n + 1)) 0 =
      (productTotalNatTermIso M hneg n).hom ≫ Pi.π (productTotalNatFamily M n) 0 ≫
        productTotalNatHorizontal M n 0 := by
  simp only [Category.assoc, productTotalNatTermIso_hom_π, productTotalNatTermIso_hom_π_assoc]
  exact productTotalNatProjection_d_zero M hneg n

/-- Every earned positive product row has the two original finite
earlier-row coordinates, including the canonical integer sign. -/
@[reassoc]
theorem productTotalNatTermIso_d_succ (n : ℤ) (r : ℕ) :
    ((M.total (.down ℤ)).unop).d n (n + 1) ≫ (productTotalNatTermIso M hneg (n + 1)).hom ≫
        Pi.π (productTotalNatFamily M (n + 1)) (r + 1) =
      (productTotalNatTermIso M hneg n).hom ≫ Pi.π (productTotalNatFamily M n) (r + 1) ≫
          productTotalNatHorizontal M n (r + 1) +
        (productTotalNatTermIso M hneg n).hom ≫ Pi.π (productTotalNatFamily M n) r ≫
          productTotalNatVertical M n r := by
  simp only [Category.assoc, productTotalNatTermIso_hom_π, productTotalNatTermIso_hom_π_assoc]
  exact productTotalNatProjection_d_succ M n r

end ProductChart

end HomologicalComplex₂
