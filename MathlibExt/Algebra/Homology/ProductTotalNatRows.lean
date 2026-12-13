/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalNatDifferential

/-!
# Finite earlier-row data of the original product total

The native horizontal morphism gives the diagonal row when the total
degrees are consecutive. The signed vertical morphism gives exactly the
immediate earlier resolution row. All other earlier entries are zero.
The original differential equations prove this finite-row presentation
in the earned product charts, including resolution degree zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

universe uC vC

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]

/-- The original horizontal row, with its literal total-degree equality cast. -/
def productTotalNatDiagonal (n m : ℤ) (r : ℕ) :
    productTotalNatFamily M n r ⟶ productTotalNatFamily M m r :=
  if hm : n + 1 = m then
    productTotalNatHorizontal M n r ≫ eqToHom (congrArg (fun t => productTotalNatFamily M t r) hm)
  else 0

/-- The signed vertical row is the only earlier input row of the actual
cochain differential; the two original index equalities are retained. -/
def productTotalNatEarlier (n m : ℤ) (r : ℕ) (k : Fin r) :
    productTotalNatFamily M n k.val ⟶ productTotalNatFamily M m r :=
  if hm : n + 1 = m then
    if hk : k.val + 1 = r then
      productTotalNatVertical M n k.val ≫ eqToHom (congrArg2 (productTotalNatFamily M) hm hk)
    else 0
  else 0

section ProductChart

variable (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))

local instance productTotalNatFamily_hasProduct (n : ℤ) : HasProduct (productTotalNatFamily M n) :=
  productTotalNatHasProduct M hneg n

/-- The actual signed total differential has its earned finite
earlier-row product formula in every original total and resolution degree. -/
theorem productTotalNatDifferential_rows (n m : ℤ) (r : ℕ) :
    ((M.total (.down ℤ)).unop).d n m ≫ (productTotalNatTermIso M hneg m).hom ≫
        Pi.π (productTotalNatFamily M m) r =
      (productTotalNatTermIso M hneg n).hom ≫
        (Pi.π (productTotalNatFamily M n) r ≫ productTotalNatDiagonal M n m r +
          ∑ k : Fin r, Pi.π (productTotalNatFamily M n) k.val ≫
            productTotalNatEarlier M n m r k) := by
  classical
  by_cases hm : n + 1 = m
  · subst m
    cases r with
    | zero =>
        simpa [productTotalNatDiagonal, productTotalNatEarlier, Preadditive.comp_add,
          Category.assoc] using productTotalNatTermIso_d_zero M hneg n
    | succ r =>
        let last : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
        have hs : (∑ k : Fin (r + 1), Pi.π (productTotalNatFamily M n) k.val ≫
            productTotalNatEarlier M n (n + 1) (r + 1) k) =
          Pi.π (productTotalNatFamily M n) r ≫ productTotalNatVertical M n r := by
          calc
            _ = Pi.π (productTotalNatFamily M n) last.val ≫
                productTotalNatEarlier M n (n + 1) (r + 1) last := by
              apply Finset.sum_eq_single last
              · intro k hk hkl
                have hk' : k.val + 1 ≠ r + 1 := by
                  intro heq
                  apply hkl
                  apply Fin.ext
                  change k.val = r
                  omega
                simp only [productTotalNatEarlier, dif_pos rfl, dif_neg hk', comp_zero]
              · intro hlast
                exact False.elim (hlast (Finset.mem_univ last))
            _ = _ := by
              simp only [last, productTotalNatEarlier, dif_pos rfl, eqToHom_refl,
                Category.comp_id]
        simpa only [productTotalNatDiagonal, dif_pos rfl, eqToHom_refl, Category.comp_id,
          hs, Preadditive.comp_add, Category.assoc] using
            productTotalNatTermIso_d_succ M hneg n r
  · have hrel : ¬ (ComplexShape.down ℤ).symm.Rel n m := hm
    simp only [((M.total (.down ℤ)).unop).shape n m hrel, productTotalNatDiagonal,
      productTotalNatEarlier, dif_neg hm, zero_comp, comp_zero, Finset.sum_const_zero,
      add_zero]

end ProductChart

end HomologicalComplex₂
