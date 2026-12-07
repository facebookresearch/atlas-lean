/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.Homotopy.Connes

/-!
# Original mixed-degree coordinates of the Connes homotopy

The column homotopy carries (-1)^p. The two total-flip signs at (p,q) and
(p,q+1) cancel this sign. Consequently the actual Connes homotopy keeps the
column and applies the original degree-one homotopy with positive coefficient.

The formulas use the original supported summand inclusions. They describe
chain-level values before passage to homology.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace MixedComplex.Homotopy

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {M N : MixedComplex C} {f g : M ⟶ N}

local notation "c" => ComplexShape.down ℕ

variable [M.connesBicomplex.HasTotal c] [N.connesBicomplex.HasTotal c]
  [M.connesBicomplex.flip.HasTotal c] [N.connesBicomplex.flip.HasTotal c]

/-- The three signs introduced by the column and the two total flips multiply to one. -/
theorem connesHomotopy_sign_product (p q : ℕ) :
    ((-1 : ℤˣ) ^ (p * q)) * ((-1 : ℤˣ) ^ (p * (q + 1))) *
      ((-1 : ℤˣ) ^ p) = 1 := by
  rw [Nat.mul_add, Nat.mul_one, pow_add]
  simp only [← mul_assoc, Int.units_mul_self, one_mul]

/-- The actual total homotopy applies the original homotopy inside each
supported mixed-degree summand, without an extra sign or column shift. -/
@[reassoc]
theorem connesSummandι_hom (h : MixedComplex.Homotopy f g)
    (p n q j : ℕ) (hn : n + p = q) (hj : p + q = j) :
    M.connesSummandι p n q j hn hj ≫ h.connesTotal.hom j (j + 1) =
      h.underlying.hom n (n + 1) ≫
        N.connesSummandι p (n + 1) (q + 1) (j + 1) (by omega) (by omega) := by
  rw [connesTotal_hom]
  unfold MixedComplex.connesSummandι
  simp only [Category.assoc]
  rw [HomologicalComplex₂.ιTotal_totalFlipIso_f_inv_assoc]
  simp only [Linear.units_smul_comp, Category.assoc,
    HomologicalComplex₂.totalMapHomotopy₁]
  rw [HomologicalComplex₂.ιTotal_totalHomotopy₁Hom_assoc h.connesFlip c
    (q + 1) q p j (j + 1) (by change q + p = j; omega) ((ComplexShape.down ℕ).prev_eq' (by rfl))]
  have hε : ComplexShape.ε₁ c c c (q + 1, p) = (1 : ℤˣ) := rfl
  simp only [hε, one_smul, connesFlip, connesFlipComponent_f]
  rw [N.connesBicomplex.flip.ιTotalOrZero_eq c (q + 1) p (j + 1)
    (by change q + 1 + p = j + 1; omega)]
  rw [HomologicalComplex₂.ιTotal_totalFlipIso_f_hom]
  rw [ChainComplex.mixedColumnMapHomotopy_coordinates h.underlying
    p n (n + 1) q (q + 1) hn (by omega)]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id,
    ComplexShape.σ_down_ℕ, smul_smul]
  simp only [← mul_assoc]
  rw [connesHomotopy_sign_product, one_smul]

/-- Postcomposition retains the same coordinate formula with an arbitrary
actual target map. -/
theorem connesSummandι_hom_comp (h : MixedComplex.Homotopy f g)
    (p n q j : ℕ) (hn : n + p = q) (hj : p + q = j)
    {X : C} (a : N.connesTotal.X (j + 1) ⟶ X) :
    M.connesSummandι p n q j hn hj ≫ h.connesTotal.hom j (j + 1) ≫ a =
      h.underlying.hom n (n + 1) ≫
        N.connesSummandι p (n + 1) (q + 1) (j + 1) (by omega) (by omega) ≫ a :=
  h.connesSummandι_hom_assoc p n q j hn hj a

end MixedComplex.Homotopy

namespace MixedComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  (M : MixedComplex C) [M.connesBicomplex.HasTotal (ComplexShape.down ℕ)]

/-- The native coproduct descent reads one supported mixed-degree coordinate
and sends every other cell to zero. -/
@[implicit_reducible]
def connesSummandπ (p n q j : ℕ) (hn : n + p = q) :
    M.connesTotal.X j ⟶ M.underlying.X n :=
  M.connesBicomplex.totalDesc (fun r s _ => by
    by_cases hr : r = p
    · subst r
      by_cases hs : s = q
      · subst s
        exact (ChainComplex.mixedColumnIso M.underlying p n q hn).hom
      · exact 0
    · exact 0)

/-- The coordinate reader is an actual retraction of its original summand inclusion. -/
@[reassoc (attr := simp)]
theorem connesSummandι_π (p n q j : ℕ) (hn : n + p = q) (hj : p + q = j) :
    M.connesSummandι p n q j hn hj ≫ M.connesSummandπ p n q j hn =
      𝟙 (M.underlying.X n) := by
  simp [connesSummandι, connesSummandπ, Category.assoc]

/-- Maps from the actual Connes total are determined by their supported original
mixed-degree coordinates; the omitted cells are the native zero extensions. -/
theorem connesSummandι_hom_ext {j : ℕ} {X : C} {a b : M.connesTotal.X j ⟶ X}
    (h : ∀ (p n q : ℕ) (hn : n + p = q) (hj : p + q = j),
      M.connesSummandι p n q j hn hj ≫ a =
        M.connesSummandι p n q j hn hj ≫ b) : a = b := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hj
  by_cases hpq : p ≤ q
  · let n := q - p
    have hn : n + p = q := Nat.sub_add_cancel hpq
    let e := ChainComplex.mixedColumnIso M.underlying p n q hn
    apply (cancel_epi e.inv).1
    simpa only [e, connesSummandι, Category.assoc] using h p n q hn hj
  · exact (M.connesBicomplex_isZero_cell p q (by omega)).eq_of_src _ _

end MixedComplex

namespace MixedComplex.Homotopy

variable {C : Type u} [Category.{v} C] [Abelian C]
  {M N P : MixedComplex C} {f g k : M ⟶ N}

/-- Totalized mixed homotopies respect precomposition by the actual Connes map. -/
theorem connesTotal_compLeft (h : MixedComplex.Homotopy f g) (a : P ⟶ M) (j : ℕ) :
    ((connesTotalFunctor (C := C)).map a).f j ≫ h.connesTotal.hom j (j + 1) =
      (h.compLeft a).connesTotal.hom j (j + 1) := by
  apply connesSummandι_hom_ext (M := P)
  intro p n q hn hj
  have ha := connesSummandι_naturality a p n q j hn hj
  change P.connesSummandι p n q j hn hj ≫
    ((connesTotalFunctor (C := C)).map a).f j =
      a.underlying.f n ≫ M.connesSummandι p n q j hn hj at ha
  rw [← Category.assoc, ha, Category.assoc,
    h.connesSummandι_hom p n q j hn hj,
    (h.compLeft a).connesSummandι_hom p n q j hn hj]
  simp only [compLeft, _root_.Homotopy.compLeft, Category.assoc]

/-- Totalized mixed homotopies respect postcomposition in the shifted target degree. -/
theorem connesTotal_compRight (h : MixedComplex.Homotopy f g) (a : N ⟶ P) (j : ℕ) :
    h.connesTotal.hom j (j + 1) ≫ ((connesTotalFunctor (C := C)).map a).f (j + 1) =
      (h.compRight a).connesTotal.hom j (j + 1) := by
  apply connesSummandι_hom_ext (M := M)
  intro p n q hn hj
  have ha := connesSummandι_naturality a p (n + 1) (q + 1) (j + 1)
    (by omega) (by omega)
  change N.connesSummandι p (n + 1) (q + 1) (j + 1) (by omega) (by omega) ≫
    ((connesTotalFunctor (C := C)).map a).f (j + 1) =
      a.underlying.f (n + 1) ≫
        P.connesSummandι p (n + 1) (q + 1) (j + 1) (by omega) (by omega) at ha
  rw [← Category.assoc, h.connesSummandι_hom p n q j hn hj, Category.assoc,
    ha,
    (h.compRight a).connesSummandι_hom p n q j hn hj]
  simp only [compRight, _root_.Homotopy.compRight, Category.assoc]

/-- The actual total homotopy changes sign when the mixed homotopy is reversed. -/
theorem connesTotal_symm_hom (h : MixedComplex.Homotopy f g) (j : ℕ) :
    h.symm.connesTotal.hom j (j + 1) = -h.connesTotal.hom j (j + 1) := by
  apply connesSummandι_hom_ext (M := M)
  intro p n q hn hj
  rw [Preadditive.comp_neg, h.connesSummandι_hom p n q j hn hj,
    h.symm.connesSummandι_hom p n q j hn hj]
  simp only [symm, _root_.Homotopy.symm, Pi.neg_apply, Preadditive.neg_comp]

/-- Successive mixed homotopies add on every actual Connes-total component. -/
theorem connesTotal_trans_hom (h : MixedComplex.Homotopy f g)
    (h' : MixedComplex.Homotopy g k) (j : ℕ) :
    (h.trans h').connesTotal.hom j (j + 1) =
      h.connesTotal.hom j (j + 1) + h'.connesTotal.hom j (j + 1) := by
  apply connesSummandι_hom_ext (M := M)
  intro p n q hn hj
  rw [Preadditive.comp_add, h.connesSummandι_hom p n q j hn hj,
    h'.connesSummandι_hom p n q j hn hj,
    (h.trans h').connesSummandι_hom p n q j hn hj]
  simp only [trans, _root_.Homotopy.trans, Pi.add_apply, Preadditive.add_comp]

end MixedComplex.Homotopy
