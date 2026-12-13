/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.ConnesTail

/-!
# Original degree coordinates in Connes totals

A fixed total degree has at most one cell in each column. Selecting a
column therefore gives a canonical projection onto its original mixed
degree. In total degrees zero and one the unique supported column is
column zero. These object isomorphisms retain the original boundary map.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open CategoryTheory.Preadditive HomologicalComplex HomologicalComplex₂

namespace MixedComplex

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  (M : MixedComplex C) [M.connesBicomplex.HasTotal (ComplexShape.down ℕ)]

/-- The original supported mixed summands determine every map from a Connes
total degree; the unsupported native cells are zero. -/
theorem connesTotal_hom_ext {j : ℕ} {Y : C} {f g : M.connesTotal.X j ⟶ Y}
    (h : ∀ (p n q : ℕ) (hn : n + p = q) (hj : p + q = j),
      M.connesSummandι p n q j hn hj ≫ f = M.connesSummandι p n q j hn hj ≫ g) : f = g := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hj
  by_cases hpq : p ≤ q
  · let n := q - p
    have hn : n + p = q := by dsimp [n]; omega
    apply (cancel_epi (ChainComplex.mixedColumnIso M.underlying p n q hn).inv).1
    simpa only [connesSummandι, Category.assoc] using h p n q hn hj
  · exact (M.connesBicomplex_isZero_cell p q (by omega)).eq_of_src _ _

/-- Select the actual column p of total degree j and read its original mixed degree n. -/
def connesSummandProjection (p n q j : ℕ) (hn : n + p = q) (hj : p + q = j) :
    M.connesTotal.X j ⟶ M.underlying.X n :=
  M.connesBicomplex.totalDesc fun r s hrs => by
    by_cases hr : r = p
    · subst r
      have hs : s = q := by change p + s = j at hrs; omega
      subst s
      exact (ChainComplex.mixedColumnIso M.underlying p n q hn).hom
    · exact 0

/-- Reading the selected original summand gives its original identity. -/
@[reassoc (attr := simp)]
theorem connesSummandι_projection (p n q j : ℕ) (hn : n + p = q) (hj : p + q = j) :
    M.connesSummandι p n q j hn hj ≫ M.connesSummandProjection p n q j hn hj =
      𝟙 (M.underlying.X n) := by
  simp [connesSummandι, connesSummandProjection, Category.assoc]

/-- Every different column is killed by the actual coordinate projection. -/
@[reassoc]
theorem connesSummandι_projection_ne (p n q r m s j : ℕ)
    (hn : n + p = q) (hj : p + q = j) (hm : m + r = s) (hs : r + s = j) (hr : r ≠ p) :
    M.connesSummandι r m s j hm hs ≫ M.connesSummandProjection p n q j hn hj = 0 := by
  simp [connesSummandι, connesSummandProjection, hr, Category.assoc]

/-- The original mixed degree zero is the actual Connes total degree zero. -/
def connesDegreeZeroIso : M.underlying.X 0 ≅ M.connesTotal.X 0 where
  hom := M.connesSummandι 0 0 0 0 rfl rfl
  inv := M.connesSummandProjection 0 0 0 0 rfl rfl
  hom_inv_id := M.connesSummandι_projection 0 0 0 0 rfl rfl
  inv_hom_id := by
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    have hp : p = 0 := by change p + q = 0 at h; omega
    have hq : q = 0 := by change p + q = 0 at h; omega
    subst p
    subst q
    simp [connesSummandProjection, connesSummandι, Category.assoc]

/-- In total degree one the only supported cell is original mixed degree one
in column zero; the remaining cell is the native zero cell. -/
def connesDegreeOneIso : M.underlying.X 1 ≅ M.connesTotal.X 1 where
  hom := M.connesSummandι 0 1 1 1 rfl rfl
  inv := M.connesSummandProjection 0 1 1 1 rfl rfl
  hom_inv_id := M.connesSummandι_projection 0 1 1 1 rfl rfl
  inv_hom_id := by
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    by_cases hp : p = 0
    · subst p
      have hq : q = 1 := by change 0 + q = 1 at h; omega
      subst q
      simp [connesSummandProjection, connesSummandι, Category.assoc]
    · have hp' : p = 1 := by change p + q = 1 at h; omega
      have hq : q = 0 := by change p + q = 1 at h; omega
      subst p
      subst q
      exact (M.connesBicomplex_isZero_cell 1 0 (by omega)).eq_of_src _ _

/-- The original degree-one boundary is unchanged under the two canonical
low-degree Connes object isomorphisms. -/
@[reassoc]
theorem connesDegreeOneIso_hom_d :
    M.connesDegreeOneIso.hom ≫ M.connesTotal.d 1 0 =
      M.underlying.d 1 0 ≫ M.connesDegreeZeroIso.hom :=
  M.connesSummandι_d_zero_column 0 1 0 1 0 rfl rfl rfl rfl

/-- The same original boundary formula holds in the inverse coordinates. -/
@[reassoc]
theorem connes_d_connesDegreeZeroIso_inv :
    M.connesTotal.d 1 0 ≫ M.connesDegreeZeroIso.inv =
      M.connesDegreeOneIso.inv ≫ M.underlying.d 1 0 := by
  apply (cancel_epi M.connesDegreeOneIso.hom).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, connesDegreeOneIso_hom_d, Category.assoc,
    M.connesDegreeZeroIso.hom_inv_id, Category.comp_id]

/-- If both original operators vanish, every actual Connes differential
vanishes. The statement concerns the original b and B, with no total-map
equation assumed as input. -/
theorem connesTotal_d_eq_zero_of_operators_eq_zero
    (hb : ∀ i j : ℕ, M.underlying.d i j = 0) (hB : ∀ n : ℕ, M.B n = 0)
    (i j : ℕ) : M.connesTotal.d i j = 0 := by
  by_cases hij : (ComplexShape.down ℕ).Rel i j
  · have hi : i = j + 1 := by change j + 1 = i at hij; omega
    subst i
    apply connesTotal_hom_ext M
    intro p n q hn h
    rw [comp_zero]
    cases p with
    | zero =>
      cases n with
      | zero => change 0 + q = j + 1 at h; omega
      | succ n =>
        rw [connesSummandι_d_zero_column M n q n (j + 1) j hn rfl h (by omega),
          hb, zero_comp]
    | succ p =>
      cases n with
      | zero =>
        rw [connesSummandι_d_zero_degree M p q (j + 1) j hn h (by omega),
          hB, zero_comp]
      | succ n =>
        rw [connesSummandι_d M p n q (j + 1) j hn h (by omega),
          hB, hb, zero_comp, zero_comp, zero_add]
  · exact M.connesTotal.shape i j hij

end MixedComplex
