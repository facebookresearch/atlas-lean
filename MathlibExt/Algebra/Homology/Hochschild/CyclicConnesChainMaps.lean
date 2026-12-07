/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesDifferentials
import Mathlib.Tactic

/-!
# Actual chain maps between the two cyclic totals

The even/odd coordinate maps satisfy the chain-map equations by the native
b-prime contraction and the original norm and one-minus-cyclic identities.
Both comparisons retain the original column-zero inclusion.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe u v

namespace ModuleCat.Algebra.Hochschild.CyclicConnes

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]
local notation "c" => ComplexShape.down ℕ
local notation "W" => NonUnital.chainLevel k A A

@[reassoc]
theorem projectionCell_even (p q j : ℕ) (h : 2 * p + q = j) :
    projectionCell k A (2 * p) q j h = connesι k A p q j h := by
  have hp : (2 * p) % 2 = 0 := by omega
  have hd : (2 * p) / 2 = p := by omega
  simp only [projectionCell, dif_pos hp, hd]

@[reassoc]
theorem projectionCell_odd (p q j : ℕ) (h : (2 * p + 1) + q = j) :
    projectionCell k A (2 * p + 1) q j h =
      s k A q ≫ a k A (q + 1) ≫ connesι k A p (q + 1) j (by omega) := by
  have hp : (2 * p + 1) % 2 ≠ 0 := by omega
  have hd : (2 * p + 1) / 2 = p := by omega
  simp only [projectionCell, dif_neg hp, hd]

/-- Supported original mixed terms determine a map out of the regular total. -/
theorem connes_hom_ext {j : ℕ} {X : ModuleCat.{max u v} k}
    {f g : (regularTotal k A).X j ⟶ X}
    (h : ∀ p n (hj : 2 * p + n = j), connesι k A p n j hj ≫ f =
      connesι k A p n j hj ≫ g) : f = g := by
  apply total.hom_ext
  intro p q hj
  by_cases hpq : p ≤ q
  · apply (cancel_epi ((regularMixed k A).connesDoubleData.objIso p q hpq).inv).1
    have e := h p (q - p) (by omega)
    simpa only [connesι, MixedComplex.connesSummandι,
      MixedComplex.connesDoubleData, MixedComplex.connesBicomplexCellIso,
      Nat.sub_add_cancel hpq, Category.assoc] using e
  · exact ((regularMixed k A).connesDoubleData.isZero p q (by omega)).eq_of_src _ _

/-- The original unit contraction controls the odd-column projection in degree zero. -/
@[reassoc]
theorem sa_d_zero :
    (s k A 0 ≫ a k A 1) ≫ (NonUnital.bComplex k A).d 1 0 = a k A 0 := by
  rw [Category.assoc, a_d, ← Category.assoc, (contraction k A).contraction_zero,
    Category.id_comp]

/-- The original positive-degree contraction controls the same projection. -/
@[reassoc]
theorem sa_d_succ (n : ℕ) :
    (s k A (n + 1) ≫ a k A (n + 2)) ≫
        (NonUnital.bComplex k A).d (n + 2) (n + 1) =
      a k A (n + 1) -
        ((NonUnital.bPrimeComplex k A).d (n + 1) n ≫ s k A n) ≫ a k A (n + 1) := by
  rw [Category.assoc, a_d, ← Category.assoc,
    (contraction k A).contraction_sd_succ, Preadditive.sub_comp, Category.id_comp]

/-- The apparent extra lower-column term is zero by the original aN identity. -/
@[reassoc (attr := simp)]
theorem sa_B_zero (n : ℕ) :
    (s k A n ≫ a k A (n + 1)) ≫ (regularMixed k A).B (n + 1) = 0 := by
  rw [B_eq, Category.assoc, ← Category.assoc (a k A (n + 1)),
    a_N, zero_comp, comp_zero]

/-- The inverse-direction correction has no extra B term either. -/
@[reassoc (attr := simp)]
theorem B_N_s_zero (n : ℕ) :
    (regularMixed k A).B n ≫ N k A (n + 1) ≫ s k A (n + 1) = 0 := by
  rw [B_eq, Category.assoc, Category.assoc, ← Category.assoc (a k A (n + 1)),
    a_N, zero_comp, comp_zero]

/-- The difference between the norm term and its upper contraction term is
the lower regular-boundary correction. -/
@[reassoc]
theorem N_s_d_succ (n : ℕ) :
    N k A (n + 1) - (N k A (n + 1) ≫ s k A (n + 1)) ≫
      (NonUnital.bPrimeComplex k A).d (n + 2) (n + 1) =
    ((NonUnital.bComplex k A).d (n + 1) n ≫ N k A n) ≫ s k A n := by
  rw [Category.assoc, (contraction k A).contraction_sd_succ,
    Preadditive.comp_sub, Category.comp_id, sub_sub_cancel,
    ← Category.assoc, N_d]

/-- The original cyclic generators verify the projection chain equation. -/
theorem projectionF_comm (j j' : ℕ) (hj : c.Rel j j') :
    projectionF k A j ≫ (regularTotal k A).d j j' =
      (alternatingTotal k A).d j j' ≫ projectionF k A j' := by
  change j' + 1 = j at hj
  apply total.hom_ext
  intro p q hpq
  have hpar : ∃ r, p = 2 * r ∨ p = 2 * r + 1 := ⟨p / 2, by omega⟩
  rcases hpar with ⟨r, hp | hp⟩
  · subst p
    cases r with
    | zero =>
        have hq : ∃ n, q = n + 1 := by
          change j' + 1 = j at hj
          exact ⟨j', by omega⟩
        obtain ⟨n, rfl⟩ := hq
        rw [cyclicι_projection, projectionCell_even, connesι_d_zero_column k A n j j'
          (by omega) (by omega), cyclicι_d_zero_column k A n j j' (by omega) (by omega),
          Category.assoc, cyclicι_projection, projectionCell_even]
    | succ r =>
        cases q with
        | zero =>
            rw [cyclicι_projection, projectionCell_even,
              connesι_d_zero_degree k A r j j' (by omega) (by omega),
              cyclicι_d_zero_degree k A (2 * r + 1) j j' (by omega) (by omega),
              Category.assoc, cyclicι_projection, projectionCell_odd, B_eq]
            have ho : ¬ Even (2 * r + 1) := by omega
            simp only [if_neg ho, Category.assoc]
        | succ n =>
            rw [cyclicι_projection, projectionCell_even,
              connesι_d k A r n j j' (by omega) (by omega),
              cyclicι_d k A (2 * r + 1) n j j' (by omega) (by omega),
              Preadditive.add_comp, Category.assoc, cyclicι_projection, projectionCell_odd,
              Category.assoc, cyclicι_projection, projectionCell_even,
              NonUnital.signedVertical_eq, B_eq]
            have he : Even (2 * (r + 1)) := ⟨r + 1, by omega⟩
            have ho : ¬ Even (2 * r + 1) := by omega
            simp only [if_pos he, if_neg ho, Category.assoc]
  · subst p
    cases r with
    | zero =>
        cases q with
        | zero =>
            rw [cyclicι_projection, projectionCell_odd, Category.assoc,
              connesι_d_zero_column k A 0 j j' (by omega) (by omega),
              ← Category.assoc, sa_d_zero,
              cyclicι_d_zero_degree k A 0 j j' (by omega) (by omega),
              Category.assoc, cyclicι_projection, projectionCell_even]
            simp only [even_zero, if_true, Category.assoc]
        | succ n =>
            rw [cyclicι_projection, projectionCell_odd, Category.assoc,
              connesι_d_zero_column k A (n + 1) j j' (by omega) (by omega),
              ← Category.assoc, sa_d_succ,
              cyclicι_d k A 0 n j j' (by omega) (by omega),
              Preadditive.add_comp, Category.assoc, cyclicι_projection, projectionCell_even,
              Category.assoc, cyclicι_projection, projectionCell_odd, NonUnital.signedVertical_eq]
            have ho : ¬ Even 1 := by decide
            simp only [even_zero, if_true, if_neg ho, Preadditive.neg_comp,
              Preadditive.sub_comp, Category.assoc, sub_eq_add_neg]
    | succ r =>
        cases q with
        | zero =>
            rw [cyclicι_projection, projectionCell_odd, Category.assoc,
              connesι_d k A r 0 j j' (by omega) (by omega),
              Preadditive.comp_add, ← Category.assoc, sa_B_zero, zero_comp, zero_add,
              ← Category.assoc, sa_d_zero,
              cyclicι_d_zero_degree k A (2 * (r + 1)) j j' (by omega) (by omega),
              Category.assoc, cyclicι_projection, projectionCell_even]
            have he : Even (2 * (r + 1)) := ⟨r + 1, by omega⟩
            simp only [if_pos he, Category.assoc]
        | succ n =>
            rw [cyclicι_projection, projectionCell_odd, Category.assoc,
              connesι_d k A r (n + 1) j j' (by omega) (by omega),
              Preadditive.comp_add, ← Category.assoc, sa_B_zero, zero_comp, zero_add,
              ← Category.assoc, sa_d_succ,
              cyclicι_d k A (2 * (r + 1)) n j j' (by omega) (by omega),
              Preadditive.add_comp, Category.assoc, cyclicι_projection, projectionCell_even,
              Category.assoc, cyclicι_projection, projectionCell_odd, NonUnital.signedVertical_eq]
            have he : Even (2 * (r + 1)) := ⟨r + 1, by omega⟩
            have ho : ¬ Even (2 * (r + 1) + 1) := by omega
            simp only [if_pos he, if_neg ho, Preadditive.neg_comp,
              Preadditive.sub_comp, Category.assoc, sub_eq_add_neg]

/-- The original Connes generators verify the inverse-direction chain equation. -/
theorem inclusionF_comm (j j' : ℕ) (hj : c.Rel j j') :
    inclusionF k A j ≫ (alternatingTotal k A).d j j' =
      (regularTotal k A).d j j' ≫ inclusionF k A j' := by
  change j' + 1 = j at hj
  apply connes_hom_ext k A
  intro p n hpn
  rw [connesι_inclusion_assoc]
  cases p with
  | zero =>
      have hn : ∃ q, n = q + 1 := by
        change j' + 1 = j at hj
        exact ⟨j', by omega⟩
      obtain ⟨q, rfl⟩ := hn
      simp only [inclusionOriginal, zero_mul, add_zero]
      rw [cyclicι_d_zero_column k A q j j' (by omega) (by omega),
        connesι_d_zero_column k A q j j' (by omega) (by omega),
        Category.assoc, connesι_inclusion]
      simp only [inclusionOriginal, zero_mul, add_zero]
  | succ p =>
      cases n with
      | zero =>
          simp only [inclusionOriginal, Preadditive.add_comp, Category.assoc]
          rw [cyclicι_d_zero_degree k A (2 * p + 1) j j' (by omega) (by omega),
            cyclicι_d k A (2 * p) 0 j j' (by omega) (by omega),
            connesι_d_zero_degree k A p j j' (by omega) (by omega),
            Category.assoc, connesι_inclusion, NonUnital.signedVertical_eq, B_eq]
          have he : Even (2 * p) := ⟨p, by omega⟩
          have ho : ¬ Even (2 * p + 1) := by omega
          simp only [if_pos he, if_neg ho, Preadditive.comp_add,
            Preadditive.comp_neg, Category.assoc, inclusionOriginal]
          rw [← Category.assoc, (contraction k A).contraction_zero, Category.comp_id]
          cases p <;> simp only [add_zero, N_a_assoc, zero_comp, comp_zero,
            sub_eq_add_neg, Preadditive.comp_add, Category.assoc]
          all_goals abel
      | succ n =>
          simp only [inclusionOriginal, Preadditive.add_comp, Category.assoc]
          rw [cyclicι_d k A (2 * p + 1) n j j' (by omega) (by omega),
            cyclicι_d k A (2 * p) (n + 1) j j' (by omega) (by omega),
            connesι_d k A p n j j' (by omega) (by omega),
            Preadditive.add_comp, Category.assoc, connesι_inclusion,
            Category.assoc, connesι_inclusion, NonUnital.signedVertical_eq, B_eq]
          have he : Even (2 * p) := ⟨p, by omega⟩
          have he' : Even (2 * (p + 1)) := ⟨p + 1, by omega⟩
          have ho : ¬ Even (2 * p + 1) := by omega
          simp only [if_pos he, if_pos he', if_neg ho, Preadditive.comp_add,
            Preadditive.comp_neg, Preadditive.add_comp, Category.assoc, inclusionOriginal]
          rw [← Category.assoc, N_s_d_succ]
          cases p <;> simp only [N_a_assoc, a_N_assoc, zero_comp, comp_zero,
            add_zero, Preadditive.comp_add, Category.assoc]
          all_goals abel

/-- The actual alternating-to-regular chain map. -/
def projection : alternatingTotal k A ⟶ regularTotal k A where
  f := projectionF k A
  comm' := projectionF_comm k A

/-- The actual reverse chain map, with its original odd-column correction. -/
def inclusion : regularTotal k A ⟶ alternatingTotal k A where
  f := inclusionF k A
  comm' := inclusionF_comm k A

end ModuleCat.Algebra.Hochschild.CyclicConnes
