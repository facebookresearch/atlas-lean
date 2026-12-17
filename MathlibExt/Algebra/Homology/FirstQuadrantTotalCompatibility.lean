/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.FirstQuadrantTotalCoordinates

/-!
# Differential compatibility of the original translated total

The coordinate Iso retains the phase `ε(a)^j`. That phase corrects
the change from horizontal index `a + i` to `i` in the vertical
total differential. At the two boundary indices, the actual original
outside-support cells are zero. Native component isomorphisms then
give the original restricted-total Iso. Arbitrary bicomplex maps
commute with that same comparison on every original summand.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    [(ComplexShape.down ℤ).TensorSigns]

private theorem integerTensorSign_natCast (i : ℕ) :
    (ComplexShape.down ℤ).ε (i : ℤ) = (-1 : ℤˣ) ^ i := by
  induction i with
  | zero => simp only [Nat.cast_zero, ComplexShape.ε_zero, pow_zero]
  | succ i ih =>
      have h := ComplexShape.ε_succ (c := ComplexShape.down ℤ)
        (p := (i : ℤ) + 1) (q := (i : ℤ)) (by change (i : ℤ) + 1 = (i : ℤ) + 1; rfl)
      have hn := congrArg (fun x : ℤˣ => -x) h
      simp only [neg_neg] at hn
      simp only [Nat.cast_add, Nat.cast_one]
      rw [← hn, ih, pow_succ, mul_neg_one]

/-- The actual translated phase accounts for the native vertical total signs. -/
theorem firstQuadrantTotalPhase_vertical (a : ℤ) (i j : ℕ) :
    firstQuadrantTotalPhase a (j + 1) * (ComplexShape.down ℤ).ε (a + (i : ℤ)) =
      (-1 : ℤˣ) ^ i * firstQuadrantTotalPhase a j := by
  rw [firstQuadrantTotalPhase, pow_succ, ComplexShape.ε_add, integerTensorSign_natCast]
  change ((ComplexShape.down ℤ).ε a ^ j * (ComplexShape.down ℤ).ε a) *
      ((ComplexShape.down ℤ).ε a * (-1 : ℤˣ) ^ i) =
    (-1 : ℤˣ) ^ i * (ComplexShape.down ℤ).ε a ^ j
  calc
    _ = (ComplexShape.down ℤ).ε a ^ j *
        ((ComplexShape.down ℤ).ε a * (ComplexShape.down ℤ).ε a) * (-1 : ℤˣ) ^ i := by
      ac_rfl
    _ = _ := by rw [Int.units_mul_self, mul_one, mul_comm]

variable (M : HomologicalComplex₂ C (.down ℤ) (.down ℤ)) (a : ℤ)
    [M.HasTotal (.down ℤ)]

local notation "B" => (firstQuadrantRestrictionFunctor (C := C) a).obj M

private theorem firstQuadrantTotal_horizontal
    (hlow : ∀ p q : ℤ, p < a → IsZero ((M.X p).X q))
    (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))
    (i j n m : ℕ) (h : i + j = n) (hnm : m + 1 = n) :
    firstQuadrantTotalPhase a j •
        M.d₁ (.down ℤ) (a + (i : ℤ)) (j : ℤ) (a + (m : ℤ)) =
      B.d₁ (.down ℕ) i j m ≫ (firstQuadrantTotalXIso M a hlow hneg m).hom := by
  cases i with
  | zero =>
      simp only [Nat.cast_zero, add_zero]
      have hd : (M.d a (a - 1)).f (j : ℤ) = 0 :=
        (hlow (a - 1) (j : ℤ) (by omega)).eq_of_tgt _ _
      rw [B.d₁_eq_zero (.down ℕ) 0 j m (by
        change ¬ ((ComplexShape.down ℕ).next 0 + 1 = 0); omega), zero_comp,
        M.d₁_eq' (.down ℤ) (by change (a - 1) + 1 = a; omega) (j : ℤ) (a + (m : ℤ)),
        hd, zero_comp, smul_zero, smul_zero]
  | succ i =>
      have hm : i + j = m := by omega
      rw [M.d₁_eq (.down ℤ)
        (by change a + (i : ℤ) + 1 = a + ((i + 1 : ℕ) : ℤ); omega)
        (j : ℤ) (a + (m : ℤ))
        (by change a + (i : ℤ) + (j : ℤ) = a + (m : ℤ); omega),
        B.d₁_eq (.down ℕ) (by change i + 1 = i + 1; rfl) j m hm]
      simp only [one_smul]
      rw [Category.assoc, ι_firstQuadrantTotalXIso_hom M a hlow hneg i j m hm,
        Linear.comp_units_smul]

private theorem firstQuadrantTotal_vertical
    (hlow : ∀ p q : ℤ, p < a → IsZero ((M.X p).X q))
    (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))
    (i j n m : ℕ) (h : i + j = n) (hnm : m + 1 = n) :
    firstQuadrantTotalPhase a j •
        M.d₂ (.down ℤ) (a + (i : ℤ)) (j : ℤ) (a + (m : ℤ)) =
      B.d₂ (.down ℕ) i j m ≫ (firstQuadrantTotalXIso M a hlow hneg m).hom := by
  cases j with
  | zero =>
      simp only [Nat.cast_zero]
      have hd : (M.X (a + (i : ℤ))).d 0 (-1) = 0 :=
        (hneg (a + (i : ℤ)) (-1) (by omega)).eq_of_tgt _ _
      rw [B.d₂_eq_zero (.down ℕ) i 0 m (by
        change ¬ ((ComplexShape.down ℕ).next 0 + 1 = 0); omega), zero_comp,
        M.d₂_eq' (.down ℤ) (a + (i : ℤ)) (by change -1 + 1 = (0 : ℤ); omega)
          (a + (m : ℤ)), hd, zero_comp, smul_zero, smul_zero]
  | succ j =>
      have hm : i + j = m := by omega
      rw [M.d₂_eq (.down ℤ) (a + (i : ℤ))
        (by change (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ); omega) (a + (m : ℤ))
        (by change a + (i : ℤ) + (j : ℤ) = a + (m : ℤ); omega),
        B.d₂_eq (.down ℕ) i (by change j + 1 = j + 1; rfl) m hm]
      rw [Linear.units_smul_comp, Category.assoc,
        ι_firstQuadrantTotalXIso_hom M a hlow hneg i j m hm,
        Linear.comp_units_smul, smul_smul, smul_smul]
      change (firstQuadrantTotalPhase a (j + 1) *
          (ComplexShape.down ℤ).ε (a + (i : ℤ))) • _ =
        ((ComplexShape.down ℕ).ε i * firstQuadrantTotalPhase a j) • _
      rw [ComplexShape.ε_down_ℕ, firstQuadrantTotalPhase_vertical]

/-- The earned original coordinate isomorphisms commute with the actual total differentials. -/
def firstQuadrantTotalIso
    (hlow : ∀ p q : ℤ, p < a → IsZero ((M.X p).X q))
    (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q)) :
    B.total (.down ℕ) ≅
      (M.total (.down ℤ)).restriction (ComplexShape.embeddingUpIntGE a).op :=
  HomologicalComplex.Hom.isoOfComponents (fun n => firstQuadrantTotalXIso M a hlow hneg n)
    (by
      intro n m hnm
      change m + 1 = n at hnm
      apply HomologicalComplex₂.total.hom_ext
      intro i j h
      change B.ιTotal (.down ℕ) i j n h ≫
          ((firstQuadrantTotalXIso M a hlow hneg n).hom ≫
            (M.total (.down ℤ)).d (a + (n : ℤ)) (a + (m : ℤ))) =
        B.ιTotal (.down ℕ) i j n h ≫
          ((B.total (.down ℕ)).d n m ≫ (firstQuadrantTotalXIso M a hlow hneg m).hom)
      calc
        _ = firstQuadrantTotalPhase a j •
            (M.d₁ (.down ℤ) (a + (i : ℤ)) (j : ℤ) (a + (m : ℤ)) +
              M.d₂ (.down ℤ) (a + (i : ℤ)) (j : ℤ) (a + (m : ℤ))) := by
          rw [← Category.assoc, ι_firstQuadrantTotalXIso_hom,
            Linear.units_smul_comp]
          change firstQuadrantTotalPhase a j • (_ ≫ (M.D₁ _ _ _ + M.D₂ _ _ _)) = _
          rw [Preadditive.comp_add, ι_D₁, ι_D₂]
        _ = B.d₁ (.down ℕ) i j m ≫ (firstQuadrantTotalXIso M a hlow hneg m).hom +
            B.d₂ (.down ℕ) i j m ≫ (firstQuadrantTotalXIso M a hlow hneg m).hom := by
          rw [smul_add, firstQuadrantTotal_horizontal M a hlow hneg i j n m h hnm,
            firstQuadrantTotal_vertical M a hlow hneg i j n m h hnm]
        _ = _ := by
          change _ = B.ιTotal (.down ℕ) i j n h ≫
            ((B.D₁ (.down ℕ) n m + B.D₂ (.down ℕ) n m) ≫ _)
          simp only [← Category.assoc, Preadditive.comp_add, Preadditive.add_comp, ι_D₁, ι_D₂])

/-- Original termwise support implies the same support of the actual original total object. -/
theorem isZero_total_X_of_horizontal_bound
    (hlow : ∀ p q : ℤ, p < a → IsZero ((M.X p).X q))
    (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q)) (n : ℤ) (hn : n < a) :
    IsZero ((M.total (.down ℤ)).X n) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex₂.total.hom_ext
  intro p q h
  by_cases hq : q < 0
  · exact (hneg p q hq).eq_of_src _ _
  · have hp : p < a := by change p + q = n at h; omega
    exact (hlow p q hp).eq_of_src _ _

variable {M} {N : HomologicalComplex₂ C (.down ℤ) (.down ℤ)} [N.HasTotal (.down ℤ)]

/-- Every actual bicomplex map commutes with the same original translated total comparison. -/
@[reassoc]
theorem firstQuadrantTotalIso_naturality (f : M ⟶ N)
    (hlowM : ∀ p q : ℤ, p < a → IsZero ((M.X p).X q))
    (hnegM : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))
    (hlowN : ∀ p q : ℤ, p < a → IsZero ((N.X p).X q))
    (hnegN : ∀ p q : ℤ, q < 0 → IsZero ((N.X p).X q)) :
    HomologicalComplex₂.total.map ((firstQuadrantRestrictionFunctor (C := C) a).map f)
        (.down ℕ) ≫ (firstQuadrantTotalIso N a hlowN hnegN).hom =
      (firstQuadrantTotalIso M a hlowM hnegM).hom ≫
        HomologicalComplex.restrictionMap (HomologicalComplex₂.total.map f (.down ℤ))
          (ComplexShape.embeddingUpIntGE a).op := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex₂.total.hom_ext
  intro i j h
  change B.ιTotal (.down ℕ) i j n h ≫
      ((HomologicalComplex₂.total.map
        ((firstQuadrantRestrictionFunctor (C := C) a).map f) (.down ℕ)).f n ≫
          (firstQuadrantTotalXIso N a hlowN hnegN n).hom) =
    B.ιTotal (.down ℕ) i j n h ≫
      ((firstQuadrantTotalXIso M a hlowM hnegM n).hom ≫
        (HomologicalComplex₂.total.map f (.down ℤ)).f (a + (n : ℤ)))
  calc
    _ = (((firstQuadrantRestrictionFunctor (C := C) a).map f).f i).f j ≫
        (firstQuadrantTotalPhase a j • N.ιTotal (.down ℤ) (a + (i : ℤ)) (j : ℤ)
          (a + (n : ℤ)) (by change a + (i : ℤ) + (j : ℤ) = a + (n : ℤ); omega)) := by
      rw [← Category.assoc, ιTotal_map, Category.assoc, ι_firstQuadrantTotalXIso_hom]
    _ = firstQuadrantTotalPhase a j • ((f.f (a + (i : ℤ))).f (j : ℤ) ≫
        N.ιTotal (.down ℤ) (a + (i : ℤ)) (j : ℤ) (a + (n : ℤ))
          (by change a + (i : ℤ) + (j : ℤ) = a + (n : ℤ); omega)) := by
      change (f.f (a + (i : ℤ))).f (j : ℤ) ≫ (firstQuadrantTotalPhase a j • _) = _
      rw [Linear.comp_units_smul]
    _ = _ := by
      symm
      rw [← Category.assoc, ι_firstQuadrantTotalXIso_hom,
        Linear.units_smul_comp, ιTotal_map]

end HomologicalComplex₂
