/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public meta import Lean.Elab.Tactic.Omega

/-!
# Ambient homotopies on canonical smart truncations

An arbitrary homotopy of integer-indexed cochain maps induces homotopies on both
canonical smart truncations. No lower or upper bound on the ambient complexes is
needed. The upper construction factors through the canonical monomorphism; the
lower construction factors through the canonical epimorphism.

For the upper cut `b`, a nonzero homotopy component ending in degree `m` has
`m < b`, or its source in the truncated complex is zero. For the lower cut, a
nonzero component starting in degree `n` has `b < n`, or its target is zero.
The component isomorphisms used below are therefore the native interior charts,
with boundary vanishings earned from the support of the truncation itself.

Object and morphism universes are independent. The construction also preserves
degreewise naturality squares between ambient homotopies.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped ZeroObject

universe u v uD vD w w'

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [CategoryWithHomology C]
  {I : Type w} {I' : Type w'} {c : ComplexShape I} {c' : ComplexShape I'}

/-- Away from the lower boundary, the native smart-truncation projection is
an isomorphism in the retained degree. This is an earned component chart. -/
theorem isIso_piTruncGE_f_of_not_boundary
    (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsTruncGE]
    {i : I} {i' : I'} (hi' : e.f i = i') (hi : ¬ e.BoundaryGE i) :
    IsIso ((K.πTruncGE e).f i') := by
  dsimp only [πTruncGE]
  exact (e.isIso_liftExtend_f_iff (K.restrictionToTruncGE' e)
    (K.restrictionToTruncGE'_hasLift e) hi').2
      (K.isIso_restrictionToTruncGE' e i hi)

/-- Away from the upper boundary, the native smart-truncation inclusion is
an isomorphism in the retained degree. This is the opposite component chart. -/
theorem isIso_iotaTruncLE_f_of_not_boundary
    (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsTruncLE]
    {i : I} {i' : I'} (hi' : e.f i = i') (hi : ¬ e.BoundaryLE i) :
    IsIso ((K.ιTruncLE e).f i') := by
  change IsIso (((K.op.πTruncGE e.op).f i').unop)
  letI := isIso_piTruncGE_f_of_not_boundary K.op e.op hi'
    (by simpa only [ComplexShape.Embedding.op_boundaryGE_iff] using hi)
  infer_instance

end HomologicalComplex

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [CategoryWithHomology C]
  {K L K' L' : CochainComplex C ℤ} {f g : K ⟶ L} {f' g' : K' ⟶ L'}


/-- The upper truncation's inclusion is invertible strictly below its cut. -/
theorem isIso_iotaTruncLE_f_of_lt (K : CochainComplex C ℤ) (b n : ℤ) (hn : n < b) :
    IsIso ((K.ιTruncLE b).f n) := by
  let k : ℕ := (b - n).toNat
  have hk : (ComplexShape.embeddingUpIntLE b).f k = n := by
    change b - (k : ℤ) = n
    dsimp only [k]
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  have hboundary : ¬ (ComplexShape.embeddingUpIntLE b).BoundaryLE k := by
    rw [ComplexShape.boundaryLE_embeddingUpIntLE_iff]
    intro hzero
    rw [hzero] at hk
    simp only [ComplexShape.embeddingUpIntLE_f, Nat.cast_zero, sub_zero] at hk
    omega
  exact HomologicalComplex.isIso_iotaTruncLE_f_of_not_boundary K
    (ComplexShape.embeddingUpIntLE b) hk hboundary

/-- The lower truncation's projection is invertible strictly above its cut. -/
theorem isIso_piTruncGE_f_of_lt (K : CochainComplex C ℤ) (b n : ℤ) (hn : b < n) :
    IsIso ((K.πTruncGE b).f n) := by
  let k : ℕ := (n - b).toNat
  have hk : (ComplexShape.embeddingUpIntGE b).f k = n := by
    change b + (k : ℤ) = n
    dsimp only [k]
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  have hboundary : ¬ (ComplexShape.embeddingUpIntGE b).BoundaryGE k := by
    rw [ComplexShape.boundaryGE_embeddingUpIntGE_iff]
    intro hzero
    rw [hzero] at hk
    simp only [ComplexShape.embeddingUpIntGE_f, Nat.cast_zero, add_zero] at hk
    omega
  exact HomologicalComplex.isIso_piTruncGE_f_of_not_boundary K
    (ComplexShape.embeddingUpIntGE b) hk hboundary

/-- A homotopy component on an upper smart truncation. The source inclusion is
followed by the ambient component and the inverse of the earned target chart. -/
def smartTruncLEHomotopyHom (h : _root_.Homotopy f g) (b n m : ℤ) :
    (K.truncLE b).X n ⟶ (L.truncLE b).X m :=
  if hm : m < b then
    letI := isIso_iotaTruncLE_f_of_lt L b m hm
    (K.ιTruncLE b).f n ≫ h.hom n m ≫ inv ((L.ιTruncLE b).f m)
  else 0

/-- The upper component factors the actual ambient homotopy through the
canonical inclusions, in every degree, including the boundary and off support. -/
@[reassoc]
theorem smartTruncLEHomotopyHom_iota
    (h : _root_.Homotopy f g) (b n m : ℤ) :
    smartTruncLEHomotopyHom h b n m ≫ (L.ιTruncLE b).f m =
      (K.ιTruncLE b).f n ≫ h.hom n m := by
  unfold smartTruncLEHomotopyHom
  by_cases hm : m < b
  · rw [dif_pos hm]
    letI := isIso_iotaTruncLE_f_of_lt L b m hm
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · rw [dif_neg hm]
    by_cases hrel : (ComplexShape.up ℤ).Rel m n
    · have hn : b < n := by
        change m + 1 = n at hrel
        omega
      exact ((K.truncLE b).isZero_of_isStrictlyLE b n hn).eq_of_src _ _
    · rw [h.zero n m hrel, zero_comp, comp_zero]

/-- The upper component is zero in all degrees excluded by the cochain shape. -/
theorem smartTruncLEHomotopyHom_zero (h : _root_.Homotopy f g) (b n m : ℤ)
    (hrel : ¬ (ComplexShape.up ℤ).Rel m n) : smartTruncLEHomotopyHom h b n m = 0 := by
  unfold smartTruncLEHomotopyHom
  split_ifs <;> simp only [h.zero n m hrel, comp_zero, zero_comp]

/-- A homotopy component on a lower smart truncation. The inverse of the earned
source chart is followed by the ambient component and the canonical projection. -/
def smartTruncGEHomotopyHom (h : _root_.Homotopy f g) (b n m : ℤ) :
    (K.truncGE b).X n ⟶ (L.truncGE b).X m :=
  if hn : b < n then
    letI := isIso_piTruncGE_f_of_lt K b n hn
    inv ((K.πTruncGE b).f n) ≫ h.hom n m ≫ (L.πTruncGE b).f m
  else 0

/-- The lower component descends the actual ambient homotopy through the
canonical projections, in every degree, including the boundary and off support. -/
@[reassoc]
theorem pi_smartTruncGEHomotopyHom
    (h : _root_.Homotopy f g) (b n m : ℤ) :
    (K.πTruncGE b).f n ≫ smartTruncGEHomotopyHom h b n m =
      h.hom n m ≫ (L.πTruncGE b).f m := by
  unfold smartTruncGEHomotopyHom
  by_cases hn : b < n
  · rw [dif_pos hn]
    letI := isIso_piTruncGE_f_of_lt K b n hn
    simp only [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  · rw [dif_neg hn]
    by_cases hrel : (ComplexShape.up ℤ).Rel m n
    · have hm : m < b := by
        change m + 1 = n at hrel
        omega
      exact ((L.truncGE b).isZero_of_isStrictlyGE b m hm).eq_of_tgt _ _
    · rw [h.zero n m hrel, comp_zero, zero_comp]

/-- The lower component is zero in all degrees excluded by the cochain shape. -/
theorem smartTruncGEHomotopyHom_zero (h : _root_.Homotopy f g) (b n m : ℤ)
    (hrel : ¬ (ComplexShape.up ℤ).Rel m n) : smartTruncGEHomotopyHom h b n m = 0 := by
  unfold smartTruncGEHomotopyHom
  split_ifs <;> simp only [h.zero n m hrel, comp_zero, zero_comp]

end CochainComplex

namespace Homotopy

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [CategoryWithHomology C]
  {K L : CochainComplex C ℤ} {f g : K ⟶ L}


/-- Canonical upper smart truncation preserves an arbitrary ambient cochain
homotopy. The ambient complexes may be unbounded in both directions. -/
def smartTruncLE (h : _root_.Homotopy f g) (b : ℤ) :
    _root_.Homotopy (CochainComplex.truncLEMap f b) (CochainComplex.truncLEMap g b) where
  hom := CochainComplex.smartTruncLEHomotopyHom h b
  zero := CochainComplex.smartTruncLEHomotopyHom_zero h b
  comm n := by
    letI : Mono ((L.ιTruncLE b).f n) := by
      dsimp only [CochainComplex.ιTruncLE]
      infer_instance
    apply (cancel_mono ((L.ιTruncLE b).f n)).1
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n from by change n - 1 + 1 = n; omega)]
    have hf := congr_hom (CochainComplex.ιTruncLE_naturality f b) n
    have hg := congr_hom (CochainComplex.ιTruncLE_naturality g b) n
    simp only [HomologicalComplex.comp_f] at hf hg
    simp only [Preadditive.add_comp, Category.assoc]
    rw [hf, hg, CochainComplex.smartTruncLEHomotopyHom_iota,
      ← (L.ιTruncLE b).comm (n - 1) n,
      CochainComplex.smartTruncLEHomotopyHom_iota_assoc,
      ← Category.assoc, ← (K.ιTruncLE b).comm n (n + 1)]
    have hh := h.comm n
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n from by change n - 1 + 1 = n; omega)] at hh
    simpa only [Preadditive.comp_add, Category.assoc] using
      congrArg (fun z => (K.ιTruncLE b).f n ≫ z) hh

/-- Canonical lower smart truncation preserves an arbitrary ambient cochain
homotopy. No finite-dimensional or boundedness premise is used. -/
def smartTruncGE (h : _root_.Homotopy f g) (b : ℤ) :
    _root_.Homotopy (CochainComplex.truncGEMap f b) (CochainComplex.truncGEMap g b) where
  hom := CochainComplex.smartTruncGEHomotopyHom h b
  zero := CochainComplex.smartTruncGEHomotopyHom_zero h b
  comm n := by
    letI : Epi ((K.πTruncGE b).f n) := by
      dsimp only [CochainComplex.πTruncGE]
      infer_instance
    apply (cancel_epi ((K.πTruncGE b).f n)).1
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n from by change n - 1 + 1 = n; omega)]
    have hf := congr_hom (CochainComplex.πTruncGE_naturality f b) n
    have hg := congr_hom (CochainComplex.πTruncGE_naturality g b) n
    simp only [HomologicalComplex.comp_f] at hf hg
    simp only [Preadditive.comp_add, Category.assoc]
    have hd := congrArg
      (fun z => z ≫ CochainComplex.smartTruncGEHomotopyHom h b (n + 1) n)
      ((K.πTruncGE b).comm n (n + 1))
    have hp := congrArg (fun z => z ≫ (L.truncGE b).d (n - 1) n)
      (CochainComplex.pi_smartTruncGEHomotopyHom h b n (n - 1))
    simp only [Category.assoc] at hd hp
    rw [hf, hg, hd, CochainComplex.pi_smartTruncGEHomotopyHom,
      hp, (L.πTruncGE b).comm (n - 1) n]
    have hh := h.comm n
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n from by change n - 1 + 1 = n; omega)] at hh
    simpa only [Preadditive.add_comp, Category.assoc] using
      congrArg (fun z => z ≫ (L.πTruncGE b).f n) hh

/-- Every upper truncated homotopy component commutes with its ambient inclusion. -/
@[reassoc]
theorem smartTruncLE_hom_iota (h : _root_.Homotopy f g) (b n m : ℤ) :
    (h.smartTruncLE b).hom n m ≫ (L.ιTruncLE b).f m =
      (K.ιTruncLE b).f n ≫ h.hom n m :=
  CochainComplex.smartTruncLEHomotopyHom_iota h b n m

/-- Every lower truncated homotopy component commutes with its ambient projection. -/
@[reassoc]
theorem pi_smartTruncGE_hom (h : _root_.Homotopy f g) (b n m : ℤ) :
    (K.πTruncGE b).f n ≫ (h.smartTruncGE b).hom n m =
      h.hom n m ≫ (L.πTruncGE b).f m :=
  CochainComplex.pi_smartTruncGEHomotopyHom h b n m

/-- The component of the upper homotopy at its upper target boundary is zero. -/
theorem smartTruncLE_hom_target_boundary (h : _root_.Homotopy f g) (b n : ℤ) :
    (h.smartTruncLE b).hom n b = 0 := by
  change CochainComplex.smartTruncLEHomotopyHom h b n b = 0
  unfold CochainComplex.smartTruncLEHomotopyHom
  exact dite_eq_right (lt_irrefl b)

/-- The component of the lower homotopy at its lower source boundary is zero. -/
theorem smartTruncGE_hom_source_boundary (h : _root_.Homotopy f g) (b m : ℤ) :
    (h.smartTruncGE b).hom b m = 0 := by
  change CochainComplex.smartTruncGEHomotopyHom h b b m = 0
  unfold CochainComplex.smartTruncGEHomotopyHom
  exact dite_eq_right (lt_irrefl b)

end Homotopy

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [CategoryWithHomology C]
  {K L K' L' : CochainComplex C ℤ} {f g : K ⟶ L} {f' g' : K' ⟶ L'}

/-- Upper smart truncation preserves a degreewise naturality square between
ambient homotopies, for all pairs of degrees. -/
theorem smartTruncLE_hom_naturality
    (h : _root_.Homotopy f g) (h' : _root_.Homotopy f' g')
    (a : K ⟶ K') (b : L ⟶ L')
    (hn : ∀ n m, a.f n ≫ h'.hom n m = h.hom n m ≫ b.f m)
    (cut n m : ℤ) :
    (truncLEMap a cut).f n ≫ (h'.smartTruncLE cut).hom n m =
      (h.smartTruncLE cut).hom n m ≫ (truncLEMap b cut).f m := by
  letI : Mono ((L'.ιTruncLE cut).f m) := by
    dsimp only [CochainComplex.ιTruncLE]
    infer_instance
  apply (cancel_mono ((L'.ιTruncLE cut).f m)).1
  have ha := congr_hom (ιTruncLE_naturality a cut) n
  have hb := congr_hom (ιTruncLE_naturality b cut) m
  simp only [HomologicalComplex.comp_f] at ha hb
  simp only [Category.assoc]
  rw [Homotopy.smartTruncLE_hom_iota, ← Category.assoc, ha,
    Category.assoc, hn n m, ← Homotopy.smartTruncLE_hom_iota_assoc]
  exact congrArg (fun z => (h.smartTruncLE cut).hom n m ≫ z) hb.symm

/-- Lower smart truncation preserves a degreewise naturality square between
ambient homotopies, for all pairs of degrees. -/
theorem smartTruncGE_hom_naturality
    (h : _root_.Homotopy f g) (h' : _root_.Homotopy f' g')
    (a : K ⟶ K') (b : L ⟶ L')
    (hn : ∀ n m, a.f n ≫ h'.hom n m = h.hom n m ≫ b.f m)
    (cut n m : ℤ) :
    (truncGEMap a cut).f n ≫ (h'.smartTruncGE cut).hom n m =
      (h.smartTruncGE cut).hom n m ≫ (truncGEMap b cut).f m := by
  letI : Epi ((K.πTruncGE cut).f n) := by
    dsimp only [CochainComplex.πTruncGE]
    infer_instance
  apply (cancel_epi ((K.πTruncGE cut).f n)).1
  have ha := congr_hom (πTruncGE_naturality a cut) n
  have hb := congr_hom (πTruncGE_naturality b cut) m
  simp only [HomologicalComplex.comp_f] at ha hb
  have hs := congrArg (fun z => z ≫ (L'.πTruncGE cut).f m) (hn n m)
  simp only [Category.assoc] at hs
  rw [← Category.assoc, ha, Category.assoc, Homotopy.pi_smartTruncGE_hom,
    hs, ← hb, ← Homotopy.pi_smartTruncGE_hom_assoc]

/-- Homotopic ambient maps induce equal upper-truncated homology maps. -/
theorem homologyMap_smartTruncLE_eq (h : _root_.Homotopy f g) (cut n : ℤ) :
    homologyMap (truncLEMap f cut) n = homologyMap (truncLEMap g cut) n :=
  (h.smartTruncLE cut).homologyMap_eq n

/-- Homotopic ambient maps induce equal lower-truncated homology maps. -/
theorem homologyMap_smartTruncGE_eq (h : _root_.Homotopy f g) (cut n : ℤ) :
    homologyMap (truncGEMap f cut) n = homologyMap (truncGEMap g cut) n :=
  (h.smartTruncGE cut).homologyMap_eq n

/-- The upper smart truncation's maps agree in the native homotopy category. -/
theorem quotient_map_smartTruncLE_eq (h : _root_.Homotopy f g) (cut : ℤ) :
    (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (truncLEMap f cut) =
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (truncLEMap g cut) :=
  HomotopyCategory.eq_of_homotopy _ _ (h.smartTruncLE cut)

/-- The lower smart truncation's maps agree in the native homotopy category. -/
theorem quotient_map_smartTruncGE_eq (h : _root_.Homotopy f g) (cut : ℤ) :
    (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (truncGEMap f cut) =
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (truncGEMap g cut) :=
  HomotopyCategory.eq_of_homotopy _ _ (h.smartTruncGE cut)

end CochainComplex
