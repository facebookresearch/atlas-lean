/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.NearCycleTower
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

/-!
# Near cycles with their original later-filtration witness

The pullback of the differential `F^p_n → F^p_(n+1)` along the actual
inclusion `F^(p+r)_(n+1) → F^p_(n+1)` retains both a near cycle and a witness
for its differential in the later filtration piece. Its maps use the original
decreasing diagram. No kernel/cokernel comparison or exactness is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CochainComplex.DecreasingDiagram.PullbackModel

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  (F : ℤᵒᵖ ⥤ CochainComplex C ℤ)

abbrev differential (p n : ℤ) := (F.obj (op p)).d n (n + 1)

abbrev laterInclusion (p : ℤ) (r : ℕ) (n : ℤ) :=
  (inclusion F p (p + (r : ℤ)) (by omega)).f (n + 1)

/-- The original pullback of the differential and later-filtration inclusion. -/
abbrev obj (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (differential F p n) (laterInclusion F p r n)] : C :=
  pullback (differential F p n) (laterInclusion F p r n)

/-- The near-cycle component in the original filtration piece. -/
abbrev ι (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (differential F p n) (laterInclusion F p r n)] :
    obj F p r n ⟶ (F.obj (op p)).X n :=
  pullback.fst _ _

/-- The original witness for the differential in the later filtration piece. -/
abbrev witness (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (differential F p n) (laterInclusion F p r n)] :
    obj F p r n ⟶ (F.obj (op (p + (r : ℤ)))).X (n + 1) :=
  pullback.snd _ _

@[reassoc]
theorem condition (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (differential F p n) (laterInclusion F p r n)] :
    ι F p r n ≫ differential F p n = witness F p r n ≫ laterInclusion F p r n :=
  pullback.condition

/-- A cycle component and an actual later-filtration witness give the lift. -/
abbrev lift {W : C} (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (differential F p n) (laterInclusion F p r n)]
    (a : W ⟶ (F.obj (op p)).X n)
    (b : W ⟶ (F.obj (op (p + (r : ℤ)))).X (n + 1))
    (h : a ≫ differential F p n = b ≫ laterInclusion F p r n) : W ⟶ obj F p r n :=
  pullback.lift a b h

@[reassoc (attr := simp)]
theorem lift_ι {W : C} (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (differential F p n) (laterInclusion F p r n)]
    (a : W ⟶ (F.obj (op p)).X n)
    (b : W ⟶ (F.obj (op (p + (r : ℤ)))).X (n + 1))
    (h : a ≫ differential F p n = b ≫ laterInclusion F p r n) :
    lift F p r n a b h ≫ ι F p r n = a :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem lift_witness {W : C} (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (differential F p n) (laterInclusion F p r n)]
    (a : W ⟶ (F.obj (op p)).X n)
    (b : W ⟶ (F.obj (op (p + (r : ℤ)))).X (n + 1))
    (h : a ≫ differential F p n = b ≫ laterInclusion F p r n) :
    lift F p r n a b h ≫ witness F p r n = b :=
  pullback.lift_snd _ _ _

instance ι_mono (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (differential F p n) (laterInclusion F p r n)]
    [Mono (laterInclusion F p r n)] : Mono (ι F p r n) := by
  infer_instance

section Maps

variable [HasPullbacks C]

/-- The actual later-filtration square used by the pullback maps. -/
theorem later_square (p q : ℤ) (r s : ℕ) (hpq : p ≤ q)
    (hcut : p + (r : ℤ) ≤ q + (s : ℤ)) (n : ℤ) :
    laterInclusion F q s n ≫ (inclusion F p q hpq).f (n + 1) =
      (inclusion F (p + (r : ℤ)) (q + (s : ℤ)) hcut).f (n + 1) ≫
        laterInclusion F p r n := by
  change (inclusion F q (q + (s : ℤ)) (by omega) ≫ inclusion F p q hpq).f (n + 1) =
    (inclusion F (p + (r : ℤ)) (q + (s : ℤ)) hcut ≫
      inclusion F p (p + (r : ℤ)) (by omega)).f (n + 1)
  simp only [inclusion, ← F.map_comp]
  have h : (homOfLE (le_add_of_nonneg_right (Int.natCast_nonneg s) :
      q ≤ q + (s : ℤ))).op ≫ (homOfLE hpq).op =
      (homOfLE hcut).op ≫ (homOfLE (le_add_of_nonneg_right (Int.natCast_nonneg r) :
        p ≤ p + (r : ℤ))).op := Subsingleton.elim _ _
  rw [h]

/-- The original maps of filtration pieces and witnesses induce the map. -/
def map (p q : ℤ) (r s : ℕ) (hpq : p ≤ q)
    (hcut : p + (r : ℤ) ≤ q + (s : ℤ)) (n : ℤ) :
    obj F q s n ⟶ obj F p r n :=
  pullback.map (differential F q n) (laterInclusion F q s n)
    (differential F p n) (laterInclusion F p r n)
    ((inclusion F p q hpq).f n)
    ((inclusion F (p + (r : ℤ)) (q + (s : ℤ)) hcut).f (n + 1))
    ((inclusion F p q hpq).f (n + 1))
    ((inclusion F p q hpq).comm n (n + 1)).symm
    (later_square F p q r s hpq hcut n)

@[reassoc (attr := simp)]
theorem map_ι (p q : ℤ) (r s : ℕ) (hpq : p ≤ q)
    (hcut : p + (r : ℤ) ≤ q + (s : ℤ)) (n : ℤ) :
    map F p q r s hpq hcut n ≫ ι F p r n =
      ι F q s n ≫ (inclusion F p q hpq).f n := by
  simp only [map, pullback.map, pullback.lift_fst]

@[reassoc (attr := simp)]
theorem map_witness (p q : ℤ) (r s : ℕ) (hpq : p ≤ q)
    (hcut : p + (r : ℤ) ≤ q + (s : ℤ)) (n : ℤ) :
    map F p q r s hpq hcut n ≫ witness F p r n =
      witness F q s n ≫
        (inclusion F (p + (r : ℤ)) (q + (s : ℤ)) hcut).f (n + 1) := by
  simp only [map, pullback.map, pullback.lift_snd]

@[simp]
theorem map_self (p : ℤ) (r : ℕ) (n : ℤ) :
    map F p p r r le_rfl le_rfl n = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [map_ι, inclusion, Functor.map_id, HomologicalComplex.id_f,
      Category.comp_id, Category.id_comp]
    have hi : (homOfLE (le_rfl : p ≤ p)).op = 𝟙 (op p) := Subsingleton.elim _ _
    rw [hi, F.map_id, HomologicalComplex.id_f, Category.comp_id]
  · simp only [map_witness, inclusion, Functor.map_id, HomologicalComplex.id_f,
      Category.comp_id, Category.id_comp]
    have hi : (homOfLE (le_rfl : p + (r : ℤ) ≤ p + (r : ℤ))).op =
        𝟙 (op (p + (r : ℤ))) := Subsingleton.elim _ _
    rw [hi, F.map_id, HomologicalComplex.id_f, Category.comp_id]


@[reassoc]
theorem map_comp (p q t : ℤ) (r s u : ℕ) (hpq : p ≤ q) (hqt : q ≤ t)
    (hcut₁ : p + (r : ℤ) ≤ q + (s : ℤ))
    (hcut₂ : q + (s : ℤ) ≤ t + (u : ℤ)) (n : ℤ) :
    map F q t s u hqt hcut₂ n ≫ map F p q r s hpq hcut₁ n =
      map F p t r u (hpq.trans hqt) (hcut₁.trans hcut₂) n := by
  apply pullback.hom_ext
  · simp only [Category.assoc, map_ι_assoc, map_ι]
    change ι F t u n ≫ (inclusion F q t hqt ≫ inclusion F p q hpq).f n =
      ι F t u n ≫ (inclusion F p t (hpq.trans hqt)).f n
    simp only [inclusion, ← F.map_comp]
    have h : (homOfLE hqt).op ≫ (homOfLE hpq).op =
        (homOfLE (hpq.trans hqt)).op := Subsingleton.elim _ _
    rw [h]
  · simp only [Category.assoc, map_witness_assoc, map_witness]
    change witness F t u n ≫
        (inclusion F (q + (s : ℤ)) (t + (u : ℤ)) hcut₂ ≫
          inclusion F (p + (r : ℤ)) (q + (s : ℤ)) hcut₁).f (n + 1) =
      witness F t u n ≫
        (inclusion F (p + (r : ℤ)) (t + (u : ℤ)) (hcut₁.trans hcut₂)).f (n + 1)
    simp only [inclusion, ← F.map_comp]
    have h : (homOfLE hcut₂).op ≫ (homOfLE hcut₁).op =
        (homOfLE (hcut₁.trans hcut₂)).op := Subsingleton.elim _ _
    rw [h]

/-- The adjacent map keeps the same later-filtration witness cutoff. -/
def adjacentStep (p : ℤ) (r : ℕ) (n : ℤ) : obj F (p + 1) r n ⟶ obj F p (r + 1) n :=
  map F p (p + 1) (r + 1) r (by omega) (by omega) n

theorem adjacentStep_transition (p : ℤ) (r : ℕ) (n : ℤ) :
    adjacentStep F p r n ≫ map F p p r (r + 1) le_rfl (by omega) n =
      map F p (p + 1) r r (by omega) (by omega) n :=
  map_comp F p p (p + 1) r (r + 1) r le_rfl (by omega) (by omega) (by omega) n

variable {F} {G H : ℤᵒᵖ ⥤ CochainComplex C ℤ}

/-- The original coefficient transformation gives the later-filtration square. -/
theorem later_coefficient_square (τ : F ⟶ G) (p : ℤ) (r : ℕ) (n : ℤ) :
    laterInclusion F p r n ≫ (τ.app (op p)).f (n + 1) =
      (τ.app (op (p + (r : ℤ)))).f (n + 1) ≫ laterInclusion G p r n := by
  simpa only [laterInclusion, inclusion, HomologicalComplex.comp_f] using
    congrArg (fun a : F.obj (op (p + (r : ℤ))) ⟶ G.obj (op p) => a.f (n + 1))
      (τ.naturality ((homOfLE (show p ≤ p + (r : ℤ) by omega)).op))

/-- Coefficient maps preserve both the original cycle and its actual witness. -/
def coefficientMap (τ : F ⟶ G) (p : ℤ) (r : ℕ) (n : ℤ) :
    obj F p r n ⟶ obj G p r n :=
  pullback.map (differential F p n) (laterInclusion F p r n)
    (differential G p n) (laterInclusion G p r n)
    ((τ.app (op p)).f n) ((τ.app (op (p + (r : ℤ)))).f (n + 1))
    ((τ.app (op p)).f (n + 1)) ((τ.app (op p)).comm n (n + 1)).symm
    (later_coefficient_square τ p r n)

@[reassoc (attr := simp)]
theorem coefficientMap_ι (τ : F ⟶ G) (p : ℤ) (r : ℕ) (n : ℤ) :
    coefficientMap τ p r n ≫ ι G p r n = ι F p r n ≫ (τ.app (op p)).f n := by
  simp only [coefficientMap, pullback.map, pullback.lift_fst]

@[reassoc (attr := simp)]
theorem coefficientMap_witness (τ : F ⟶ G) (p : ℤ) (r : ℕ) (n : ℤ) :
    coefficientMap τ p r n ≫ witness G p r n =
      witness F p r n ≫ (τ.app (op (p + (r : ℤ)))).f (n + 1) := by
  simp only [coefficientMap, pullback.map, pullback.lift_snd]

@[simp]
theorem coefficientMap_id (F : ℤᵒᵖ ⥤ CochainComplex C ℤ) (p : ℤ) (r : ℕ) (n : ℤ) :
    coefficientMap (𝟙 F) p r n = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [coefficientMap_ι, NatTrans.id_app, HomologicalComplex.id_f,
      Category.id_comp, Category.comp_id]
  · simp only [coefficientMap_witness, NatTrans.id_app, HomologicalComplex.id_f,
      Category.id_comp, Category.comp_id]

@[reassoc]
theorem coefficientMap_comp (τ : F ⟶ G) (σ : G ⟶ H) (p : ℤ) (r : ℕ) (n : ℤ) :
    coefficientMap (τ ≫ σ) p r n =
      coefficientMap τ p r n ≫ coefficientMap σ p r n := by
  apply pullback.hom_ext
  · simp only [Category.assoc, coefficientMap_ι_assoc, coefficientMap_ι,
      NatTrans.comp_app, HomologicalComplex.comp_f]
  · simp only [Category.assoc, coefficientMap_witness_assoc, coefficientMap_witness,
      NatTrans.comp_app, HomologicalComplex.comp_f]

/-- Coefficient maps commute with the actual offset and filtration maps. -/
theorem map_coefficient (τ : F ⟶ G) (p q : ℤ) (r s : ℕ) (hpq : p ≤ q)
    (hcut : p + (r : ℤ) ≤ q + (s : ℤ)) (n : ℤ) :
    map F p q r s hpq hcut n ≫ coefficientMap τ p r n =
      coefficientMap τ q s n ≫ map G p q r s hpq hcut n := by
  apply pullback.hom_ext
  · simp only [Category.assoc, coefficientMap_ι_assoc, coefficientMap_ι,
      map_ι_assoc, map_ι]
    simpa only [inclusion, HomologicalComplex.comp_f, Category.assoc] using
      congrArg (fun a : F.obj (op q) ⟶ G.obj (op p) => ι F q s n ≫ a.f n)
        (τ.naturality ((homOfLE hpq).op))
  · simp only [Category.assoc, coefficientMap_witness_assoc, coefficientMap_witness,
      map_witness_assoc, map_witness]
    simpa only [inclusion, HomologicalComplex.comp_f, Category.assoc] using
      congrArg (fun a : F.obj (op (q + (s : ℤ))) ⟶ G.obj (op (p + (r : ℤ))) =>
        witness F q s n ≫ a.f (n + 1)) (τ.naturality ((homOfLE hcut).op))

end Maps

end CochainComplex.DecreasingDiagram.PullbackModel
