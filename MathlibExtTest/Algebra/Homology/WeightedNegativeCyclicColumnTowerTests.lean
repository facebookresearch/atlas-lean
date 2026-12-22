/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnRealization
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# Actual integer and torsion negative-column tower clients

Each weight has two coefficient coordinates, internal differential 3τ
and an explicitly nonzero mixed operator τ. Here τ(a,b)=(b,0), so the
closedness and square-zero laws are earned on the actual operators.
The full negative differential is (3b_i+b_(i-1),0), with no incoming
coordinate at i=0. Its integer and ZMod 3 models have genuine finite
column towers and the proved strict cochain product-limit comparison.

The new incoming coordinate detects why zero extension across a cut is
not a chain map, although the bonding projection is a chain map. Actual
coefficient reduction commutes with every finite and limit map. An
everywhere-supported product state is recovered at every closing index.
No homology-limit, Milnor or periodic outcome is assumed or calculated.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open CochainComplex.HomComplex
open MathlibExt.Algebra.Homology
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FiniteColumns

namespace MathlibExtTest.WeightedNegativeCyclicColumnTower

private abbrev pair (M : ModuleCat.{0} ℤ) := ModuleCat.of ℤ (M × M)

private def τ (M : ModuleCat.{0} ℤ) : pair M ⟶ pair M := ModuleCat.ofHom
  { toFun x := (x.2, 0)
    map_add' := by intro x y; simp
    map_smul' := by intro r x; simp }

private theorem τ_square (M : ModuleCat.{0} ℤ) : τ M ≫ τ M = 0 := by
  apply ModuleCat.hom_ext
  ext x <;> rfl

private theorem scaled_square (M : ModuleCat.{0} ℤ) :
    ((3 : ℤ) • τ M) ≫ ((3 : ℤ) • τ M) = 0 := by
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, τ_square, smul_zero, smul_zero]

private def factor (M : ModuleCat.{0} ℤ) : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  CochainComplex.of (fun _ => pair M) (fun _ => (3 : ℤ) • τ M) (fun _ => scaled_square M)

private theorem factor_d (M : ModuleCat.{0} ℤ) (a b : ℤ) (h : a + 1 = b) :
    (factor M).d a b = (3 : ℤ) • τ M := by
  subst b
  simp only [factor, CochainComplex.of_d]

private def epsilon (M : ModuleCat.{0} ℤ) : Cochain (factor M) (factor M) (-1) :=
  Cochain.mk (fun _ _ _ => τ M)

private theorem epsilon_closed (M : ModuleCat.{0} ℤ) : δ (-1) 0 (epsilon M) = 0 := by
  apply Cochain.ext
  intro a b hab
  obtain rfl : b = a := by omega
  rw [δ_v (-1) 0 rfl (epsilon M) a a (by omega) (a - 1) (a + 1) rfl rfl]
  rw [factor_d M (a - 1) a (by omega), factor_d M a (a + 1) rfl]
  simp [epsilon, Cochain.mk_v, Preadditive.zsmul_comp, Preadditive.comp_zsmul, τ_square]

private theorem epsilon_square (M : ModuleCat.{0} ℤ) :
    (epsilon M).comp (epsilon M) (show (-1 : ℤ) + -1 = -2 by omega) = 0 := by
  apply Cochain.ext
  intro a b hab
  rw [Cochain.comp_v _ _ (show (-1 : ℤ) + -1 = -2 by omega)
    a (a - 1) b (by omega) (by omega)]
  simp only [epsilon, Cochain.mk_v, τ_square, Cochain.zero_v]

private def graded (M : ModuleCat.{0} ℤ) : GradedMixed ℤ where
  weight _ := factor M
  epsilon _ := epsilon M
  closed _ := epsilon_closed M
  square _ := epsilon_square M

private def previous (M : ModuleCat.{0} ℤ) (x : ℕ → pair M) : ℕ → M
  | 0 => 0
  | j + 1 => (x j).2

private theorem raw_apply (M : ModuleCat.{0} ℤ) (n : ℤ)
    (x : ℕ → pair M) (i : ℕ) :
    GradedMixedCochainModels.differential (graded M) 0 n x i =
      ((3 : ℤ) • (x i).2 + previous M x i, 0) := by
  change ((factor M).d (n - 2 * (i : ℤ)) (n + 1 - 2 * (i : ℤ)) (x i) +
    incoming (graded M) 0 n i x) = _
  rw [factor_d M _ _ (by omega)]
  cases i with
  | zero => simp [previous, incoming, τ]
  | succ j => simp [previous, incoming, graded, epsilon, Cochain.mk_v, τ, factor]

private theorem raw_square (M : ModuleCat.{0} ℤ) (n : ℤ) :
    GradedMixedCochainModels.differential (graded M) 0 n ≫
      GradedMixedCochainModels.differential (graded M) 0 (n + 1) = 0 := by
  apply ModuleCat.hom_ext
  ext x i
  change GradedMixedCochainModels.differential (graded M) 0 (n + 1)
    (GradedMixedCochainModels.differential (graded M) 0 n x) i = 0
  rw [raw_apply]
  cases i <;> simp [previous, raw_apply]

private def fullComplex (M : ModuleCat.{0} ℤ) : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  CochainComplex.of (fun n => GradedMixedCochainModels.term (graded M) 0 n)
    (fun n => GradedMixedCochainModels.differential (graded M) 0 n) (raw_square M)

/-- The concrete full model has the actual infinite products and mixed differential. -/
private def model (M : ModuleCat.{0} ℤ) : NegativeCyclicModel (graded M) 0 where
  complex := fullComplex M
  termIso _ := Iso.refl _
  differential_eq _ := by simp only [fullComplex, CochainComplex.of_d,
    Iso.refl_hom, Category.comp_id, Category.id_comp]

private def pairMap {M N : ModuleCat.{0} ℤ} (f : M ⟶ N) : pair M ⟶ pair N := ModuleCat.ofHom
  { toFun x := (f x.1, f x.2)
    map_add' := by intro x y; simp
    map_smul' := by intro r x; simp }

private theorem τ_naturality {M N : ModuleCat.{0} ℤ} (f : M ⟶ N) :
    pairMap f ≫ τ N = τ M ≫ pairMap f := by
  apply ModuleCat.hom_ext
  ext x <;> simp [pairMap, τ]

private def factorMap {M N : ModuleCat.{0} ℤ} (f : M ⟶ N) : factor M ⟶ factor N :=
  CochainComplex.ofHom (fun _ => pairMap f) (fun n => by
    rw [factor_d N n (n + 1) rfl, factor_d M n (n + 1) rfl,
      Preadditive.comp_zsmul, Preadditive.zsmul_comp, τ_naturality])

private def mixedMap {M N : ModuleCat.{0} ℤ} (f : M ⟶ N) : MixedMap (graded M) (graded N) where
  map _ := factorMap f
  epsilon _ _ _ _ := by
    simpa only [graded, epsilon, Cochain.mk_v] using (τ_naturality f).symm

/-- Coefficient maps use the original mixed term-map formula in every product degree. -/
private def fullMap {M N : ModuleCat.{0} ℤ} (f : M ⟶ N) : (model M).complex ⟶ (model N).complex :=
  CochainComplex.ofHom
    (fun n => GradedMixedCochainModels.termMap (mixedMap f) 0 n) (fun n => by
      simp only [model, fullComplex, CochainComplex.of_d]
      apply ModuleCat.hom_ext
      ext x i
      cases i <;>
        simp [raw_apply, previous, GradedMixedCochainModels.termMap,
          mixedMap, factorMap, pairMap])

private theorem fullMap_normalized {M N : ModuleCat.{0} ℤ} (f : M ⟶ N) :
    IsNegativeCyclicMap (mixedMap f) 0 (model M) (model N) (fullMap f) := by
  intro n
  change GradedMixedCochainModels.termMap (mixedMap f) 0 n ≫ 𝟙 _ =
    𝟙 _ ≫ GradedMixedCochainModels.termMap (mixedMap f) 0 n
  rw [Category.comp_id, Category.id_comp]

private abbrev integers : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
private abbrev torsion : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 3)
private abbrev integralModel := model integers
private abbrev torsionModel := model torsion

private def reduction : integers ⟶ torsion := ModuleCat.ofHom
  { toFun z := (z : ZMod 3)
    map_add' := by intro x y; simp
    map_smul' := by intro r x; simp [smul_eq_mul, zsmul_eq_mul] }

private def constantState (M : ModuleCat.{0} ℤ) (m : M) : ℕ → pair M := fun _ => (0, m)

example : (graded integers).epsilon 0 ≠ 0 := by
  intro hzero
  have h := Cochain.congr_v hzero 0 (-1) (by omega)
  have hx := ConcreteCategory.congr_hom h ((0, 1) : pair integers)
  norm_num [graded, epsilon, Cochain.mk_v, τ] at hx

example : (graded torsion).epsilon 0 ≠ 0 := by
  intro hzero
  have h := Cochain.congr_v hzero 0 (-1) (by omega)
  have hx := ConcreteCategory.congr_hom h ((0, 1) : pair torsion)
  norm_num [graded, epsilon, Cochain.mk_v, τ] at hx

example : GradedMixedCochainModels.differential (graded integers) 0 0
    (constantState integers 1) 0 = (3, 0) := by
  norm_num [raw_apply, constantState, previous, smul_eq_mul]

example (i : ℕ) : GradedMixedCochainModels.differential (graded integers) 0 0
    (constantState integers 1) (i + 1) = (4, 0) := by
  norm_num [raw_apply, constantState, previous, smul_eq_mul]

example : GradedMixedCochainModels.differential (graded torsion) 0 0
    (constantState torsion 1) 0 = (0, 0) := by
  norm_num [raw_apply, constantState, previous, smul_eq_mul]

example (i : ℕ) : GradedMixedCochainModels.differential (graded torsion) 0 0
    (constantState torsion 1) (i + 1) = (1, 0) := by
  norm_num [raw_apply, constantState, previous, smul_eq_mul]

/-- The integral column tower has an actual native limiting cone. -/
example : IsLimit (ColumnTower.projectionCone integralModel) := ColumnLimit.isLimit integralModel

/-- The torsion column tower has the same earned strict product-limit construction. -/
example : IsLimit (ColumnTower.projectionCone torsionModel) := ColumnLimit.isLimit torsionModel

example (k : ℕ) :
    (ColumnLimit.productLimitIso integralModel).hom ≫
      limit.π (ColumnTower.tower integralModel) (op k) = projection integralModel k :=
  ColumnLimit.productLimitIso_hom_π integralModel (op k)

example (i : ℕ) :
    ((limit.π (ColumnTower.tower integralModel) (op (i + 1))).f 0
      ((ColumnLimit.productLimitIso integralModel).hom.f 0 (constantState integers 1)))
      ⟨i, Nat.lt_succ_self i⟩ = (0, 1) := by
  have h := congrArg (fun f => f.f 0)
    (ColumnLimit.productLimitIso_hom_π integralModel (op (i + 1)))
  have hx := ConcreteCategory.congr_hom h (constantState integers 1)
  exact congrArg (fun y => y ⟨i, Nat.lt_succ_self i⟩) hx

example (i : ℕ) :
    ((limit.π (ColumnTower.tower torsionModel) (op (i + 1))).f 0
      ((ColumnLimit.productLimitIso torsionModel).hom.f 0 (constantState torsion 1)))
      ⟨i, Nat.lt_succ_self i⟩ = (0, 1) := by
  have h := congrArg (fun f => f.f 0)
    (ColumnLimit.productLimitIso_hom_π torsionModel (op (i + 1)))
  have hx := ConcreteCategory.congr_hom h (constantState torsion 1)
  exact congrArg (fun y => y ⟨i, Nat.lt_succ_self i⟩) hx

example (x : Fin 2 → pair integers) :
    (bonding integralModel (Nat.le_succ 1)).f 0 x (0 : Fin 1) = x (0 : Fin 2) := rfl

example (k : ℕ) : Epi (projection integralModel k) := inferInstance
example (k : ℕ) : Epi (projection torsionModel k) := inferInstance

/-- The mixed differential crosses the new integral boundary, so its degreewise section is not a chain map. -/
example :
    extendFinite (graded integers) 0 0 (Nat.le_succ 1) ≫ differential (graded integers) 0 0 2 ≠
      differential (graded integers) 0 0 1 ≫ extendFinite (graded integers) 0 1 (Nat.le_succ 1) := by
  intro h
  have hx := ConcreteCategory.congr_hom h (fun _ : Fin 1 => ((0, 1) : pair integers))
  have hlast := congrArg (fun x => x (1 : Fin 2)) hx
  norm_num [extendFinite, FiniteColumns.differential, extend, restrict,
    raw_apply, previous, smul_eq_mul] at hlast

/-- Reduction modulo three retains the nonzero cut-boundary mixed contribution. -/
example :
    extendFinite (graded torsion) 0 0 (Nat.le_succ 1) ≫ differential (graded torsion) 0 0 2 ≠
      differential (graded torsion) 0 0 1 ≫ extendFinite (graded torsion) 0 1 (Nat.le_succ 1) := by
  intro h
  have hx := ConcreteCategory.congr_hom h (fun _ : Fin 1 => ((0, 1) : pair torsion))
  have hlast := congrArg (fun x => x (1 : Fin 2)) hx
  norm_num [extendFinite, FiniteColumns.differential, extend, restrict,
    raw_apply, previous, smul_eq_mul] at hlast

example (k : ℕ) :
    projection integralModel k ≫
      ColumnMaps.map (mixedMap reduction) integralModel torsionModel
        (fullMap reduction) (fullMap_normalized reduction) k =
      fullMap reduction ≫ projection torsionModel k :=
  ColumnMaps.projection_map (mixedMap reduction) integralModel torsionModel
    (fullMap reduction) (fullMap_normalized reduction) k

example (k : ℕ) :
    ColumnMaps.map (mixedMap reduction) integralModel torsionModel
        (fullMap reduction) (fullMap_normalized reduction) (k + 1) ≫
      bonding torsionModel (Nat.le_succ k) =
    bonding integralModel (Nat.le_succ k) ≫
      ColumnMaps.map (mixedMap reduction) integralModel torsionModel
        (fullMap reduction) (fullMap_normalized reduction) k :=
  ColumnMaps.map_bonding (mixedMap reduction) integralModel torsionModel
    (fullMap reduction) (fullMap_normalized reduction) (Nat.le_succ k)

example :
    (ColumnLimit.productLimitIso integralModel).hom ≫
        ColumnLimit.coefficientLimitMap integralModel torsionModel
          (mixedMap reduction) (fullMap reduction) (fullMap_normalized reduction) =
      fullMap reduction ≫ (ColumnLimit.productLimitIso torsionModel).hom :=
  ColumnLimit.productLimitIso_naturality integralModel torsionModel
    (mixedMap reduction) (fullMap reduction) (fullMap_normalized reduction)

example (k : ℕ) : (ColumnTails.quotientSequence integralModel k).ShortExact :=
  ColumnTails.quotientSequence_shortExact integralModel k

example (k : ℕ) : (ColumnTails.quotientSequence torsionModel k).ShortExact :=
  ColumnTails.quotientSequence_shortExact torsionModel k

example (k : ℕ) : (FiniteExtensions.sequence integralModel (Nat.le_succ k)).ShortExact :=
  FiniteExtensions.sequence_shortExact integralModel (Nat.le_succ k)

example (k : ℕ) : (FiniteExtensions.sequence torsionModel (Nat.le_succ k)).ShortExact :=
  FiniteExtensions.sequence_shortExact torsionModel (Nat.le_succ k)

example (k : ℕ) : (LastColumn.sequence integralModel k).ShortExact :=
  LastColumn.sequence_shortExact integralModel k

example (k : ℕ) : (LastColumn.sequence torsionModel k).ShortExact :=
  LastColumn.sequence_shortExact torsionModel k

example (k : ℕ) :
    (LastColumn.kernelIso integralModel k).hom ≫
        FiniteExtensions.inclusion integralModel (Nat.le_succ k) =
      LastColumn.injection integralModel k :=
  LastColumn.kernelIso_inclusion integralModel k

example (k : ℕ) (n : ℤ) :
    FiniteExtensions.connecting integralModel (Nat.le_succ k) n ≫
        homologyMap (FiniteExtensions.coefficientMap integralModel (Nat.le_succ k) torsionModel
          (mixedMap reduction) (fullMap reduction) (fullMap_normalized reduction)) (n + 1) =
      homologyMap (ColumnMaps.map (mixedMap reduction) integralModel torsionModel
        (fullMap reduction) (fullMap_normalized reduction) k) n ≫
        FiniteExtensions.connecting torsionModel (Nat.le_succ k) n :=
  FiniteExtensions.connecting_naturality integralModel (Nat.le_succ k) torsionModel
    (mixedMap reduction) (fullMap reduction) (fullMap_normalized reduction) n

example : projection integralModel 1 ≫ (FirstWeight.complexIso integralModel).hom =
    MathlibExt.Algebra.Homology.WeightedClosedFormSpaces.weightProjection integralModel :=
  FirstWeight.projection_complexIso integralModel

example (s : ℤ) (k : ℕ) :
    ColumnRealization.limitComparison integralModel s ≫
        limit.π (ColumnRealization.tower integralModel s) (op k) =
      (ColumnRealization.realization (R := ℤ) s).map (projection integralModel k) :=
  ColumnRealization.limitComparison_π integralModel s (op k)

end MathlibExtTest.WeightedNegativeCyclicColumnTower
