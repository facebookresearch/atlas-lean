/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.SBI
public import MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.NegativeColumnComparison
public import MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.Functoriality
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# Genuine Laurent localization and SBI ground clients

The ground mixed model has two coordinates with τ(a,b)=(b,0),
internal differential 3τ and explicitly nonzero epsilon τ. Its actual
negative products are normalized at every weight. Integer and ZMod 3
clients exercise finite negative Laurent support, infinite positive
tails, the actual u action and inverse, localized negative comparisons,
the finite cyclic quotient and the earned native SBI extension.

The coefficient family nonzero at every negative exponent is excluded.
No arbitrary bimodule Connes operator or derived-limit output is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex
open MathlibExt.Algebra.Homology
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedPeriodicCyclic

universe w

namespace MathlibExtTest.WeightedPeriodicLaurentSBI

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

private theorem negative_apply (M : ModuleCat.{0} ℤ) (p n : ℤ) (x : ℕ → pair M) (i : ℕ) :
    GradedMixedCochainModels.differential (graded M) p n x i =
      ((3 : ℤ) • (x i).2 + previous M x i, 0) := by
  change ((factor M).d (n - 2 * (i : ℤ)) (n + 1 - 2 * (i : ℤ)) (x i) +
    incoming (graded M) p n i x) = _
  rw [factor_d M _ _ (by omega)]
  cases i with
  | zero => simp [previous, incoming, τ]
  | succ j => simp [previous, incoming, graded, epsilon, Cochain.mk_v, τ, factor]

private theorem negative_square (M : ModuleCat.{0} ℤ) (n : ℤ) :
    GradedMixedCochainModels.differential (graded M) 0 n ≫
      GradedMixedCochainModels.differential (graded M) 0 (n + 1) = 0 := by
  apply ModuleCat.hom_ext
  ext x i
  change GradedMixedCochainModels.differential (graded M) 0 (n + 1)
    (GradedMixedCochainModels.differential (graded M) 0 n x) i = 0
  rw [negative_apply]
  cases i <;> simp [previous, negative_apply]

private def negativeComplex (M : ModuleCat.{0} ℤ) : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  CochainComplex.of (fun n => GradedMixedCochainModels.term (graded M) 0 n)
    (fun n => GradedMixedCochainModels.differential (graded M) 0 n) (negative_square M)

/-- Actual normalized negative models at every weight; constant weights do not replace the operator laws. -/
private def models (M : ModuleCat.{0} ℤ) (p : ℤ) : NegativeCyclicModel (graded M) p where
  complex := negativeComplex M
  termIso _ := Iso.refl _
  differential_eq n := by
    simp only [negativeComplex, CochainComplex.of_d, Iso.refl_hom,
      Category.comp_id, Category.id_comp]
    apply ModuleCat.hom_ext
    ext x i
    simp only [negative_apply]

private abbrev integers : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
private abbrev torsion : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 3)
private abbrev integralModels := models integers
private abbrev torsionModels := models torsion

private def reduction : integers ⟶ torsion := ModuleCat.ofHom
  { toFun z := (z : ZMod 3)
    map_add' := by intro x y; simp
    map_smul' := by intro r x; simp [smul_eq_mul, zsmul_eq_mul] }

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

/-- This Laurent state has lower support bound -2 and a genuine infinite positive tail. -/
private def laurentState (M : ModuleCat.{0} ℤ) (m : M) (p n : ℤ) :
    LaurentProduct.laurent (LaurentDifferential.factors (graded M) p n) :=
  ⟨fun j => if hj : -2 ≤ j then (0, m) else 0,
    ⟨2, fun j hj => by simp [show ¬ -2 ≤ j by omega]⟩⟩

example : (laurentState integers 1 0 0).val (-3) = 0 := by simp [laurentState]
example : (laurentState integers 1 0 0).val (-2) = (0, 1) := by simp [laurentState]
example (j : ℤ) (hj : 0 ≤ j) : (laurentState integers 1 0 0).val j = (0, 1) := by
  simp [laurentState, show -2 ≤ j by omega]

/-- The excluded bilateral family has nonzero coefficients at arbitrarily negative powers. -/
example : ¬ ∃ k : ℕ, LaurentProduct.Supported
    (LaurentDifferential.factors (graded integers) 0 0) (fun _ => ((0, 1) : pair integers)) k := by
  rintro ⟨k, hk⟩
  have h := hk (-(k : ℤ) - 1) (by omega)
  have h₂ := congrArg Prod.snd h
  norm_num at h₂

example : (Periodicity.uCoeff (graded integers) 0 0 (laurentState integers 1 0 0)).val (-2) = 0 := by
  simp [Periodicity.uCoeff, laurentState, graded, factor]

example : (Periodicity.uCoeff (graded integers) 0 0 (laurentState integers 1 0 0)).val (-1) = (0, 1) := by
  simp [Periodicity.uCoeff, laurentState, graded, factor]

example : Periodicity.uInvCoeff (graded integers) 0 0
    (Periodicity.uCoeff (graded integers) 0 0 (laurentState integers 1 0 0)) =
      laurentState integers 1 0 0 :=
  ConcreteCategory.congr_hom (Periodicity.uCoeff_uInvCoeff (graded integers) 0 0)
    (laurentState integers 1 0 0)

example : IsColimit (LocalizedStages.cocone integralModels 0) := LocalizedStages.isColimit integralModels 0
example : IsColimit (LocalizedStages.cocone torsionModels 0) := LocalizedStages.isColimit torsionModels 0

example (k : ℕ) :
    (NegativeColumnComparison.stageIso integralModels 0 k).hom ≫
      LocalizedStages.embedding integralModels 0 k = NegativeColumnComparison.inclusion integralModels 0 k := rfl

example (k : ℕ) :
    (NegativeColumnComparison.stageIso torsionModels 0 k).hom ≫
      LocalizedStages.embedding torsionModels 0 k = NegativeColumnComparison.inclusion torsionModels 0 k := rfl

example : (SBI.sequence integralModels 0).ShortExact := SBI.sequence_shortExact integralModels 0
example : (SBI.sequence torsionModels 0).ShortExact := SBI.sequence_shortExact torsionModels 0

example (p : ℤ) :
    Functoriality.map (mixedMap reduction) integralModels torsionModels p ≫
        (Periodicity.iso torsionModels p).hom =
      (Periodicity.iso integralModels p).hom ≫
        (shiftFunctor (CochainComplex (ModuleCat.{0} ℤ) ℤ) (2 : ℤ)).map
          (Functoriality.map (mixedMap reduction) integralModels torsionModels (p - 1)) :=
  Functoriality.periodicity_naturality (mixedMap reduction) integralModels torsionModels p

example : (CyclicQuotient.project (graded integers) 0 0 (laurentState integers 1 0 0)).val.val 1 = 0 := by
  simp [CyclicQuotient.project]

example : (CyclicQuotient.project (graded integers) 0 0 (laurentState integers 1 0 0)).val.val (-2) = (0, 1) := by
  simp [CyclicQuotient.project, laurentState]

example : ((SBI.S integralModels 0).f 0
    (CyclicQuotient.project (graded integers) 0 0 (laurentState integers 1 0 0))).val.val (-2) = 0 := by
  simp [SBI.S_f, SBI.termS, CyclicQuotient.include, CyclicQuotient.project, Periodicity.uCoeff,
    laurentState, graded, factor]

example : ((SBI.S integralModels 0).f 0
    (CyclicQuotient.project (graded integers) 0 0 (laurentState integers 1 0 0))).val.val (-1) = (0, 1) := by
  simp [SBI.S_f, SBI.termS, CyclicQuotient.include, CyclicQuotient.project, Periodicity.uCoeff,
    laurentState, graded, factor]

example [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)] :
    SBI.triangle integralModels 0 ∈ CategoryTheory.Pretriangulated.distTriang (DerivedCategory (ModuleCat.{0} ℤ)) :=
  SBI.triangle_distinguished integralModels 0

example [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)] :
    SBI.triangle torsionModels 0 ∈ CategoryTheory.Pretriangulated.distTriang (DerivedCategory (ModuleCat.{0} ℤ)) :=
  SBI.triangle_distinguished torsionModels 0

end MathlibExtTest.WeightedPeriodicLaurentSBI
