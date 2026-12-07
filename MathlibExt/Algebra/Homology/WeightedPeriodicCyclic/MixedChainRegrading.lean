/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.Basic
public import MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.DiagonalCutoff
public import MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.Periodicity
public import Mathlib.Algebra.Homology.Embedding.Extend

/-!
# Constant-weight cochain models of nonnegative mixed chains

The native shape embedding sends chain degree m to cochain degree -m
and extends by zero in positive cochain degrees. The original mixed
operator B becomes a closed degree-minus-one cochain. The degree-zero
mixed boundary equation is used explicitly when proving closedness.

Assigning this same cochain complex to every weight gives the constant
weighted model. Its positive-degree vanishing earns a diagonal cutoff
for each periodic degree, hence the actual Laurent/full-product
comparison. No Connes operator is attached to an arbitrary bimodule.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u

namespace MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.MixedChainRegrading

variable {R : Type u} [CommRing R] (K : MixedComplex (ModuleCat.{u} R))

/-- Regrade the actual nonnegative chain complex along the native shape embedding. -/
abbrev regrade : CochainComplex (ModuleCat.{u} R) ℤ :=
  K.underlying.extend ComplexShape.embeddingDownNat

/-- The native extension identifies cochain degree -m with the original chain degree m. -/
def degreeIso (m : ℕ) : (regrade K).X (-(m : ℤ)) ≅ K.underlying.X m :=
  K.underlying.extendXIso ComplexShape.embeddingDownNat rfl

/-- The native extended differential is the actual original chain differential. -/
theorem differential_neg (i j : ℕ) :
    (regrade K).d (-(i : ℤ)) (-(j : ℤ)) =
      (degreeIso K i).hom ≫ K.underlying.d i j ≫ (degreeIso K j).inv :=
  K.underlying.extend_d_eq ComplexShape.embeddingDownNat rfl rfl

/-- Native extension by zero earns the positive cochain-degree vanishing. -/
theorem isZero_positive (a : ℤ) (ha : 0 < a) : IsZero ((regrade K).X a) :=
  K.underlying.isZero_extend_X ComplexShape.embeddingDownNat a (fun m => by
    change -(m : ℤ) ≠ a
    omega)

/-- The original B map, with the actual native extension transports, is a degree-minus-one cochain. -/
def epsilon : Cochain (regrade K) (regrade K) (-1) := Cochain.mk (fun a b hab =>
  if ha : a ≤ 0 then
    (K.underlying.extendXIso ComplexShape.embeddingDownNat
      (show -(((-a).toNat : ℕ) : ℤ) = a by
        rw [Int.toNat_of_nonneg (by omega)]; omega)).hom ≫
      K.B (-a).toNat ≫
        (K.underlying.extendXIso ComplexShape.embeddingDownNat
          (show -(((-a).toNat + 1 : ℕ) : ℤ) = b by
            rw [Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg (by omega)]; omega)).inv
  else 0)

/-- The regraded mixed cochain retains the actual B component in every original chain degree. -/
@[simp]
theorem epsilon_v_neg (m : ℕ) :
    (epsilon K).v (-(m : ℤ)) (-((m + 1 : ℕ) : ℤ)) (by omega) =
      (degreeIso K m).hom ≫ K.B m ≫ (degreeIso K (m + 1)).inv := by
  simp [epsilon, degreeIso, show -(m : ℤ) ≤ 0 by omega]

/-- The mixed cochain has the native zero component in positive cochain degrees. -/
@[simp]
theorem epsilon_v_positive (a b : ℤ) (hab : a + (-1 : ℤ) = b) (ha : 0 < a) :
    (epsilon K).v a b hab = 0 := by
  simp [epsilon, show ¬ a ≤ 0 by omega]

/-- The original degree-zero and positive-degree mixed equations earn closedness after regrading. -/
theorem epsilon_closed : δ (-1) 0 (epsilon K) = 0 := by
  apply Cochain.ext
  intro a b hab
  have hb : b = a := by omega
  subst b
  by_cases ha : 0 < a
  · exact (isZero_positive K a ha).eq_of_src _ _
  · rw [δ_v (-1) 0 (by omega) (epsilon K) a a (by omega) (a - 1) (a + 1) rfl rfl,
      Int.negOnePow_zero, one_smul, Cochain.zero_v]
    by_cases hzero : a = 0
    · subst a
      have hd : (regrade K).d 0 1 = 0 := (isZero_positive K 1 (by omega)).eq_zero_of_tgt _
      rw [hd, CategoryTheory.Limits.zero_comp, add_zero]
      have he : (epsilon K).v 0 (-1) (by omega) =
          (degreeIso K 0).hom ≫ K.B 0 ≫ (degreeIso K 1).inv := by
        simpa using epsilon_v_neg K 0
      have hd' : (regrade K).d (-1) 0 =
          (degreeIso K 1).hom ≫ K.underlying.d 1 0 ≫ (degreeIso K 0).inv := by
        simpa using differential_neg K 1 0
      rw [he, hd']
      have h := congrArg (fun f => (degreeIso K 0).hom ≫ f ≫ (degreeIso K 0).inv)
        K.B_b_zero
      simpa [Category.assoc] using h
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, a = -((m + 1 : ℕ) : ℤ) := by
        refine ⟨(-a - 1).toNat, ?_⟩
        rw [Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg (by omega)]
        omega
      subst a
      have hprev : -((m + 1 : ℕ) : ℤ) - 1 = -((m + 2 : ℕ) : ℤ) := by omega
      have hnext : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by omega
      rw [hprev, hnext, epsilon_v_neg, epsilon_v_neg, differential_neg, differential_neg]
      have h := congrArg (fun f => (degreeIso K (m + 1)).hom ≫ f ≫ (degreeIso K (m + 1)).inv)
        (K.anticomm m)
      simpa [Category.assoc, CategoryTheory.Preadditive.comp_add,
        CategoryTheory.Preadditive.add_comp] using h

/-- The original B-square earns the square-zero regraded cochain without an outcome hypothesis. -/
theorem epsilon_square :
    (epsilon K).comp (epsilon K) (show (-1 : ℤ) + -1 = -2 by omega) = 0 := by
  apply Cochain.ext
  intro a b hab
  by_cases ha : 0 < a
  · exact (isZero_positive K a ha).eq_of_src _ _
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, a = -(m : ℤ) := by
      refine ⟨(-a).toNat, ?_⟩
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    have hb : b = -((m + 2 : ℕ) : ℤ) := by omega
    subst a b
    rw [Cochain.comp_v _ _ (by omega) (-(m : ℤ)) (-((m + 1 : ℕ) : ℤ))
      (-((m + 2 : ℕ) : ℤ)) (by omega) (by omega), epsilon_v_neg, epsilon_v_neg]
    have h := congrArg (fun f => (degreeIso K m).hom ≫ f ≫ (degreeIso K (m + 2)).inv)
      (K.B_sq m)
    simpa [Category.assoc] using h

/-- The constant-weight mixed cochain model retains the actual regraded chain complex and B. -/
def graded : GradedMixed R where
  weight _ := regrade K
  epsilon _ := epsilon K
  closed _ := epsilon_closed K
  square _ := epsilon_square K

/-- The original nonnegative domain earns the actual periodic diagonal cutoff at every weight and degree. -/
theorem diagonalCutoff (p n : ℤ) : DiagonalCutoff.HasCutoff (graded K) p n := by
  refine ⟨n.natAbs + 1, ?_⟩
  intro j hj
  refine isZero_positive K (n - 2 * j) ?_
  have hn : -n ≤ (n.natAbs : ℤ) := by
    simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -n))
  omega

variable {K} {L : MixedComplex (ModuleCat.{u} R)} (f : K ⟶ L)

/-- A genuine mixed-chain map induces the stock extended cochain map at every constant weight. -/
def map : MixedMap (graded K) (graded L) where
  map _ := HomologicalComplex.extendMap f.underlying ComplexShape.embeddingDownNat
  epsilon _ a b hab := by
    by_cases ha : 0 < a
    · exact (isZero_positive K a ha).eq_of_src _ _
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, a = -(m : ℤ) := by
        refine ⟨(-a).toNat, ?_⟩
        rw [Int.toNat_of_nonneg (by omega)]
        omega
      have hb : b = -((m + 1 : ℕ) : ℤ) := by omega
      subst a b
      change (epsilon K).v _ _ _ ≫ _ = _ ≫ (epsilon L).v _ _ _
      rw [epsilon_v_neg, epsilon_v_neg,
        HomologicalComplex.extendMap_f f.underlying ComplexShape.embeddingDownNat rfl,
        HomologicalComplex.extendMap_f f.underlying ComplexShape.embeddingDownNat rfl]
      have h := congrArg (fun g => (degreeIso K m).hom ≫ g ≫ (degreeIso L (m + 1)).inv)
        (f.comm_B m)
      simpa [degreeIso, Category.assoc] using h.symm

variable (K) (M : ∀ p : ℤ, NegativeCyclicModel (graded K) p)

/-- For every actual normalized negative model of a nonnegative mixed chain, the canonical Laurent inclusion
is the earned completed-product comparison. -/
def completedComparison (p : ℤ) : LaurentDifferential.complex M p ≅ DiagonalCutoff.productComplex M p :=
  DiagonalCutoff.complexIso M p (diagonalCutoff K p)

/-- The completed comparison uses the original canonical coefficient inclusion. -/
@[simp]
theorem completedComparison_hom (p : ℤ) :
    (completedComparison K M p).hom = DiagonalCutoff.map M p :=
  DiagonalCutoff.complexIso_hom M p (diagonalCutoff K p)

/-- The actual Laurent complexes of a constant-weight ground model do not depend on the weight parameter. -/
theorem complex_weight_independent (p q : ℤ) :
    LaurentDifferential.complex M p = LaurentDifferential.complex M q := by
  rfl

/-- Constant weights turn the original weighted coefficient shift into same-complex two-periodicity.
The forward coefficient shift raises cochain degree by two, hence lowers homological degree by two. -/
def periodicity (p : ℤ) : LaurentDifferential.complex M p ≅
    (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).obj
      (LaurentDifferential.complex M p) :=
  Periodicity.iso M p ≪≫
    (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).mapIso
      (eqToIso (complex_weight_independent K M (p - 1) p))

end MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.MixedChainRegrading
