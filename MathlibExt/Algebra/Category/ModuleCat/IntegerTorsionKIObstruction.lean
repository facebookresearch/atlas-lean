/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.KInjective.SingleCriterion
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# The actual integer-torsion obstruction to KI single complexes

For n>1 the short exact sequence Z --×n→ Z --mod n→ ZMod n gives a
native acyclic three-term integer cochain test. Reduction in degree zero
has no nullhomotopy into the single complex on the restricted ZMod n
module: its actual homotopy component would extend reduction across ×n.
Evaluation at one then gives zero equal to one in ZMod n.

This is a uniform actual-map obstruction, not a chosen value or a supplied
failure certificate. It implies noninjectivity of the restricted module
through the general native-single KI criterion. The field hypothesis is
not needed for this negative integer statement.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace ModuleCat

variable (n : ℕ)

abbrev restrictedZMod : ModuleCat.{0} ℤ :=
  (ModuleCat.restrictScalars (Int.castRingHom (ZMod n))).obj (ModuleCat.of (ZMod n) (ZMod n))

/-- The original integer map and original reduction map. -/
def integerMultiply : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ :=
  ModuleCat.ofHom ((n : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

def integerReduction : ModuleCat.of ℤ ℤ ⟶ restrictedZMod n := ModuleCat.ofHom
  { toFun := fun z => (z : ZMod n)
    map_add' := Int.cast_add
    map_smul' := fun r z => by
      change ((r * z : ℤ) : ZMod n) = (r : ZMod n) * (z : ZMod n)
      exact Int.cast_mul r z }

def integerTorsionSequence : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (integerMultiply n) (integerReduction n) (by
    ext z
    change (((n : ℤ) * z : ℤ) : ZMod n) = 0
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul])

/-- The actual multiplication/reduction sequence is short exact for n≠0. -/
theorem integerTorsionSequence_shortExact (hn : n ≠ 0) : (integerTorsionSequence n).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (integerTorsionSequence n).moduleCat_exact_iff.mpr
    intro z hz
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd z n).mp hz
    obtain ⟨a, ha⟩ := hd
    exact ⟨a, ha.symm⟩
  · apply (ModuleCat.mono_iff_injective (integerMultiply n)).mpr
    intro a b h
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn
    exact mul_left_cancel₀ hn' h
  · exact (ModuleCat.epi_iff_surjective (integerReduction n)).mpr ZMod.intCast_surjective

/-- No integer linear map extends reduction across the original ×n map
when the actual target ring is nontrivial. -/
theorem integerReduction_no_extension (hn : 1 < n) :
    ¬ ∃ s : ModuleCat.of ℤ ℤ ⟶ restrictedZMod n,
      integerMultiply n ≫ s = integerReduction n := by
  letI : Fact (1 < n) := ⟨hn⟩
  rintro ⟨s, hs⟩
  have h1 := DFunLike.congr_fun (congrArg
    (fun f : ModuleCat.of ℤ ℤ ⟶ restrictedZMod n => f.hom) hs) (1 : ℤ)
  change s.hom (n : ℤ) = (1 : ZMod n) at h1
  have h := s.hom.map_smul (n : ℤ) (1 : ℤ)
  rw [show (n : ℤ) • (1 : ℤ) = (n : ℤ) by simp] at h
  change s.hom (n : ℤ) = (n : ZMod n) * s.hom (1 : ℤ) at h
  rw [ZMod.natCast_self, zero_mul] at h
  exact zero_ne_one (h.symm.trans h1)

/-- The literal acyclic integer test retains its non-nullhomotopic
reduction map to the actual single complex. -/
theorem integerTorsionReduction_not_nullhomotopic (hn : 1 < n) :
    ¬ Nonempty (Homotopy ((integerTorsionSequence n).cochainTestToSingle (integerReduction n)) 0) :=
  (integerTorsionSequence n).cochainTestToSingle_not_nullhomotopic
    (integerReduction n) (integerReduction_no_extension n hn)

/-- The native single complex on restricted ZMod n fails KI for every
n>1, by the same original acyclic test and original reduction map. -/
theorem restrictedZMod_single_not_KInjective (hn : 1 < n) :
    ¬ ((HomologicalComplex.single (ModuleCat.{0} ℤ) (.up ℤ) 0).obj (restrictedZMod n)).IsKInjective := by
  intro h
  letI := h
  have hn0 : n ≠ 0 := by omega
  exact integerTorsionReduction_not_nullhomotopic n hn
    (CochainComplex.IsKInjective.nonempty_homotopy_zero
      ((integerTorsionSequence n).cochainTestToSingle (integerReduction n))
      ((integerTorsionSequence n).cochainTestComplex_acyclic (integerTorsionSequence_shortExact n hn0)))

/-- The same actual torsion module is noninjective in the integer module
category, recovered through the general single-complex KI criterion. -/
theorem restrictedZMod_not_injective (hn : 1 < n) : ¬ CategoryTheory.Injective (restrictedZMod n) := by
  intro h
  letI := h
  exact restrictedZMod_single_not_KInjective n hn
    (CochainComplex.isKInjective_single_zero_of_injective (restrictedZMod n))

end ModuleCat
