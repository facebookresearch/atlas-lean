/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyZeroDesc

/-!
# Native CE degree-zero homology and coefficient coinvariants

The coefficient coinvariants are the quotient by the linear span of the
actual Lie action values. The native degree-zero class map annihilates
this span. The universal native homology descent of the quotient map
and the native quotient descent of the class map are inverse linear
maps. This constructs the coinvariant equivalence with no flatness,
projectivity or selected output quotient comparison as input.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v w

namespace ChevalleyEilenberg.CoefficientHomologyZero

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable (M : Type w) [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]
local notation "C" => coefficientComplex R L M

/-- The linear span of the actual coefficient Lie action values. -/
def actionSpan : Submodule R M :=
  Submodule.span R (Set.range (fun p : L × M => ⁅p.1, p.2⁆))

/-- Every actual Lie action value belongs to its coefficient action span. -/
theorem lie_mem_actionSpan (x : L) (m : M) : ⁅x, m⁆ ∈ actionSpan R L M :=
  Submodule.subset_span ⟨(x, m), rfl⟩

/-- The action span is the range of the native bilinear Lie action map. -/
theorem actionSpan_eq_range : actionSpan R L M =
    LinearMap.range (LieModule.toModuleHom R L M).toLinearMap := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro z ⟨⟨x, m⟩, rfl⟩
    exact ⟨x ⊗ₜ[R] m, LieModule.toModuleHom_apply R L M x m⟩
  · rintro z ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using (actionSpan R L M).zero_mem
    | tmul x m =>
      simpa only [LieModule.toModuleHom_apply] using lie_mem_actionSpan R L M x m
    | add a b ha hb =>
      simpa only [map_add] using (actionSpan R L M).add_mem ha hb

/-- The actual coefficient action span is annihilated by native degree-zero CE classes. -/
theorem actionSpan_le_ker_classMap : actionSpan R L M ≤ (classMap R L M).ker := by
  apply Submodule.span_le.mpr
  rintro z ⟨⟨x, m⟩, rfl⟩
  exact classOf_lie R L M x m

/-- The native coefficient coinvariant module. -/
abbrev Coinvariants := M ⧸ actionSpan R L M

/-- The actual quotient map annihilates every coefficient Lie action value. -/
@[simp] theorem mkQ_lie (x : L) (m : M) : (actionSpan R L M).mkQ ⁅x, m⁆ = 0 := by
  exact (Submodule.Quotient.eq_zero_iff_mem).mpr (lie_mem_actionSpan R L M x m)

/-- The native class map descends through the actual action-span quotient. -/
def fromCoinvariants : Coinvariants R L M →ₗ[R] C.homology 0 :=
  (actionSpan R L M).liftQ (classMap R L M) (actionSpan_le_ker_classMap R L M)

/-- The quotient-to-homology map sends each quotient representative to its actual native CE class. -/
@[simp] theorem fromCoinvariants_mkQ (m : M) :
    fromCoinvariants R L M ((actionSpan R L M).mkQ m) = classOf R L M m :=
  LinearMap.congr_fun ((actionSpan R L M).liftQ_mkQ (classMap R L M) _) m

/-- Native homology descends to the actual coefficient coinvariant quotient. -/
def toCoinvariants : C.homology 0 →ₗ[R] Coinvariants R L M :=
  desc R L M (Coinvariants R L M) (actionSpan R L M).mkQ (mkQ_lie R L M)

/-- The homology-to-coinvariant map retains the quotient of every actual coefficient representative. -/
@[simp] theorem toCoinvariants_classOf (m : M) :
    toCoinvariants R L M (classOf R L M m) = (actionSpan R L M).mkQ m :=
  desc_classOf R L M _ _ _ m

/-- The two actual coinvariant maps are inverse on native degree-zero CE homology. -/
theorem fromCoinvariants_toCoinvariants (z : C.homology 0) :
    fromCoinvariants R L M (toCoinvariants R L M z) = z := by
  obtain ⟨m, rfl⟩ := classMap_surjective R L M z
  rw [toCoinvariants_classOf, fromCoinvariants_mkQ]

/-- The two actual coinvariant maps are inverse on the action-span quotient. -/
theorem toCoinvariants_fromCoinvariants (z : Coinvariants R L M) :
    toCoinvariants R L M (fromCoinvariants R L M z) = z := by
  obtain ⟨m, rfl⟩ := (actionSpan R L M).mkQ_surjective z
  rw [fromCoinvariants_mkQ, toCoinvariants_classOf]

/-- Actual native degree-zero CE coefficient homology is linearly equivalent to coefficient coinvariants. -/
def coinvariantsEquiv : C.homology 0 ≃ₗ[R] Coinvariants R L M :=
  LinearEquiv.ofLinearMap (toCoinvariants R L M) (fromCoinvariants R L M)
    (by ext z; exact toCoinvariants_fromCoinvariants R L M z)
    (by ext z; exact fromCoinvariants_toCoinvariants R L M z)

/-- The actual coinvariant equivalence sends a native coefficient class to its action-span quotient. -/
@[simp] theorem coinvariantsEquiv_classOf (m : M) :
    coinvariantsEquiv R L M (classOf R L M m) = (actionSpan R L M).mkQ m :=
  toCoinvariants_classOf R L M m

/-- A coefficient value represents zero native homology exactly when it lies in the action span. -/
theorem classOf_eq_zero_iff (m : M) : classOf R L M m = 0 ↔ m ∈ actionSpan R L M := by
  rw [← (coinvariantsEquiv R L M).map_eq_zero_iff, coinvariantsEquiv_classOf]
  exact Submodule.Quotient.eq_zero_iff_mem

end ChevalleyEilenberg.CoefficientHomologyZero
