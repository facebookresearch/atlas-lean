/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.FiniteFieldVectorSpace
public import CSLibExt.Computability.Automata.Register.VectorSpaceStoreOnly
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Tests for ω-Stable Extensions of Store-Only Determinization

Instantiation and axiom checks for:
* `WreathModularClosure`: the wreath closure system over `ℕ` with `𝔽₂^(ℕ)` fibers.
* `FiniteFieldVectorSpace`: the closure system and homogeneity of `𝔽₃^(ℕ)`, and the collapse
  theorems applied to concrete complementary automata.
* `VectorSpaceStoreOnly`: one-register determinization and sum-free blindness on concrete
  automata and words.
-/

@[expose] public section

namespace Cslib.Automata.Register.OmegaStableExtensionsTests

open Cslib.Nominal Cslib.Language

/-! ### 1. Wreath closure systems -/

/-- The wreath closure bound over `ℕ` with `𝔽₂^(ℕ)` fibers is `n + n * 2 ^ n`. -/
theorem test_wreath_clBound :
    (ModClosureSystem.wreath ℕ VecF2.modClosureSystem_vecF2).clBound 2 = 10 := rfl

/-- Closing a fiber point adds its base point. -/
theorem test_wreath_cl_adds_base :
    (Sum.inl 0 : ℕ ⊕ (ℕ × VecF2)) ∈ (ModClosureSystem.wreath ℕ VecF2.modClosureSystem_vecF2).cl
      {Sum.inr (0, VecF2.stdBasis 0)} := by
  rw [ModClosureSystem.wreath_cl, WreathClosure.mem_wcl_inl]
  exact WreathClosure.inr_mem_base (Finset.mem_singleton_self _)

/-! ### 2. Finite-field vector spaces -/

instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The closure bound of `𝔽₃^(ℕ)` is `3 ^ n`. -/
theorem test_vecF3_clBound : (VecFq.modClosureSystem (ZMod 3)).clBound 2 = 9 := by
  change Fintype.card (ZMod 3) ^ 2 = 9
  simp [ZMod.card]

/-- Over `𝔽₃`, the automorphism group moves `e₀` to `e₁` while fixing `{0}`. -/
theorem test_vecF3_move :
    ∃ g : VecFqAut (ZMod 3), g • VecFq.stdFq (K := ZMod 3) 0 = VecFq.stdFq (K := ZMod 3) 1 := by
  have hne : ∀ k, (VecFq.stdFq k : VecFq (ZMod 3)) ∉ ({0} : Finset (VecFq (ZMod 3))) :=
    fun k h => (Finsupp.single_ne_zero.mpr one_ne_zero) (Finset.mem_singleton.mp h)
  obtain ⟨σ, -, hσ⟩ := VecFq.exists_aut_fix_move VecFq.isSubspaceFq_zero (hne 0) (hne 1)
  exact ⟨σ, hσ⟩

/-! ### 3. Concrete complementary automata -/

/-- The one-state, one-register automaton accepting every word over `Unit` labels. -/
def univAutomaton {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom) :
    RegisterAutomaton M Unit Unit 1 where
  init := {()}
  accept := {()}
  rules := {⟨(), (), .top, none, ()⟩}
  rules_finite := Set.finite_singleton _

/-- The automaton with no initial state. -/
def emptyAutomaton {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom) :
    RegisterAutomaton M Unit Unit 1 where
  init := ∅
  accept := ∅
  rules := ∅
  rules_finite := Set.finite_empty

theorem univAutomaton_run {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom)
    (w : List (Unit × Atom)) :
    (univAutomaton M).Run (Config.init ()) w (Config.init ()) := by
  induction w with
  | nil => exact .nil _
  | cons p w ih =>
    refine .cons ⟨⟨(), (), .top, none, ()⟩, rfl, rfl, rfl, rfl,
      ⟨fun i hi => absurd hi (Finset.notMem_empty i), trivial⟩, rfl⟩ ih

theorem mem_univAutomaton_language {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom)
    (w : List (Unit × Atom)) : w ∈ (univAutomaton M).language :=
  (RegisterAutomaton.mem_language_iff _ w).mpr ⟨(), rfl, _, univAutomaton_run M w, rfl⟩

theorem emptyAutomaton_language {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom) :
    (emptyAutomaton M).language = (univAutomaton M).languageᶜ := by
  ext w
  constructor
  · intro h
    obtain ⟨_, hq₀, -⟩ := (RegisterAutomaton.mem_language_iff _ w).mp h
    exact absurd hq₀ (Set.notMem_empty _)
  · intro h
    exact absurd (mem_univAutomaton_language M w) h

/-- The complementary pair (universal, empty) satisfies the `NRA ∩ co-NRA` hypotheses over
`𝔽₃^(ℕ)`, and the collapse theorem applies. -/
theorem test_vecF3_collapse :
    ∃ hEqv : IsEquivariantLang (VecFqAut (ZMod 3))
        (univAutomaton (vecFqStructure (ZMod 3))).language,
      OrbitFinite (VecFqAut (ZMod 3)) (VecFq (ZMod 3)) (Set.univ : Set (DataNerodeClass _ hEqv)) :=
  orbitFinite_nerodeClass_of_nra_and_coNra_vecFq
    ⟨1, Nat.one_pos, Unit, inferInstance, univAutomaton _, rfl⟩
    ⟨1, Nat.one_pos, Unit, inferInstance, emptyAutomaton _, emptyAutomaton_language _⟩

/-- The same pair over the fibered space `ℕ × 𝔽₂^(ℕ)`. -/
theorem test_grassmannian_collapse :
    ∃ hEqv : IsEquivariantLang (RelAut (grassmannianEqStructure ℕ))
        (univAutomaton (grassmannianEqStructure ℕ)).language,
      OrbitFinite (RelAut (grassmannianEqStructure ℕ)) (ℕ × VecF2)
        (Set.univ : Set (DataNerodeClass _ hEqv)) :=
  orbitFinite_nerodeClass_of_nra_and_coNra_grassmannianEq
    ⟨1, Nat.one_pos, Unit, inferInstance, univAutomaton _, rfl⟩
    ⟨1, Nat.one_pos, Unit, inferInstance, emptyAutomaton _, emptyAutomaton_language _⟩

/-- One-register determinization applies to the concrete pair over `(𝔽₂^(ℕ), +, 0)`. -/
theorem test_oneReg_dra :
    IsDRARecognizable vecF2Structure (univAutomaton vecF2Structure).language :=
  dra_of_oneReg_nra_and_coNra_vecF2 (univAutomaton _) (emptyAutomaton _)
    (emptyAutomaton_language _)

/-! ### 4. Sum-free words -/

theorem isSumFreeWord_singleton (a : VecF2) (ha : a ≠ 0) : IsSumFreeWord [((), a)] := by
  refine ⟨fun h => ha ?_, by simp, fun x hx y hy _ _ hxy => ?_⟩
  · have h' : (0 : VecF2) = a := by simpa [wordAtoms] using h
    exact h'.symm
  · have hx' : x = a := by simpa [wordAtoms] using hx
    have hy' : y = a := by simpa [wordAtoms] using hy
    exact absurd (hx'.trans hy'.symm) hxy

theorem stdBasis_ne_zero (k : ℕ) : VecF2.stdBasis k ≠ 0 :=
  fun h => VecF2.stdBasis_ne_zero_coord k (by rw [h, Finsupp.zero_apply])

/-- Store-only automata cannot distinguish two sum-free one-letter words. -/
theorem test_sumFree_blind {Q : Type*} {r : ℕ} (A : RegisterAutomaton vecF2Structure Unit Q r) :
    [((), VecF2.stdBasis 0)] ∈ A.language ↔ [((), VecF2.stdBasis 1)] ∈ A.language :=
  mem_language_iff_of_sumFree_vecF2 A (isSumFreeWord_singleton _ (stdBasis_ne_zero 0))
    (isSumFreeWord_singleton _ (stdBasis_ne_zero 1)) rfl

end Cslib.Automata.Register.OmegaStableExtensionsTests

#print axioms Cslib.Nominal.ModClosureSystem.wreath
#print axioms Cslib.Nominal.ModClosureSystem.support_inter_of_fresh_of_agree
#print axioms Cslib.Nominal.WreathClosure.exists_universal_wcl
#print axioms Cslib.Nominal.WreathClosure.modular_drop_wcl
#print axioms Cslib.Automata.Register.VecFq.exists_relAut_extending
#print axioms Cslib.Automata.Register.VecFq.modClosureSystem
#print axioms Cslib.Automata.Register.hasAtMostOrbits_nerodeClass_of_modClosureSystem
#print axioms Cslib.Automata.Register.orbitFinite_nerodeClass_of_modClosureSystem
#print axioms Cslib.Automata.Register.exists_orbitFiniteDA_of_modClosureSystem
#print axioms Cslib.Automata.Register.hasAtMostOrbits_config_vecFq
#print axioms Cslib.Automata.Register.orbitFinite_nerodeClass_of_nra_and_coNra_vecFq
#print axioms Cslib.Automata.Register.exists_orbitFiniteDA_of_nra_and_coNra_vecFq
#print axioms Cslib.Automata.Register.orbitFinite_nerodeClass_of_nra_and_coNra_grassmannianEq
#print axioms Cslib.Automata.Register.exists_orbitFiniteDA_of_nra_and_coNra_grassmannianEq
#print axioms Cslib.Automata.Register.clSupp_eq_addSpan_reachable_inter_vecF2
#print axioms Cslib.Automata.Register.clSupp_eq_addSpan_filter_vecF2
#print axioms Cslib.Automata.Register.exists_bounded_input_support_nerodeClass_vecF2
#print axioms Cslib.Automata.Register.exists_uniform_bounded_input_support_nerodeClass_vecF2
#print axioms Cslib.Automata.Register.dra_of_oneReg_nra_and_coNra_vecF2
#print axioms Cslib.Automata.Register.dra_of_oneReg_nra_and_coOneReg_nra_vecF2
#print axioms Cslib.Automata.Register.evalPartial_indep_of_sumFree_vecF2
#print axioms Cslib.Automata.Register.mem_language_iff_of_sumFree_vecF2
#print axioms Cslib.Automata.Register.OmegaStableExtensionsTests.test_vecF3_collapse
#print axioms Cslib.Automata.Register.OmegaStableExtensionsTests.test_grassmannian_collapse
#print axioms Cslib.Automata.Register.OmegaStableExtensionsTests.test_oneReg_dra
#print axioms Cslib.Automata.Register.OmegaStableExtensionsTests.test_sumFree_blind
