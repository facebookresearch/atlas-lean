/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Register.NestedEqualityDecision
public meta import CSLibExt.Computability.Automata.Register.NestedEqualityDecision

/-!
# Tests for the Section 9 Conjecture and multi-register decision procedures on `(ℕ × ℕ, =₁, =)`

Unit and `#guard` tests exercising `dclSystem_nestedEq`, `nra_and_coNra_imp_dra_nestedEq`,
`draRecognizable_iff_nra_and_coNra_nestedEq_nat`, `exists_dra_of_complementary_nras_nestedEq`,
and the computable decision procedures `nonemptyB`, `decideUniversalWith`, `decideUniversal`,
`decideContainment`, and `decideEquivalence` on multi-register automata over `(ℕ × ℕ, =₁, =)`.
-/

namespace Cslib.Automata.Register.NestedEqualityConjectureTests

open Cslib.Nominal Cslib.Language Cslib.Automata.Register
open Cslib.Automata.Register.NestedEqualityDecision
open scoped Pointwise

/-! ### Imaginary support of a `=₁`-equivalence class -/

private theorem supports_classZero :
    MulAction.Supports (RelAut (nestedEqStructure ℕ ℕ))
      (({Sum.inl 0} : Finset (NestedImag ℕ ℕ)) : Set (NestedImag ℕ ℕ))
      {p : ℕ × ℕ | p.1 = 0} := by
  intro g hg
  have h0 : RelAut.fstPerm g 0 = 0 := Sum.inl.inj (hg (Finset.mem_singleton_self _))
  ext p
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change (g⁻¹ • p).1 = 0 ↔ p.1 = 0
  have h := RelAut.fst_smul_eq_iff g (g⁻¹ • p) (0, 0)
  rw [smul_inv_smul] at h
  have hg00 : (g • ((0 : ℕ), (0 : ℕ))).1 = 0 := by
    rw [RelAut.smul_eq_fstPerm_sndPerm, h0]
  rw [hg00] at h
  exact h.symm

/-- Exact imaginary support of `{p : ℕ × ℕ | p.1 = 0}` is `{Sum.inl 0}` — resolving the Section 5
real-support counterexample via `NestedImag ℕ ℕ`. -/
private def classZero : DclFSSet (RelAut (nestedEqStructure ℕ ℕ)) (NestedImag ℕ ℕ) (ℕ × ℕ) where
  carrier := {p : ℕ × ℕ | p.1 = 0}
  finiteSupport := ⟨{Sum.inl 0}, supports_classZero⟩

example :
    (dclSystem_nestedEq ℕ ℕ).dclSupp classZero = {Sum.inl 0} := by
  have hsub : (dclSystem_nestedEq ℕ ℕ).dclSupp classZero ⊆ {Sum.inl 0} :=
    (dclSystem_nestedEq ℕ ℕ).dclSupp_subset_of_isClosed
      (fun u hu v hv => by
        have rfl_u : u = Sum.inl 0 := Finset.mem_singleton.mp hu
        subst rfl_u
        exact hv)
      (DclFSSet.supports_iff_carrier.mpr supports_classZero)
  refine Finset.Subset.antisymm hsub fun u hu => ?_
  rw [Finset.mem_singleton.mp hu]
  by_contra hnot
  have hempty : (dclSystem_nestedEq ℕ ℕ).dclSupp classZero = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun v hv =>
      hnot ((Finset.mem_singleton.mp (hsub hv)) ▸ hv)
  let π : RelAut (nestedEqStructure ℕ ℕ) := RelAut.ofWreath (Equiv.swap 0 1) fun _ => 1
  have hfix := (dclSystem_nestedEq ℕ ℕ).dclSupp_supports classZero π fun v hv => by
    rw [hempty] at hv
    exact absurd (Finset.mem_coe.mp hv) (Finset.notMem_empty _)
  have hmem : π • ((0 : ℕ), (0 : ℕ)) ∈ (π • classZero).carrier :=
    Set.smul_mem_smul_set (show ((0 : ℕ), (0 : ℕ)) ∈ classZero.carrier from rfl)
  rw [hfix] at hmem
  have h10 : (Equiv.swap (0 : ℕ) 1) 0 = 0 := hmem
  simp at h10

/-! ### Multi-register `DRA = NRA ∩ co-NRA` over `(ℕ × ℕ, =₁, =)` -/

example (L : Language (Bool × (ℕ × ℕ)))
    (hL : IsNRARecognizable (nestedEqStructure ℕ ℕ) L)
    (hLc : IsNRARecognizable (nestedEqStructure ℕ ℕ) Lᶜ) :
    IsDRARecognizable (nestedEqStructure ℕ ℕ) L ∧
      IsDRARecognizable (nestedEqStructure ℕ ℕ) Lᶜ :=
  nra_and_coNra_imp_dra_nestedEq_nat hL hLc

/-! ### Executable `#guard` checks of `nonemptyB` and `decideUniversalWith` on 2-register RAs -/

/-- Two-state control with an accepting loop `p` and a dead state `d`. -/
private inductive NestedDeadState
  | p
  | d
  deriving DecidableEq

private instance : Fintype NestedDeadState := ⟨{.p, .d}, fun x => by cases x <;> simp⟩

/-- A 2-register unambiguous RA over `(ℕ × ℕ, =₁, =)` accepting every word, with a dead `=₁`-branch
that `nonemptyB` prunes so `decideUniversalWith _ 1` already succeeds. -/
private def univTwoRegDesc : ListDesc NestedEqSig Unit NestedDeadState 2 where
  init := {.p}
  accept := {.p}
  rules :=
    [⟨.p, (), .top, some 0, .p⟩,
     ⟨.p, (), .rel .eqFst ![some 0, none], some 1, .d⟩]

#guard nonemptyB univTwoRegDesc ⟨.p, fun _ => some (0, 0)⟩
#guard !nonemptyB univTwoRegDesc ⟨.d, fun _ => some (0, 0)⟩
#guard decideUniversalWith univTwoRegDesc 1

/-- Independent semantic check via `decideUniversal_iff` and `decideContainment_iff` on 2-register
automata over `(ℕ × ℕ, =₁, =)`. -/
private def nonUnivTwoRegDesc : ListDesc NestedEqSig Unit Bool 2 where
  init := {false}
  accept := {true}
  rules :=
    [⟨false, (), .top, some 0, true⟩,
     ⟨true, (), .rel .eqFst ![some 0, none], some 1, true⟩]

#guard !decideUniversalWith nonUnivTwoRegDesc 2

example (hB : (univTwoRegDesc.toRA (nestedEqStructure ℕ ℕ)).IsUnambiguous) :
    decideContainment nonUnivTwoRegDesc univTwoRegDesc = true ↔
      (nonUnivTwoRegDesc.toRA (nestedEqStructure ℕ ℕ)).language ≤
        (univTwoRegDesc.toRA (nestedEqStructure ℕ ℕ)).language :=
  decideContainment_iff nonUnivTwoRegDesc univTwoRegDesc hB

end Cslib.Automata.Register.NestedEqualityConjectureTests
