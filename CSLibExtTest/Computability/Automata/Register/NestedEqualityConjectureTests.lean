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

Unit and `#guard` tests exercising `dclSystem_nestedEq`, `realSupport_of_supports`,
`hasAtMostOrbits_config_nestedEq`, `card_le_of_nonemptyReachable_nestedEq`,
`nra_and_coNra_imp_dra_nestedEq_nat`, `draRecognizable_iff_nra_and_coNra_nestedEq_nat`,
`exists_dra_of_complementary_nras_nestedEq` (with asymmetric register counts), and the decision
procedures `nonemptyB`, `decideUniversalWith`, `decideUniversal_iff`, `decideContainment_iff`, and
`decideEquivalence_iff` on multi-register automata over `(ℕ × ℕ, =₁, =)`.
-/

namespace Cslib.Automata.Register.NestedEqualityConjectureTests

open Cslib.Nominal Cslib.Language Cslib.Automata.Register
open Cslib.Automata.Register.NestedEqualityDecision
open scoped Pointwise

/-! ### Imaginary and real supports of a `=₁`-equivalence class -/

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

private def classZero : DclFSSet (RelAut (nestedEqStructure ℕ ℕ)) (NestedImag ℕ ℕ) (ℕ × ℕ) where
  carrier := {p : ℕ × ℕ | p.1 = 0}
  finiteSupport := ⟨{Sum.inl 0}, supports_classZero⟩

/-- The least `dcl`-closed support of `{p : ℕ × ℕ | p.1 = 0}` in `NestedImag ℕ ℕ` is `{Sum.inl 0}`,
and `realSupport_of_supports` extracts a singleton real pair support of `{p : ℕ × ℕ | p.1 = 0}`. -/
example :
    (dclSystem_nestedEq ℕ ℕ).dclSupp classZero = {Sum.inl 0} ∧
      ∃ P : Finset (ℕ × ℕ), P.card ≤ 1 ∧
        MulAction.Supports (RelAut (nestedEqStructure ℕ ℕ))
          (P : Set (ℕ × ℕ)) {p : ℕ × ℕ | p.1 = 0} := by
  refine ⟨?_, ?_⟩
  · have hsub : (dclSystem_nestedEq ℕ ℕ).dclSupp classZero ⊆ {Sum.inl 0} :=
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
  · obtain ⟨P, hPcard, hPsup⟩ := realSupport_of_supports supports_classZero
    exact ⟨P, hPcard, hPsup⟩

/-- Zero-register configuration orbit bound `Nat.card Bool * 1 = 2` over `(ℕ × ℕ, =₁, =)`. -/
example : HasAtMostOrbits (RelAut (nestedEqStructure ℕ ℕ))
    (Set.univ : Set (Config Bool (ℕ × ℕ) 0)) 2 := by
  simpa using hasAtMostOrbits_config_nestedEq Bool ℕ ℕ 0

/-! ### Multi-register `DRA = NRA ∩ co-NRA` and quantitative bounds over `(ℕ × ℕ, =₁, =)` -/

example (L : Language (Bool × (ℕ × ℕ)))
    (hL : IsNRARecognizable (nestedEqStructure ℕ ℕ) L)
    (hLc : IsNRARecognizable (nestedEqStructure ℕ ℕ) Lᶜ) :
    IsDRARecognizable (nestedEqStructure ℕ ℕ) L ∧
      IsDRARecognizable (nestedEqStructure ℕ ℕ) Lᶜ :=
  nra_and_coNra_imp_dra_nestedEq_nat hL hLc

example (L : Language (Bool × (ℕ × ℕ))) :
    IsDRARecognizable (nestedEqStructure ℕ ℕ) L ↔
      IsNRARecognizable (nestedEqStructure ℕ ℕ) L ∧
        IsNRARecognizable (nestedEqStructure ℕ ℕ) Lᶜ :=
  draRecognizable_iff_nra_and_coNra_nestedEq_nat

example {Q₁ Q₂ : Type} [Finite Q₁] [Finite Q₂] {L : Language (Bool × (ℕ × ℕ))}
    (A : RegisterAutomaton (nestedEqStructure ℕ ℕ) Bool Q₁ 2)
    (B : RegisterAutomaton (nestedEqStructure ℕ ℕ) Bool Q₂ 0)
    (hA : A.language = L) (hB : B.language = Lᶜ) :
    let r := nestedDetRegisterBound (Nat.card Q₁) 2 (Nat.card Q₂) 0
    ∃ n ≤ nestedDetStateBound (Nat.card Q₁) 2 (Nat.card Q₂) 0,
      ∃ D : RegisterAutomaton (nestedEqStructure ℕ ℕ) Bool (Fin n) r,
        D.IsDeterministic ∧ D.language = L :=
  exists_dra_of_complementary_nras_nestedEq A B hA hB

/-! ### Executable `#guard` checks and Theorem 4 equivalences on 2-register RAs -/

/-- Two-state control with an accepting loop `p` and a dead state `d`. -/
private inductive NestedDeadState
  | p
  | d
  deriving DecidableEq

private instance : Fintype NestedDeadState := ⟨{.p, .d}, fun x => by cases x <;> simp⟩

/-- A 2-register automaton over `(ℕ × ℕ, =₁, =)` looping on accepting state `p` on every letter,
with a dead `=₁`-branch into `d` that `nonemptyB` prunes so `decideUniversalWith _ 1` succeeds. -/
private def univTwoRegDesc : ListDesc NestedEqSig Unit NestedDeadState 2 where
  init := {.p}
  accept := {.p}
  rules :=
    [⟨.p, (), .top, some 0, .p⟩,
     ⟨.p, (), .rel .eqFst ![some 0, none], some 1, .d⟩]

#guard nonemptyB univTwoRegDesc ⟨.p, fun _ => some (0, 0)⟩
#guard !nonemptyB univTwoRegDesc ⟨.d, fun _ => some (0, 0)⟩
#guard decideUniversalWith univTwoRegDesc 1

/-- A 2-register automaton over `(ℕ × ℕ, =₁, =)` whose initial state rejects, so it rejects `[]`. -/
private def nonUnivTwoRegDesc : ListDesc NestedEqSig Unit Bool 2 where
  init := {false}
  accept := {true}
  rules :=
    [⟨false, (), .top, some 0, true⟩,
     ⟨true, (), .rel .eqFst ![some 0, none], some 1, true⟩]

#guard !decideUniversalWith nonUnivTwoRegDesc 2

example (hB : (univTwoRegDesc.toRA (nestedEqStructure ℕ ℕ)).IsUnambiguous)
    (hUniv : (univTwoRegDesc.toRA (nestedEqStructure ℕ ℕ)).language = Set.univ)
    (w : List (Unit × (ℕ × ℕ)))
    (Y : Finset (Config NestedDeadState (ℕ × ℕ) 2))
    (hY : ∀ c, c ∈ Y ↔ c ∈ (univTwoRegDesc.toRA (nestedEqStructure ℕ ℕ)).reachable w ∧
      ((univTwoRegDesc.toRA (nestedEqStructure ℕ ℕ)).configLang c :
        Set (List (Unit × (ℕ × ℕ)))).Nonempty) :
    Y.card ≤ nestedUniversalBound NestedDeadState 2 :=
  card_le_of_nonemptyReachable_nestedEq _ hB hUniv w Y hY

example (hB : (univTwoRegDesc.toRA (nestedEqStructure ℕ ℕ)).IsUnambiguous) :
    (decideUniversal univTwoRegDesc = true ↔
      (univTwoRegDesc.toRA (nestedEqStructure ℕ ℕ)).language = Set.univ) ∧
    (decideContainment nonUnivTwoRegDesc univTwoRegDesc = true ↔
      (nonUnivTwoRegDesc.toRA (nestedEqStructure ℕ ℕ)).language ≤
        (univTwoRegDesc.toRA (nestedEqStructure ℕ ℕ)).language) ∧
    (decideEquivalence univTwoRegDesc univTwoRegDesc = true ↔
      (univTwoRegDesc.toRA (nestedEqStructure ℕ ℕ)).language =
        (univTwoRegDesc.toRA (nestedEqStructure ℕ ℕ)).language) :=
  ⟨decideUniversal_iff univTwoRegDesc hB,
   decideContainment_iff nonUnivTwoRegDesc univTwoRegDesc hB,
   decideEquivalence_iff univTwoRegDesc univTwoRegDesc hB hB⟩

end Cslib.Automata.Register.NestedEqualityConjectureTests
