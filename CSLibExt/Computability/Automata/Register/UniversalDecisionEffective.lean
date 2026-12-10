/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.Basic
public import CSLibExt.Computability.Automata.Register.UniversalDecisionClosure

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Effective register automata over `ℕ`-atoms and decidable configuration nonemptiness

This module gives a finite, effective input representation of register automata over the equality
atoms `ℕ` (`FinRA`), with computable guard evaluation and computable successor configurations,
and proves that nonemptiness of configuration languages is decidable by a computable search
(`FinRA.nonemptyB`). Nonemptiness is the trimming step used in Section 7 of Klin, Lasota, and
Toruńczyk (FoSSaCS 2021): "since NRA emptiness is decidable, it is not difficult to modify any
given NRA to one with only nonempty configurations".

## Main definitions

* `FinRA S Q r`: a register automaton given by finite lists of initial and accepting states and a
  finite list of transition rules; `FinRA.toRA` is its semantics as a `RegisterAutomaton` over
  `eqStructure ℕ`.
* `FinRA.next`: the computable finite set of successor configurations along a data letter.
* `FinRA.configSystem`: configurations of a `FinRA` as a `NominalSystem`.
* `FinRA.nonemptyB`: a computable test for nonemptiness of a configuration language.

## Main results

* `FinRA.mem_next`: `next` computes exactly the one-step successors of `toRA`.
* `FinRA.nonemptyB_iff`: `nonemptyB c = true` iff the configuration language of `c` is nonempty.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Section 7.
-/

@[expose] public section

namespace Cslib.Automata.Register.UniversalDecision

open Cslib.Automata.Register

/-! ### Decidable guards over equality atoms -/

/-- Total evaluation of an equality-atom guard is decidable. -/
instance decidableEvalTotal {r : ℕ} (reg : Fin r → ℕ) (x : ℕ) :
    ∀ φ : QFFormula eqSig r, Decidable (QFFormula.evalTotal (eqStructure ℕ) reg x φ)
  | .top => isTrue trivial
  | .bot => isFalse fun h => h
  | .eq u v =>
    inferInstanceAs (Decidable (QFFormula.evalVar reg x u = QFFormula.evalVar reg x v))
  | .rel R _ => PEmpty.elim R
  | .neg φ => @instDecidableNot _ (decidableEvalTotal reg x φ)
  | .and φ ψ => @instDecidableAnd _ _ (decidableEvalTotal reg x φ) (decidableEvalTotal reg x ψ)
  | .or φ ψ => @instDecidableOr _ _ (decidableEvalTotal reg x φ) (decidableEvalTotal reg x ψ)

/-- Partial evaluation of an equality-atom guard is decidable. -/
instance decidableEvalPartial {r : ℕ} (a : Fin r → Option ℕ) (x : ℕ) (φ : QFFormula eqSig r) :
    Decidable (QFFormula.evalPartial (eqStructure ℕ) a x φ) :=
  inferInstanceAs (Decidable ((∀ i ∈ φ.usedRegs, (a i).isSome) ∧
    QFFormula.evalTotal (eqStructure ℕ) (fun i => (a i).getD x) x φ))

/-! ### Configurations over `ℕ`-atoms -/

/-- Configurations with decidable control states and atoms have decidable equality. -/
instance instDecidableEqConfig {Q Atom : Type*} [DecidableEq Q] [DecidableEq Atom] {r : ℕ} :
    DecidableEq (Config Q Atom r) := fun c d =>
  decidable_of_iff (c.state = d.state ∧ c.regs = d.regs)
    ⟨fun ⟨h₁, h₂⟩ => Config.ext h₁ h₂, fun h => h ▸ ⟨rfl, rfl⟩⟩

section ConfigLemmas

variable {Q : Type*} {r : ℕ}

theorem regs_smul_apply (π : Equiv.Perm ℕ) (c : Config Q ℕ r) (i : Fin r) :
    (π • c).regs i = (c.regs i).map π := rfl

theorem mem_atoms_iff {c : Config Q ℕ r} {a : ℕ} : a ∈ c.atoms ↔ ∃ i, c.regs i = some a := by
  simp [Config.atoms]

theorem atoms_smul (π : Equiv.Perm ℕ) (c : Config Q ℕ r) :
    (π • c).atoms = c.atoms.image π := by
  ext a
  simp only [mem_atoms_iff, regs_smul_apply, Finset.mem_image, Option.map_eq_some_iff]
  constructor
  · rintro ⟨i, b, hb, rfl⟩
    exact ⟨b, ⟨i, hb⟩, rfl⟩
  · rintro ⟨b, ⟨i, hb⟩, rfl⟩
    exact ⟨i, b, hb, rfl⟩

theorem smul_congr (π σ : Equiv.Perm ℕ) (c : Config Q ℕ r) (h : ∀ a ∈ c.atoms, π a = σ a) :
    π • c = σ • c := by
  refine Config.ext rfl (funext fun i => ?_)
  change (c.regs i).map π = (c.regs i).map σ
  cases hci : c.regs i with
  | none => rfl
  | some a => exact congrArg some (h a (mem_atoms_iff.mpr ⟨i, hci⟩))

theorem atoms_update_subset (c : Config Q ℕ r) (st : Option (Fin r)) (x : ℕ) (q : Q) :
    (⟨q, Config.update c.regs st x⟩ : Config Q ℕ r).atoms ⊆ insert x c.atoms := by
  intro a ha
  obtain ⟨i, hi⟩ := mem_atoms_iff.mp ha
  cases st with
  | none => exact Finset.mem_insert_of_mem (mem_atoms_iff.mpr ⟨i, hi⟩)
  | some j =>
    change Function.update c.regs j (some x) i = some a at hi
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self] at hi
      exact Finset.mem_insert.mpr (Or.inl (Option.some.inj hi).symm)
    · rw [Function.update_of_ne hij] at hi
      exact Finset.mem_insert_of_mem (mem_atoms_iff.mpr ⟨i, hi⟩)

/-- Configurations whose atoms lie in a fixed finite set form a finite set. -/
theorem finite_setOf_atoms_subset [Finite Q] (P : Finset ℕ) :
    {c : Config Q ℕ r | c.atoms ⊆ P}.Finite := by
  have hfin : ((Set.univ : Set Q) ×ˢ Set.univ.pi
      (fun _ : Fin r => (insert none (some '' (P : Set ℕ)) : Set (Option ℕ)))).Finite :=
    Set.finite_univ.prod (Set.Finite.pi fun _ => (P.finite_toSet.image _).insert none)
  refine (hfin.image fun x : Q × (Fin r → Option ℕ) => (⟨x.1, x.2⟩ : Config Q ℕ r)).subset ?_
  intro c hc
  refine ⟨(c.state, c.regs), ⟨Set.mem_univ _, fun i _ => ?_⟩, rfl⟩
  change c.regs i ∈ insert none (some '' (P : Set ℕ))
  cases hci : c.regs i with
  | none => exact Set.mem_insert _ _
  | some a =>
    exact Set.mem_insert_of_mem _ ⟨a, Finset.mem_coe.mpr (hc (mem_atoms_iff.mpr ⟨i, hci⟩)), rfl⟩

end ConfigLemmas

/-! ### Effective register automata -/

/-- A register automaton over the equality atoms `ℕ` given by finite data: finite sets of initial
and accepting control states and a finite list of transition rules. -/
structure FinRA (S Q : Type*) (r : ℕ) where
  /-- Initial control states. -/
  init : Finset Q
  /-- Accepting control states. -/
  accept : Finset Q
  /-- Transition rules. -/
  rules : List (TransitionRule Q S eqSig r)

namespace FinRA

variable {S Q : Type*} {r : ℕ}

/-- The register automaton over `eqStructure ℕ` described by a `FinRA`. -/
def toRA (A : FinRA S Q r) : RegisterAutomaton (eqStructure ℕ) S Q r where
  init := {q | q ∈ A.init}
  accept := {q | q ∈ A.accept}
  rules := {t | t ∈ A.rules}
  rules_finite := A.rules.finite_toSet

/-- The permutation `π` as an automorphism of the equality structure on `ℕ`. -/
def toAut (π : Equiv.Perm ℕ) : RelAut (eqStructure ℕ) :=
  (RelAut.eqAutEquivPerm ℕ).symm π

theorem toAut_smul_config (π : Equiv.Perm ℕ) (c : Config Q ℕ r) : toAut π • c = π • c := rfl

theorem step_smul_iff (A : FinRA S Q r) (π : Equiv.Perm ℕ) {c c' : Config Q ℕ r}
    {p : S × ℕ} : A.toRA.Step (π • c) (p.1, π p.2) (π • c') ↔ A.toRA.Step c p c' :=
  A.toRA.step_aut (toAut π)

/-- Nonemptiness of configuration languages is invariant under renaming of atoms. -/
theorem configLang_smul_nonempty_iff (A : FinRA S Q r) (π : Equiv.Perm ℕ) (c : Config Q ℕ r) :
    (A.toRA.configLang (π • c) : Set (List (S × ℕ))).Nonempty ↔
      (A.toRA.configLang c : Set (List (S × ℕ))).Nonempty := by
  rw [← toAut_smul_config, A.toRA.configLang_smul]
  exact Set.image_nonempty

variable [DecidableEq S] [DecidableEq Q]

/-- The computable finite set of successor configurations of `c` along the data letter `p`. -/
def next (A : FinRA S Q r) (c : Config Q ℕ r) (p : S × ℕ) : Finset (Config Q ℕ r) :=
  ((A.rules.filter fun t => decide (t.src = c.state ∧ t.label = p.1 ∧
      QFFormula.evalPartial (eqStructure ℕ) c.regs p.2 t.guard)).map
    fun t => (⟨t.dst, Config.update c.regs t.store p.2⟩ : Config Q ℕ r)).toFinset

theorem mem_next {A : FinRA S Q r} {c c' : Config Q ℕ r} {p : S × ℕ} :
    c' ∈ A.next c p ↔ A.toRA.Step c p c' := by
  simp only [next, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ⟨ht, hsrc, hlab, hguard⟩, rfl⟩
    exact ⟨t, ht, hsrc, hlab, rfl, hguard, rfl⟩
  · rintro ⟨t, ht, hsrc, hlab, hdst, hguard, hregs⟩
    exact ⟨t, ⟨ht, hsrc, hlab, hguard⟩, Config.ext hdst hregs.symm⟩

theorem smul_mem_next (A : FinRA S Q r) (π : Equiv.Perm ℕ) (c : Config Q ℕ r) (p : S × ℕ)
    (c' : Config Q ℕ r) (h : c' ∈ A.next c p) : π • c' ∈ A.next (π • c) (p.1, π p.2) :=
  mem_next.mpr ((A.step_smul_iff π).mpr (mem_next.mp h))

theorem mem_next_smul_iff (A : FinRA S Q r) (π : Equiv.Perm ℕ) (c c' : Config Q ℕ r)
    (p : S × ℕ) : π • c' ∈ A.next (π • c) (p.1, π p.2) ↔ c' ∈ A.next c p := by
  rw [mem_next, mem_next, step_smul_iff]

theorem atoms_subset_of_mem_next (A : FinRA S Q r) (c : Config Q ℕ r) (p : S × ℕ)
    (c' : Config Q ℕ r) (h : c' ∈ A.next c p) : c'.atoms ⊆ insert p.2 c.atoms := by
  obtain ⟨t, -, -, -, hdst, -, hregs⟩ := mem_next.mp h
  have hc' : c' = ⟨t.dst, Config.update c.regs t.store p.2⟩ := Config.ext hdst.symm hregs
  rw [hc']
  exact atoms_update_subset c t.store p.2 t.dst

/-- Configurations of a `FinRA` as an equivariant nominal transition system over `ℕ`-atoms. -/
def configSystem (A : FinRA S Q r) : NominalSystem S (Config Q ℕ r) where
  atoms := Config.atoms
  next := A.next
  atoms_smul := atoms_smul
  smul_congr := smul_congr
  smul_mem_next := A.smul_mem_next
  atoms_next_subset := A.atoms_subset_of_mem_next

theorem configSystem_reaches_iff (A : FinRA S Q r) {c c' : Config Q ℕ r} :
    A.configSystem.Reaches c c' ↔ ∃ w, A.toRA.Run c w c' := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], .nil _⟩
    | tail _ hstep ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨p, hp⟩ := hstep
      exact ⟨w ++ [p], hw.append (.cons (mem_next.mp hp) (.nil _))⟩
  · rintro ⟨w, hw⟩
    induction hw with
    | nil => exact Relation.ReflTransGen.refl
    | cons hs _ ih => exact Relation.ReflTransGen.head ⟨_, mem_next.mpr hs⟩ ih

variable [Fintype S] [Finite Q]

theorem configSystem_rreach_finite (A : FinRA S Q r) (c : Config Q ℕ r) :
    (Reach A.configSystem.rsucc c).Finite :=
  A.configSystem.rreach_finite (K := r) c.card_atoms_le (fun _ _ y _ => y.card_atoms_le)
    finite_setOf_atoms_subset

/-- Computable nonemptiness test for the configuration language of `c`: search the finite set of
configurations reachable from `c` through restricted successors for an accepting state. -/
def nonemptyB (A : FinRA S Q r) (c : Config Q ℕ r) : Bool :=
  decide (∃ y ∈ finClosure A.configSystem.rsucc c (A.configSystem_rreach_finite c),
    y.state ∈ A.accept)

/-- `nonemptyB` decides nonemptiness of configuration languages. -/
theorem nonemptyB_iff (A : FinRA S Q r) (c : Config Q ℕ r) :
    A.nonemptyB c = true ↔ (A.toRA.configLang c : Set (List (S × ℕ))).Nonempty := by
  rw [nonemptyB, decide_eq_true_eq,
    A.configSystem.exists_mem_finClosure_iff _ (fun y => y.state ∈ A.accept) (fun _ _ => Iff.rfl)]
  constructor
  · rintro ⟨y, hy, hacc⟩
    obtain ⟨w, hw⟩ := A.configSystem_reaches_iff.mp hy
    exact ⟨w, y, hw, hacc⟩
  · rintro ⟨w, y, hw, hacc⟩
    exact ⟨y, A.configSystem_reaches_iff.mpr ⟨w, hw⟩, hacc⟩

theorem nonemptyB_smul (A : FinRA S Q r) (π : Equiv.Perm ℕ) (c : Config Q ℕ r) :
    A.nonemptyB (π • c) = A.nonemptyB c := by
  rw [Bool.eq_iff_iff, nonemptyB_iff, nonemptyB_iff, configLang_smul_nonempty_iff]

end FinRA

end Cslib.Automata.Register.UniversalDecision
