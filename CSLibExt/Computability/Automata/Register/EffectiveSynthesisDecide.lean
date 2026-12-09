/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.EffectiveSynthesisExplore

/-!
# Decision procedures for equality-atom register automata

This module instantiates the pool exploration of `EffectiveSynthesisExplore` with register
automata over equality atoms, given by finite descriptions (`RADesc`), and obtains decision
procedures over the atoms `ℕ` for:

* nonemptiness of `L(A)`;
* nonemptiness of the intersection `L(A) ∩ L(B)` (synchronous product, `r₁ + r₂` registers);
* inclusion `L(A) ⊆ L(D)` of an NRA language in a DRA language, via the product of `A` with the
  totalization of `D` (the emptiness of `A ∩ Dᶜ`);
* determinism of a register automaton, using a small-model property of quantifier-free equality
  guards (`satisfiable_iff_fin`).

All procedures are ordinary computable functions; their correctness theorems state exact
equivalences with the semantic properties.

## Main definitions

* `Cslib.Automata.Register.EffectiveSynthesis.RADesc`: a finite description of a register
  automaton (lists of initial states, accepting states and rules), with `RADesc.toRA`.
* `raAtomTS`: an equality-atom register automaton as an atom transition system.
* `RADesc.toEffectiveTS`: its effective version, with computable successors and universes.
* `RADesc.nonemptyB`, `RADesc.interNonemptyB`, `RADesc.notSubsetB`: the Boolean deciders.

## Main results

* `QFFormula.satisfiable_iff_fin`: an equality guard over `r` registers is satisfiable over an
  infinite set of atoms iff it is satisfiable over `Fin (r + 1)`.
* `RADesc.nonemptyB_iff`, `RADesc.interNonemptyB_iff`, `RADesc.notSubsetB_iff`: correctness of
  the deciders.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Sections 2 and 9.
-/

@[expose] public section

namespace Cslib.Automata.Register.EffectiveSynthesis

open Cslib.Nominal

/-! ### Equality guards: decidability and small models -/

namespace QFFormula

open Cslib.Automata.Register.QFFormula

variable {Atom Atom' : Type*} {r : ℕ}

/-- Decidability of total evaluation of a quantifier-free equality guard. -/
def decEvalTotal [DecidableEq Atom] (reg : Fin r → Atom) (x : Atom) :
    (φ : Register.QFFormula eqSig r) → Decidable (evalTotal (eqStructure Atom) reg x φ)
  | .top => isTrue trivial
  | .bot => isFalse id
  | .eq u v => inferInstanceAs (Decidable (evalVar reg x u = evalVar reg x v))
  | .rel R _ => PEmpty.elim R
  | .neg φ =>
    have := decEvalTotal reg x φ
    inferInstanceAs (Decidable (¬evalTotal (eqStructure Atom) reg x φ))
  | .and φ ψ =>
    have := decEvalTotal reg x φ
    have := decEvalTotal reg x ψ
    inferInstanceAs (Decidable (evalTotal (eqStructure Atom) reg x φ ∧
      evalTotal (eqStructure Atom) reg x ψ))
  | .or φ ψ =>
    have := decEvalTotal reg x φ
    have := decEvalTotal reg x ψ
    inferInstanceAs (Decidable (evalTotal (eqStructure Atom) reg x φ ∨
      evalTotal (eqStructure Atom) reg x ψ))

instance [DecidableEq Atom] (reg : Fin r → Atom) (x : Atom) (φ : Register.QFFormula eqSig r) :
    Decidable (evalTotal (eqStructure Atom) reg x φ) :=
  decEvalTotal reg x φ

instance [DecidableEq Atom] (a : Fin r → Option Atom) (x : Atom)
    (φ : Register.QFFormula eqSig r) : Decidable (evalPartial (eqStructure Atom) a x φ) :=
  inferInstanceAs (Decidable ((∀ i ∈ φ.usedRegs, (a i).isSome) ∧ _))

/-- Equality guards are preserved and reflected by maps injective on the values involved. -/
theorem evalTotal_comp_of_injOn (f : Atom → Atom') {V : Set Atom} (hf : Set.InjOn f V)
    {reg : Fin r → Atom} {x : Atom} (hx : x ∈ V) (hreg : ∀ i, reg i ∈ V)
    (φ : Register.QFFormula eqSig r) :
    evalTotal (eqStructure Atom') (f ∘ reg) (f x) φ ↔ evalTotal (eqStructure Atom) reg x φ := by
  have hvar : ∀ u, evalVar (f ∘ reg) (f x) u = f (evalVar reg x u) := by
    intro u
    cases u <;> rfl
  have hmem : ∀ u, evalVar reg x u ∈ V := by
    intro u
    cases u with
    | none => exact hx
    | some i => exact hreg i
  induction φ with
  | top | bot => rfl
  | eq u v =>
    change evalVar (f ∘ reg) (f x) u = evalVar (f ∘ reg) (f x) v ↔
      evalVar reg x u = evalVar reg x v
    rw [hvar, hvar]
    exact hf.eq_iff (hmem u) (hmem v)
  | rel R _ => exact PEmpty.elim R
  | neg φ ih => exact not_congr ih
  | and φ ψ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or φ ψ ih₁ ih₂ => exact or_congr ih₁ ih₂

/-- **Small models for equality guards.** Over an infinite set of atoms, a quantifier-free
equality guard with `r` registers is satisfiable iff it is satisfiable over `Fin (r + 1)`. -/
theorem satisfiable_iff_fin [Infinite Atom] (φ : Register.QFFormula eqSig r) :
    Satisfiable (eqStructure Atom) φ ↔ Satisfiable (eqStructure (Fin (r + 1))) φ := by
  classical
  constructor
  · rintro ⟨reg, x, h⟩
    let V : Finset Atom := insert x (Finset.univ.image reg)
    have hcard : Fintype.card V ≤ Fintype.card (Fin (r + 1)) := by
      rw [Fintype.card_coe, Fintype.card_fin]
      calc V.card ≤ (Finset.univ.image reg).card + 1 := Finset.card_insert_le _ _
        _ ≤ (Finset.univ : Finset (Fin r)).card + 1 := Nat.add_le_add_right Finset.card_image_le _
        _ = r + 1 := by rw [Finset.card_univ, Fintype.card_fin]
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
    let f : Atom → Fin (r + 1) := fun a => if h : a ∈ V then g ⟨a, h⟩ else 0
    have hf : Set.InjOn f (V : Set Atom) := by
      intro a ha b hb hab
      simp only [f, Finset.mem_coe.mp ha, Finset.mem_coe.mp hb, dite_true] at hab
      exact congrArg Subtype.val (g.injective hab)
    refine ⟨f ∘ reg, f x, (evalTotal_comp_of_injOn f hf ?_ ?_ φ).mpr h⟩
    · exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
    · intro i
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_univ i)))
  · rintro ⟨reg, x, h⟩
    let e : Fin (r + 1) ↪ Atom := Fin.valEmbedding.trans (Infinite.natEmbedding Atom)
    exact ⟨e ∘ reg, e x, (evalTotal_comp_of_injOn e (e.injective.injOn (s := Set.univ))
      (Set.mem_univ _) (fun _ => Set.mem_univ _) φ).mpr h⟩

/-- Satisfiability of equality guards over an infinite set of atoms is decidable. -/
instance decSatisfiable [Infinite Atom] (φ : Register.QFFormula eqSig r) :
    Decidable (Satisfiable (eqStructure Atom) φ) :=
  have : Decidable (Satisfiable (eqStructure (Fin (r + 1))) φ) :=
    inferInstanceAs (Decidable (∃ (reg : Fin r → Fin (r + 1)) (x : Fin (r + 1)),
      evalTotal (eqStructure (Fin (r + 1))) reg x φ))
  decidable_of_iff _ (satisfiable_iff_fin φ).symm

end QFFormula

/-! ### Register automata as atom transition systems -/

namespace Config

variable {Q Atom : Type*} {r : ℕ}

instance [DecidableEq Q] [DecidableEq Atom] : DecidableEq (Config Q Atom r) := fun c d =>
  decidable_of_iff (c.state = d.state ∧ c.regs = d.regs) (Config.ext_iff).symm

theorem mem_atoms [DecidableEq Atom] {c : Config Q Atom r} {a : Atom} :
    a ∈ c.atoms ↔ ∃ i, c.regs i = some a := by
  simp [Config.atoms]

theorem atoms_smul_perm [DecidableEq Atom] (π : Equiv.Perm Atom) (c : Config Q Atom r) :
    (π • c).atoms = c.atoms.image π := by
  ext a
  simp only [mem_atoms, Finset.mem_image]
  constructor
  · rintro ⟨i, hi⟩
    change Option.map π (c.regs i) = some a at hi
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hi
    exact ⟨b, ⟨i, hb⟩, rfl⟩
  · rintro ⟨b, ⟨i, hi⟩, rfl⟩
    refine ⟨i, ?_⟩
    change Option.map π (c.regs i) = some (π b)
    rw [hi, Option.map_some]

theorem smul_eq_of_eqOn [DecidableEq Atom] (π σ : Equiv.Perm Atom) (c : Config Q Atom r)
    (h : ∀ a ∈ c.atoms, π a = σ a) : π • c = σ • c := by
  refine Config.ext rfl (funext fun i => ?_)
  change Option.map π (c.regs i) = Option.map σ (c.regs i)
  cases hci : c.regs i with
  | none => rfl
  | some a => exact congrArg some (h a (mem_atoms.mpr ⟨i, hci⟩))

theorem atoms_update_subset [DecidableEq Atom] (q : Q) (a : Fin r → Option Atom)
    (st : Option (Fin r)) (x : Atom) :
    (⟨q, Config.update a st x⟩ : Config Q Atom r).atoms ⊆ insert x (⟨q, a⟩ : Config Q Atom r).atoms
    := by
  intro b hb
  obtain ⟨i, hi⟩ := mem_atoms.mp hb
  cases st with
  | none =>
    exact Finset.mem_insert_of_mem (mem_atoms.mpr ⟨i, hi⟩)
  | some j =>
    by_cases hij : i = j
    · subst hij
      simp only [Config.update, Function.update_self, Option.some.injEq] at hi
      rw [hi]
      exact Finset.mem_insert_self _ _
    · simp only [Config.update, Function.update_of_ne hij] at hi
      exact Finset.mem_insert_of_mem (mem_atoms.mpr ⟨i, hi⟩)

end Config

section RATS

variable {Atom S Q : Type*} [DecidableEq Atom] {r : ℕ}

/-- An equality-atom register automaton as an atom transition system on its configurations. -/
def raAtomTS (A : RegisterAutomaton (eqStructure Atom) S Q r) : AtomTS Atom S (Config Q Atom r)
    where
  atoms := Config.atoms
  step := A.Step
  smul_eq_of_eqOn := Config.smul_eq_of_eqOn
  atoms_smul := Config.atoms_smul_perm
  step_smul π _ _ _ h := (A.step_aut ((RelAut.eqAutEquivPerm Atom).symm π)).mpr h
  atoms_step {c c' p} h := by
    obtain ⟨t, -, -, -, hdst, -, hregs⟩ := h
    have hc' : c' = ⟨t.dst, Config.update c.regs t.store p.2⟩ := Config.ext hdst.symm hregs
    rw [hc']
    exact Config.atoms_update_subset _ _ _ _

theorem run_raAtomTS_iff (A : RegisterAutomaton (eqStructure Atom) S Q r)
    {c c' : Config Q Atom r} {w : List (S × Atom)} : (raAtomTS A).Run c w c' ↔ A.Run c w c' := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil _
    | cons hs _ ih => exact .cons hs ih
  · intro h
    induction h with
    | nil => exact .nil _
    | cons hs _ ih => exact .cons hs ih

theorem card_atoms_raAtomTS_le (A : RegisterAutomaton (eqStructure Atom) S Q r)
    (c : Config Q Atom r) : ((raAtomTS A).atoms c).card ≤ r :=
  c.card_atoms_le

theorem functional_raAtomTS {A : RegisterAutomaton (eqStructure Atom) S Q r}
    (hdet : A.IsDeterministic) : (raAtomTS A).Functional := fun _ _ _ _ h₁ h₂ =>
  RegisterAutomaton.step_unique_of_isDeterministic hdet h₁ h₂

end RATS

/-! ### Finite descriptions of register automata -/

/-- A finite description of an equality-atom register automaton: lists of initial states,
accepting states and transition rules. -/
structure RADesc (S Q : Type*) (r : ℕ) where
  /-- Initial control states. -/
  init : List Q
  /-- Accepting control states. -/
  accept : List Q
  /-- Transition rules. -/
  rules : List (TransitionRule Q S eqSig r)

namespace RADesc

variable {S Q Q' : Type*} {r r' : ℕ}

/-- The register automaton over equality atoms `Atom` described by `D`. -/
def toRA (D : RADesc S Q r) (Atom : Type*) : RegisterAutomaton (eqStructure Atom) S Q r where
  init := {q | q ∈ D.init}
  accept := {q | q ∈ D.accept}
  rules := {t | t ∈ D.rules}
  rules_finite := D.rules.finite_toSet

variable [DecidableEq S] [DecidableEq Q] [DecidableEq Q']

section Effective

variable {Atom : Type*} [DecidableEq Atom]

/-- Computable successors of a configuration of `D` on a letter. -/
def succ (D : RADesc S Q r) (c : Config Q Atom r) (p : S × Atom) : Finset (Config Q Atom r) :=
  ((D.rules.filter fun t => decide (t.src = c.state ∧ t.label = p.1 ∧
      Register.QFFormula.evalPartial (eqStructure Atom) c.regs p.2 t.guard)).map
    fun t => (⟨t.dst, Config.update c.regs t.store p.2⟩ : Config Q Atom r)).toFinset

theorem mem_succ (D : RADesc S Q r) (c : Config Q Atom r) (p : S × Atom)
    (c' : Config Q Atom r) : c' ∈ D.succ c p ↔ (D.toRA Atom).Step c p c' := by
  simp only [succ, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
    RegisterAutomaton.Step, toRA, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ⟨ht, hsrc, hlab, hg⟩, rfl⟩
    exact ⟨t, ht, hsrc, hlab, rfl, hg, rfl⟩
  · rintro ⟨t, ht, hsrc, hlab, hdst, hg, hregs⟩
    exact ⟨t, ⟨ht, hsrc, hlab, hg⟩, Config.ext hdst hregs.symm⟩

variable [Fintype Q]

/-- The configurations of `D` whose register contents lie in `P`. -/
def univ (P : Finset Atom) : Finset (Config Q Atom r) :=
  ((Finset.univ : Finset Q) ×ˢ Fintype.piFinset (fun _ : Fin r => Finset.insertNone P)).image
    fun z => ⟨z.1, z.2⟩

theorem mem_univ (P : Finset Atom) (c : Config Q Atom r) :
    c ∈ (univ P : Finset (Config Q Atom r)) ↔ c.atoms ⊆ P := by
  simp only [univ, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
    Fintype.mem_piFinset, Finset.mem_insertNone]
  constructor
  · rintro ⟨⟨q, a⟩, ha, rfl⟩ b hb
    obtain ⟨i, hi⟩ := Config.mem_atoms.mp hb
    exact ha i b hi
  · intro h
    refine ⟨⟨c.state, c.regs⟩, fun i b hb => h (Config.mem_atoms.mpr ⟨i, hb⟩), rfl⟩

/-- The effective atom transition system of a register automaton description. -/
def toEffectiveTS (D : RADesc S Q r) : EffectiveTS Atom S (Config Q Atom r) where
  toAtomTS := raAtomTS (D.toRA Atom)
  succ := D.succ
  mem_succ := D.mem_succ
  univ := univ
  mem_univ := mem_univ

/-- The initial configurations of `D`. -/
def initConfigs (D : RADesc S Q r) : Finset (Config Q Atom r) :=
  (D.init.map Config.init).toFinset

omit [DecidableEq S] [Fintype Q] in
theorem mem_initConfigs {D : RADesc S Q r} {c : Config Q Atom r} :
    c ∈ (D.initConfigs : Finset (Config Q Atom r)) ↔ ∃ q ∈ D.init, Config.init q = c := by
  simp [initConfigs]

omit [DecidableEq Q] [Fintype Q] in
theorem atoms_init (q : Q) : (Config.init q : Config Q Atom r).atoms = ∅ := by
  ext a
  simp [Config.mem_atoms, Config.init]

/-- The language of `D` as reachability in its atom transition system. -/
theorem exists_mem_language_iff (D : RADesc S Q r) :
    (∃ w, w ∈ (D.toRA Atom).language) ↔
      ∃ c₀ ∈ (D.initConfigs : Finset (Config Q Atom r)), ∃ w c,
        (D.toEffectiveTS (Atom := Atom)).Run c₀ w c ∧ c.state ∈ D.accept := by
  simp only [RegisterAutomaton.mem_language_iff, mem_initConfigs]
  constructor
  · rintro ⟨w, q, hq, c, hr, hacc⟩
    exact ⟨Config.init q, ⟨q, hq, rfl⟩, w, c,
      (run_raAtomTS_iff (D.toRA Atom)).mpr hr, hacc⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, w, c, hr, hacc⟩
    exact ⟨w, q, hq, c, (run_raAtomTS_iff (D.toRA Atom)).mp hr, hacc⟩

end Effective

/-! ### Deciders over the atoms `ℕ` -/

variable [Fintype S] [Fintype Q] [Fintype Q']

/-- Decides nonemptiness of `L(D)` over the atoms `ℕ`. -/
def nonemptyB (D : RADesc S Q r) : Bool :=
  let R : Finset (Config Q ℕ r) :=
    (D.toEffectiveTS (Atom := ℕ)).reachPool (Finset.range (r + 1)) D.initConfigs
  decide (∃ c ∈ R, c.state ∈ D.accept)

theorem nonemptyB_iff (D : RADesc S Q r) :
    D.nonemptyB = true ↔ ∃ w, w ∈ (D.toRA ℕ).language := by
  rw [nonemptyB, decide_eq_true_eq, D.exists_mem_language_iff]
  refine ((D.toEffectiveTS (Atom := ℕ)).exists_accepting_run_iff (fun c => c.state ∈ D.accept)
    (fun _ _ => Iff.rfl) (k := r) (card_atoms_raAtomTS_le (D.toRA ℕ))
    (by rw [Finset.card_range]; omega) ?_).symm
  intro c hc
  obtain ⟨q, -, rfl⟩ := mem_initConfigs.mp hc
  change (Config.init q : Config Q ℕ r).atoms ⊆ _
  rw [atoms_init]
  exact Finset.empty_subset _

/-- The synchronous product of two effective atom transition systems. -/
def _root_.Cslib.Automata.Register.EffectiveSynthesis.EffectiveTS.prod {Atom X Y : Type*}
    [DecidableEq Atom] [MulAction (Equiv.Perm Atom) X] [MulAction (Equiv.Perm Atom) Y]
    (E₁ : EffectiveTS Atom S X) (E₂ : EffectiveTS Atom S Y) : EffectiveTS Atom S (X × Y) where
  toAtomTS := E₁.toAtomTS.prod E₂.toAtomTS
  succ z p := E₁.succ z.1 p ×ˢ E₂.succ z.2 p
  mem_succ z p z' := by
    rw [Finset.mem_product, E₁.mem_succ, E₂.mem_succ]
    rfl
  univ P := E₁.univ P ×ˢ E₂.univ P
  mem_univ P z := by
    rw [Finset.mem_product, E₁.mem_univ, E₂.mem_univ]
    exact Finset.union_subset_iff.symm

/-- The totalization of an effective atom transition system. -/
def _root_.Cslib.Automata.Register.EffectiveSynthesis.EffectiveTS.total {Atom X : Type*}
    [DecidableEq Atom] [MulAction (Equiv.Perm Atom) X] [DecidableEq X]
    (E : EffectiveTS Atom S X) : EffectiveTS Atom S (Option X) where
  toAtomTS := E.toAtomTS.total
  succ
    | some x, p => if E.succ x p = ∅ then {none} else (E.succ x p).image some
    | none, _ => {none}
  mem_succ o p o' := by
    cases o with
    | none =>
      cases o' with
      | none => exact iff_of_true (Finset.mem_singleton_self _) trivial
      | some y => exact iff_of_false (by simp) id
    | some x =>
      by_cases he : E.succ x p = ∅
      · simp only [he, ↓reduceIte, Finset.mem_singleton]
        cases o' with
        | none =>
          refine ⟨fun _ y hy => ?_, fun _ => rfl⟩
          have := (E.mem_succ x p y).mpr hy
          rw [he] at this
          exact absurd this (Finset.notMem_empty _)
        | some y =>
          simp only [reduceCtorEq, false_iff]
          intro hy
          have := (E.mem_succ x p y).mpr hy
          rw [he] at this
          exact absurd this (Finset.notMem_empty _)
      · simp only [he, ↓reduceIte, Finset.mem_image]
        obtain ⟨y₀, hy₀⟩ := Finset.nonempty_iff_ne_empty.mpr he
        cases o' with
        | none =>
          simp only [reduceCtorEq, and_false, exists_false, false_iff]
          intro h
          exact h y₀ ((E.mem_succ x p y₀).mp hy₀)
        | some y =>
          simp only [Option.some.injEq, exists_eq_right, E.mem_succ]
          rfl
  univ P := Finset.insertNone (E.univ P)
  mem_univ P o := by
    cases o with
    | none => simp only [Finset.mem_insertNone]; exact ⟨fun _ => Finset.empty_subset _,
        fun _ _ h => (Option.not_mem_none _ h).elim⟩
    | some x =>
      simp only [Finset.mem_insertNone, Option.mem_def, Option.some.injEq, forall_eq',
        E.mem_univ]
      rfl

/-- Decides nonemptiness of `L(A) ∩ L(B)` over the atoms `ℕ`. -/
def interNonemptyB (A : RADesc S Q r) (B : RADesc S Q' r') : Bool :=
  decide (∃ z ∈ ((A.toEffectiveTS (Atom := ℕ)).prod (B.toEffectiveTS (Atom := ℕ))).reachPool
      (Finset.range (r + r' + 1))
      (A.initConfigs (Atom := ℕ) ×ˢ B.initConfigs (Atom := ℕ)),
    z.1.state ∈ A.accept ∧ z.2.state ∈ B.accept)

theorem interNonemptyB_iff (A : RADesc S Q r) (B : RADesc S Q' r') :
    A.interNonemptyB B = true ↔ ∃ w, w ∈ (A.toRA ℕ).language ∧ w ∈ (B.toRA ℕ).language := by
  rw [interNonemptyB, decide_eq_true_eq]
  let E := (A.toEffectiveTS (Atom := ℕ)).prod (B.toEffectiveTS (Atom := ℕ))
  have hk : ∀ z, (E.atoms z).card ≤ r + r' :=
    AtomTS.card_atoms_prod_le _ _ (card_atoms_raAtomTS_le (A.toRA ℕ))
      (card_atoms_raAtomTS_le (B.toRA ℕ))
  have hinit : ∀ z ∈ A.initConfigs ×ˢ B.initConfigs, E.atoms z ⊆ Finset.range (r + r' + 1) := by
    intro z hz
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hz
    obtain ⟨q₁, -, hq₁⟩ := mem_initConfigs.mp h₁
    obtain ⟨q₂, -, hq₂⟩ := mem_initConfigs.mp h₂
    change z.1.atoms ∪ z.2.atoms ⊆ _
    rw [← hq₁, ← hq₂, atoms_init, atoms_init, Finset.empty_union]
    exact Finset.empty_subset _
  rw [← E.exists_accepting_run_iff (fun z => z.1.state ∈ A.accept ∧ z.2.state ∈ B.accept)
    (fun _ _ => Iff.rfl) hk (by rw [Finset.card_range]; omega) hinit]
  simp only [RegisterAutomaton.mem_language_iff]
  constructor
  · rintro ⟨z₀, hz₀, w, z, hr, hacc₁, hacc₂⟩
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hz₀
    obtain ⟨q₁, hq₁, hz₁⟩ := mem_initConfigs.mp h₁
    obtain ⟨q₂, hq₂, hz₂⟩ := mem_initConfigs.mp h₂
    obtain ⟨hr₁, hr₂⟩ := (AtomTS.run_prod_iff _ _).mp hr
    rw [← hz₁] at hr₁
    rw [← hz₂] at hr₂
    exact ⟨w, ⟨q₁, hq₁, z.1, (run_raAtomTS_iff (A.toRA ℕ)).mp hr₁, hacc₁⟩,
      ⟨q₂, hq₂, z.2, (run_raAtomTS_iff (B.toRA ℕ)).mp hr₂, hacc₂⟩⟩
  · rintro ⟨w, ⟨q₁, hq₁, c₁, hr₁, hacc₁⟩, ⟨q₂, hq₂, c₂, hr₂, hacc₂⟩⟩
    refine ⟨(Config.init q₁, Config.init q₂), Finset.mem_product.mpr
      ⟨mem_initConfigs.mpr ⟨q₁, hq₁, rfl⟩, mem_initConfigs.mpr ⟨q₂, hq₂, rfl⟩⟩, w, (c₁, c₂),
      (AtomTS.run_prod_iff _ _).mpr ⟨(run_raAtomTS_iff (A.toRA ℕ)).mpr hr₁,
        (run_raAtomTS_iff (B.toRA ℕ)).mpr hr₂⟩, hacc₁, hacc₂⟩

/-- Acceptance in the product of `A` with the totalization of `D`: `A` accepts and `D` has
blocked or is in a non-accepting state. -/
def diffAccept (A : RADesc S Q r) (D : RADesc S Q' r') :
    Config Q ℕ r × Option (Config Q' ℕ r') → Prop
  | (c, none) => c.state ∈ A.accept
  | (c, some d) => c.state ∈ A.accept ∧ d.state ∉ D.accept

instance (A : RADesc S Q r) (D : RADesc S Q' r') : DecidablePred (diffAccept A D) := fun z =>
  match z with
  | (_, none) => inferInstanceAs (Decidable (_ ∈ A.accept))
  | (_, some _) => inferInstanceAs (Decidable (_ ∧ _))

/-- Decides, over the atoms `ℕ`, whether some word of `L(A)` is not accepted by `D`. The answer
is correct when `D` is deterministic (`notSubsetB_iff`). -/
def notSubsetB (A : RADesc S Q r) (D : RADesc S Q' r') : Bool :=
  decide (∃ z ∈ ((A.toEffectiveTS (Atom := ℕ)).prod (D.toEffectiveTS (Atom := ℕ)).total).reachPool
      (Finset.range (r + r' + 1))
      (A.initConfigs (Atom := ℕ) ×ˢ (D.initConfigs (Atom := ℕ)).image some),
    diffAccept A D z)

theorem notSubsetB_iff (A : RADesc S Q r) (D : RADesc S Q' r')
    (hdet : (D.toRA ℕ).IsDeterministic) :
    A.notSubsetB D = true ↔ ∃ w, w ∈ (A.toRA ℕ).language ∧ w ∉ (D.toRA ℕ).language := by
  rw [notSubsetB, decide_eq_true_eq]
  let E := (A.toEffectiveTS (Atom := ℕ)).prod (D.toEffectiveTS (Atom := ℕ)).total
  have hk : ∀ z, (E.atoms z).card ≤ r + r' :=
    AtomTS.card_atoms_prod_le _ _ (card_atoms_raAtomTS_le (A.toRA ℕ))
      (AtomTS.card_atoms_total_le _ (card_atoms_raAtomTS_le (D.toRA ℕ)))
  have hinit : ∀ z ∈ A.initConfigs ×ˢ D.initConfigs.image some,
      E.atoms z ⊆ Finset.range (r + r' + 1) := by
    intro z hz
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hz
    obtain ⟨q₁, -, hq₁⟩ := mem_initConfigs.mp h₁
    obtain ⟨d, hd, hz₂⟩ := Finset.mem_image.mp h₂
    obtain ⟨q₂, -, hq₂⟩ := mem_initConfigs.mp hd
    change z.1.atoms ∪ (D.toEffectiveTS (Atom := ℕ)).total.atoms z.2 ⊆ _
    rw [← hq₁, ← hz₂, ← hq₂]
    change (Config.init q₁ : Config Q ℕ r).atoms ∪ (Config.init q₂ : Config Q' ℕ r').atoms ⊆ _
    rw [atoms_init, atoms_init, Finset.empty_union]
    exact Finset.empty_subset _
  have hacc : ∀ (π : Equiv.Perm ℕ) z, diffAccept A D (π • z) ↔ diffAccept A D z := by
    rintro π ⟨c, _ | d⟩ <;> exact Iff.rfl
  rw [← E.exists_accepting_run_iff (diffAccept A D) hacc hk
    (by rw [Finset.card_range]; omega) hinit]
  have hfun := functional_raAtomTS hdet
  obtain ⟨q₀, hq₀, huniq⟩ := hdet.1
  have huniq' : ∀ q ∈ D.init, q = q₀ := fun q hq => huniq q hq
  simp only [RegisterAutomaton.mem_language_iff, not_exists, not_and]
  constructor
  · rintro ⟨z₀, hz₀, w, ⟨c, o⟩, hr, hz⟩
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hz₀
    obtain ⟨q₁, hq₁, hz₁⟩ := mem_initConfigs.mp h₁
    obtain ⟨d₀, hd₀, hz₂⟩ := Finset.mem_image.mp h₂
    obtain ⟨q₂, hq₂, hd₀'⟩ := mem_initConfigs.mp hd₀
    obtain ⟨hr₁, hr₂⟩ := (AtomTS.run_prod_iff _ _).mp hr
    rw [← hz₁] at hr₁
    rw [← hz₂, ← hd₀', huniq' q₂ hq₂] at hr₂
    have hr₁' := (run_raAtomTS_iff (A.toRA ℕ)).mp hr₁
    refine ⟨w, ⟨q₁, hq₁, c, hr₁', ?_⟩, ?_⟩
    · cases o <;> simp only [diffAccept] at hz
      · exact hz
      · exact hz.1
    · intro q hq d hd hdacc
      rw [huniq q hq] at hd
      have hd' := (run_raAtomTS_iff (D.toRA ℕ)).mpr hd
      rcases (AtomTS.run_total_some_iff _ hfun).mp hr₂ with ⟨d', rfl, hr'⟩ | ⟨rfl, hno⟩
      · have hdd : d' = d := (D.toRA ℕ).reachable_subsingleton_of_isDeterministic hdet w
          ⟨q₀, hq₀, (run_raAtomTS_iff (D.toRA ℕ)).mp hr'⟩ ⟨q₀, hq₀, hd⟩
        subst hdd
        exact hz.2 hdacc
      · exact hno d hd'
  · classical
    rintro ⟨w, ⟨q₁, hq₁, c, hr₁, hacc₁⟩, hnot⟩
    let o : Option (Config Q' ℕ r') :=
      if h : ∃ d, (D.toRA ℕ).Run (Config.init q₀) w d then some h.choose else none
    have hr₂ : (D.toEffectiveTS (Atom := ℕ)).total.Run (some (Config.init q₀)) w o := by
      change (raAtomTS (D.toRA ℕ)).total.Run (some (Config.init q₀)) w o
      rw [AtomTS.run_total_some_iff _ hfun]
      by_cases h : ∃ d, (D.toRA ℕ).Run (Config.init q₀) w d
      · refine Or.inl ⟨h.choose, ?_, (run_raAtomTS_iff (D.toRA ℕ)).mpr h.choose_spec⟩
        simp only [o, h, dite_true]
      · refine Or.inr ⟨?_, fun d hd => h ⟨d, (run_raAtomTS_iff (D.toRA ℕ)).mp hd⟩⟩
        simp only [o, h, dite_false]
    refine ⟨(Config.init q₁, some (Config.init q₀)), Finset.mem_product.mpr
      ⟨mem_initConfigs.mpr ⟨q₁, hq₁, rfl⟩, Finset.mem_image.mpr
        ⟨Config.init q₀, mem_initConfigs.mpr ⟨q₀, hq₀, rfl⟩, rfl⟩⟩, w, (c, o),
      (AtomTS.run_prod_iff _ _).mpr ⟨(run_raAtomTS_iff (A.toRA ℕ)).mpr hr₁, hr₂⟩, ?_⟩
    by_cases h : ∃ d, (D.toRA ℕ).Run (Config.init q₀) w d
    · have ho : o = some h.choose := by simp only [o, h, dite_true]
      rw [ho]
      exact ⟨hacc₁, fun hd => hnot q₀ hq₀ _ h.choose_spec hd⟩
    · have ho : o = none := by simp only [o, h, dite_false]
      rw [ho]
      exact hacc₁

/-- Determinism of the automaton described by `D` over the atoms `ℕ` is decidable. -/
instance decIsDeterministic (D : RADesc S Q r) : Decidable (D.toRA ℕ).IsDeterministic :=
  decidable_of_iff ((∃ q ∈ D.init, ∀ q' ∈ D.init, q' = q) ∧
      ∀ t₁ ∈ D.rules, ∀ t₂ ∈ D.rules, t₁.src = t₂.src → t₁.label = t₂.label →
        Register.QFFormula.Satisfiable (eqStructure ℕ) (.and t₁.guard t₂.guard) →
        t₁.store = t₂.store ∧ t₁.dst = t₂.dst) (by
    simp only [RegisterAutomaton.IsDeterministic, toRA, Set.mem_ofPred_eq]
    refine and_congr ?_ Iff.rfl
    constructor
    · rintro ⟨q, hq, h⟩
      exact ⟨q, hq, h⟩
    · rintro ⟨q, hq, h⟩
      exact ⟨q, hq, h⟩)

end RADesc

end Cslib.Automata.Register.EffectiveSynthesis
