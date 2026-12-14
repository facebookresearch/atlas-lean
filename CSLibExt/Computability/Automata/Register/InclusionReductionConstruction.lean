/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.InclusionReductionBasic

/-!
# The reduction of language containment of register automata to universality: construction

Klin, Lasota, and Toruńczyk (FoSSaCS 2021, §7) derive Theorem 4 (decidability of language
containment and equality for unambiguous register automata) from decidability of universality,
citing the reduction of containment and equality to universality of Clemente and Barloy
(*Bidimensional linear recursive sequences and universality of unambiguous register automata*,
Lemma 8). This module defines a concrete, computable reduction of this kind on finite descriptions
and characterizes its steps; its correctness is proved in
`CSLibExt.Computability.Automata.Register.InclusionReduction`. The construction is self-contained
and is not claimed to be the one of that lemma.

Given a register automaton `A` (arbitrary, possibly ambiguous) and a register automaton `B`, the
automaton `reduce A B` reads *codes*: an `A`-run is written in the input labels (each letter of the
underlying word carries the index of the `A`-rule used), and each underlying letter is sent twice,
first with label `some k` (the `A`-rule index) and then with label `none` (a copy marker). The copy
lets the automaton write the atom into an `A`-register in the first step and into a `B`-register in
the second, since every transition stores the input atom into at most one register.

`reduce A B` is the disjoint union of two components:

* a *deterministic* component that accepts exactly the words that are **not** codes of an accepting
  `A`-run (wrong format, a copy letter with a different atom, a rule that cannot fire, or a
  non-accepting last state); it tracks which `A`-registers are defined, so that a guard failing on
  an undefined register is recognized;
* a component that simulates the annotated `A`-run deterministically and `B` nondeterministically,
  accepting the codes of accepting `A`-runs whose underlying word `B` accepts.

## Main definitions

* `InclusionReduction.RedState`: control states of the reduction, with a `Fintype` instance.
* `InclusionReduction.rulesFrom`: the rules of the reduction with a given source state and label.
* `InclusionReduction.reduce`: the reduction, a computable function on `ListDesc`s.

## Main results

* `InclusionReduction.step_iff`: the steps of `reduce A B` are those of `rulesFrom`.
* `InclusionReduction.step_bad_fresh_ok`, `InclusionReduction.step_goodp_none` and their
  companions: the steps from each kind of control state.

## Implementation notes

The reduction is not polynomial (the cited lemma states a polynomial one): the deterministic
component records the set of defined `A`-registers, so its number of rules grows like `2 ^ rA`.
The simulating component reads an annotated letter only in `B`-states that have an outgoing
`B`-rule (`bStates`); in other states `B` accepts no nonempty word anyway.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Section 7 (Theorem 4).
* L. Clemente and C. Barloy, *Bidimensional linear recursive sequences and universality of
  unambiguous register automata*, Lemma 8.
-/

@[expose] public section

namespace Cslib.Automata.Register

namespace InclusionReduction

/-! ### Enumerations -/

/-- All Boolean vectors of length `r`. -/
def allVecs : (r : ℕ) → List (Fin r → Bool)
  | 0 => [Fin.elim0]
  | r + 1 => (allVecs r).flatMap fun f => [(Fin.cons false f : Fin (r + 1) → Bool), Fin.cons true f]

theorem mem_allVecs : ∀ {r : ℕ} (f : Fin r → Bool), f ∈ allVecs r
  | 0, f => by
    simp only [allVecs, List.mem_singleton]
    funext i
    exact i.elim0
  | r + 1, f => by
    simp only [allVecs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨Fin.tail f, mem_allVecs _, ?_⟩
    cases h : f 0
    · left
      rw [← h, Fin.cons_self_tail]
    · right
      rw [← h, Fin.cons_self_tail]

/-- All values of `Option (Fin n)`. -/
def allLabels (n : ℕ) : List (Option (Fin n)) :=
  none :: (List.finRange n).map some

theorem mem_allLabels {n : ℕ} (l : Option (Fin n)) : l ∈ allLabels n := by
  cases l <;> simp [allLabels]

/-! ### Registers of the reduction -/

/-- `A`-registers occupy the first `rA` registers of the reduction. -/
def embA {rA : ℕ} (rB : ℕ) (i : Fin rA) : Fin (rA + rB + 1) := ⟨i, by omega⟩

/-- `B`-registers occupy the next `rB` registers of the reduction. -/
def embB (rA : ℕ) {rB : ℕ} (j : Fin rB) : Fin (rA + rB + 1) := ⟨rA + j, by omega⟩

/-- An extra register holding the current atom when the `A`-rule stores nothing. -/
def zReg (rA rB : ℕ) : Fin (rA + rB + 1) := ⟨rA + rB, by omega⟩

variable {Atom : Type*} {rA rB : ℕ}

theorem embA_injective : Function.Injective (embA (rA := rA) rB) := by
  intro i j h
  exact Fin.ext (by simpa [embA] using congrArg Fin.val h)

theorem embB_injective : Function.Injective (embB rA (rB := rB)) := by
  intro i j h
  exact Fin.ext (by simpa [embB] using congrArg Fin.val h)

theorem embA_ne_embB (i : Fin rA) (j : Fin rB) : embA rB i ≠ embB rA j := by
  intro h
  have := congrArg Fin.val h
  simp [embA, embB] at this
  omega

theorem embA_ne_zReg (i : Fin rA) : embA rB i ≠ zReg rA rB := by
  intro h
  have := congrArg Fin.val h
  simp [embA, zReg] at this
  omega

theorem embB_ne_zReg (j : Fin rB) : embB rA j ≠ zReg rA rB := by
  intro h
  have := congrArg Fin.val h
  simp [embB, zReg] at this
  omega

/-- The `A`-registers of a valuation of the reduction. -/
def aPart (rB : ℕ) (R : Fin (rA + rB + 1) → Option Atom) : Fin rA → Option Atom :=
  fun i => R (embA rB i)

/-- The `B`-registers of a valuation of the reduction. -/
def bPart (rA : ℕ) (R : Fin (rA + rB + 1) → Option Atom) : Fin rB → Option Atom :=
  fun j => R (embB rA j)

theorem regs_ext {R₁ R₂ : Fin (rA + rB + 1) → Option Atom} (ha : aPart rB R₁ = aPart rB R₂)
    (hb : bPart rA R₁ = bPart rA R₂) (hz : R₁ (zReg rA rB) = R₂ (zReg rA rB)) : R₁ = R₂ := by
  funext i
  rcases Nat.lt_or_ge i.1 rA with h | h
  · have e : embA rB ⟨i.1, h⟩ = i := Fin.ext rfl
    simpa [aPart, e] using congrFun ha ⟨i.1, h⟩
  · rcases Nat.lt_or_ge i.1 (rA + rB) with h' | h'
    · have e : embB rA ⟨i.1 - rA, by omega⟩ = i := Fin.ext (by simp [embB]; omega)
      simpa [bPart, e] using congrFun hb ⟨i.1 - rA, by omega⟩
    · have e : zReg rA rB = i := Fin.ext (by simp [zReg]; omega)
      rwa [← e]

theorem aPart_update_embB (R : Fin (rA + rB + 1) → Option Atom) (st : Option (Fin rB))
    (x : Atom) : aPart rB (Config.update R (st.map (embB rA)) x) = aPart rB R := by
  cases st with
  | none => rfl
  | some j =>
    funext i
    simp [aPart, Config.update, Function.update_of_ne (embA_ne_embB i j)]

theorem bPart_update_embB (R : Fin (rA + rB + 1) → Option Atom) (st : Option (Fin rB))
    (x : Atom) :
    bPart rA (Config.update R (st.map (embB rA)) x) = Config.update (bPart rA R) st x := by
  cases st with
  | none => rfl
  | some j =>
    funext i
    simp only [bPart, Config.update, Option.map_some]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [Function.update_of_ne (fun h => hij (embB_injective h)), Function.update_of_ne hij]
      rfl

theorem zReg_update_embB (R : Fin (rA + rB + 1) → Option Atom) (st : Option (Fin rB))
    (x : Atom) : Config.update R (st.map (embB rA)) x (zReg rA rB) = R (zReg rA rB) := by
  cases st with
  | none => rfl
  | some j => simp [Config.update, Function.update_of_ne (embB_ne_zReg j).symm]

/-! ### The data of the reduction -/

variable {Sig : ℕ → Type*} {S QA QB : Type*}

/-- The `k`-th rule of `A`. -/
def ruleA (A : ListDesc Sig S QA rA) (k : Fin A.rules.length) : TransitionRule QA S Sig rA :=
  A.rules[k]

/-- The register of the reduction that holds the current atom after the first copy of a letter
annotated with the `A`-rule `t`. -/
def copyReg (rB : ℕ) (t : TransitionRule QA S Sig rA) : Fin (rA + rB + 1) :=
  match t.store with
  | some i => embA rB i
  | none => zReg rA rB

theorem aPart_update_copyReg (R : Fin (rA + rB + 1) → Option Atom)
    (t : TransitionRule QA S Sig rA) (x : Atom) :
    aPart rB (Config.update R (some (copyReg rB t)) x) = Config.update (aPart rB R) t.store x := by
  unfold copyReg
  cases t.store with
  | none =>
    funext i
    simp [aPart, Config.update, Function.update_of_ne (embA_ne_zReg i)]
  | some j =>
    funext i
    simp only [aPart, Config.update]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [Function.update_of_ne (fun h => hij (embA_injective h)), Function.update_of_ne hij]
      rfl

theorem bPart_update_copyReg (R : Fin (rA + rB + 1) → Option Atom)
    (t : TransitionRule QA S Sig rA) (x : Atom) :
    bPart rA (Config.update R (some (copyReg rB t)) x) = bPart rA R := by
  unfold copyReg
  cases t.store with
  | none =>
    funext j
    simp [bPart, Config.update, Function.update_of_ne (embB_ne_zReg j)]
  | some i =>
    funext j
    simp [bPart, Config.update, Function.update_of_ne (embA_ne_embB i j).symm]

@[simp]
theorem update_copyReg_self (R : Fin (rA + rB + 1) → Option Atom)
    (t : TransitionRule QA S Sig rA) (x : Atom) :
    Config.update R (some (copyReg rB t)) x (copyReg rB t) = some x := by
  simp [Config.update]

/-- The register compared with a copy letter, given the last annotated `A`-rule. -/
def crOf (A : ListDesc Sig S QA rA) (rB : ℕ) :
    Option (Fin A.rules.length) → Fin (rA + rB + 1)
  | some k => copyReg rB (ruleA A k)
  | none => zReg rA rB

/-- `StartOK A last q`: `q` is the `A`-state reached after the annotated prefix ending with rule
`last` (an initial state if the prefix is empty). -/
def StartOK (A : ListDesc Sig S QA rA) : Option (Fin A.rules.length) → QA → Prop
  | none, q => q ∈ A.init
  | some k, q => q = (ruleA A k).dst

instance [DecidableEq QA] (A : ListDesc Sig S QA rA) (last : Option (Fin A.rules.length))
    (q : QA) : Decidable (StartOK A last q) := by
  cases last <;> unfold StartOK <;> infer_instance

/-- The source of rule `k` is initial if `last = none`, and equals the destination of the preceding
rule if `last = some j`. This tests only the control states, not the guard. -/
def SrcOK (A : ListDesc Sig S QA rA) (last : Option (Fin A.rules.length))
    (k : Fin A.rules.length) : Prop :=
  StartOK A last (ruleA A k).src

instance [DecidableEq QA] (A : ListDesc Sig S QA rA) (last : Option (Fin A.rules.length))
    (k : Fin A.rules.length) : Decidable (SrcOK A last k) := by
  unfold SrcOK
  infer_instance

/-- The annotated prefix ending with `last` ends in an accepting `A`-state. -/
def AccOK (A : ListDesc Sig S QA rA) : Option (Fin A.rules.length) → Prop
  | none => ∃ q ∈ A.init, q ∈ A.accept
  | some k => (ruleA A k).dst ∈ A.accept

instance [DecidableEq QA] (A : ListDesc Sig S QA rA) (last : Option (Fin A.rules.length)) :
    Decidable (AccOK A last) := by
  cases last <;> unfold AccOK <;> infer_instance

theorem accOK_iff (A : ListDesc Sig S QA rA) (last : Option (Fin A.rules.length)) :
    AccOK A last ↔ ∃ q, StartOK A last q ∧ q ∈ A.accept := by
  cases last with
  | none => simp [AccOK, StartOK]
  | some k => simp [AccOK, StartOK]

/-- The registers marked as defined by a Boolean vector. -/
def dset {rA : ℕ} (d : Fin rA → Bool) : Finset (Fin rA) :=
  Finset.univ.filter fun i => d i = true

/-- Update the defined-register vector after storing into `st`. -/
def updDef {rA : ℕ} (d : Fin rA → Bool) : Option (Fin rA) → Fin rA → Bool
  | none => d
  | some i => Function.update d i true

/-- Control states of the reduction: an accepting sink, states of the deterministic component
(`bad`), and states of the simulating component (`good`). `last` is the last annotated `A`-rule,
`pend` records that a copy letter is expected, `defd` records the defined `A`-registers and `qb` is
the current `B`-state. -/
inductive RedState (n rA : ℕ) (QB : Type*) where
  | sink
  | bad (last : Option (Fin n)) (defd : Fin rA → Bool) (pend : Bool)
  | good (last : Option (Fin n)) (pend : Bool) (qb : QB)
  deriving DecidableEq

/-- The control states of the reduction as a sum type. -/
def RedState.equivSum (n rA : ℕ) (QB : Type*) :
    RedState n rA QB ≃ Unit ⊕ (Option (Fin n) × (Fin rA → Bool) × Bool) ⊕
      (Option (Fin n) × Bool × QB) where
  toFun
    | .sink => .inl ()
    | .bad l d p => .inr (.inl (l, d, p))
    | .good l p qb => .inr (.inr (l, p, qb))
  invFun
    | .inl () => .sink
    | .inr (.inl (l, d, p)) => .bad l d p
    | .inr (.inr (l, p, qb)) => .good l p qb
  left_inv σ := by cases σ <;> rfl
  right_inv x := by rcases x with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rfl

instance (n rA : ℕ) (QB : Type*) [Fintype QB] : Fintype (RedState n rA QB) :=
  Fintype.ofEquiv _ (RedState.equivSum n rA QB).symm

/-- A transition rule on control states `RedState A.rules.length rA QB`, with a rule index or a copy
marker as label, signature `Sig` and `rA + rB + 1` registers. -/
abbrev CRule (A : ListDesc Sig S QA rA) (_B : ListDesc Sig S QB rB) :=
  TransitionRule (RedState A.rules.length rA QB) (Option (Fin A.rules.length)) Sig (rA + rB + 1)

variable [DecidableEq S] [DecidableEq QA] [DecidableEq QB]

/-- The rules of the reduction with a given source state and label. -/
def rulesFrom (A : ListDesc Sig S QA rA) (B : ListDesc Sig S QB rB) :
    RedState A.rules.length rA QB → Option (Fin A.rules.length) → List (CRule A B)
  | .sink, l => [⟨.sink, l, .top, none, .sink⟩]
  | .bad last d false, some k =>
    if SrcOK A last k ∧ (ruleA A k).guard.usedRegs ⊆ dset d then
      [⟨.bad last d false, some k, (ruleA A k).guard.renameRegs (embA rB),
          some (copyReg rB (ruleA A k)), .bad (some k) (updDef d (ruleA A k).store) true⟩,
        ⟨.bad last d false, some k, .neg ((ruleA A k).guard.renameRegs (embA rB)), none, .sink⟩]
    else [⟨.bad last d false, some k, .top, none, .sink⟩]
  | .bad last d false, none => [⟨.bad last d false, none, .top, none, .sink⟩]
  | .bad last d true, some k => [⟨.bad last d true, some k, .top, none, .sink⟩]
  | .bad last d true, none =>
    [⟨.bad last d true, none, .eq none (some (crOf A rB last)), none, .bad last d false⟩,
      ⟨.bad last d true, none, .neg (.eq none (some (crOf A rB last))), none, .sink⟩]
  | .good last false qb, some k =>
    if SrcOK A last k then
      [⟨.good last false qb, some k, (ruleA A k).guard.renameRegs (embA rB),
        some (copyReg rB (ruleA A k)), .good (some k) true qb⟩]
    else []
  | .good _ false _, none => []
  | .good _ true _, some _ => []
  | .good none true _, none => []
  | .good (some k) true qb, none =>
    (B.rules.filter fun b => decide (b.src = qb ∧ b.label = (ruleA A k).label)).map fun b =>
      ⟨.good (some k) true qb, none,
        .and (.eq none (some (copyReg rB (ruleA A k)))) (b.guard.renameRegs (embB rA)),
        b.store.map (embB rA), .good (some k) false b.dst⟩

/-- `B`-states from which a `B`-rule starts; the simulating component reads a fresh letter only
in these. -/
def bStates (B : ListDesc Sig S QB rB) : List QB :=
  B.rules.map (·.src)

/-- Source states for which rules are generated. -/
def allSrc (A : ListDesc Sig S QA rA) (B : ListDesc Sig S QB rB) :
    List (RedState A.rules.length rA QB) :=
  .sink :: ((allLabels A.rules.length).flatMap fun l =>
      (allVecs rA).flatMap fun d => [.bad l d false, .bad l d true]) ++
    ((allLabels A.rules.length).flatMap fun l =>
      (bStates B).flatMap fun qb => [.good l false qb, .good l true qb])

/-- Accepting states of the sink and of the deterministic component. -/
def acceptBad (A : ListDesc Sig S QA rA) (_B : ListDesc Sig S QB rB) :
    List (RedState A.rules.length rA QB) :=
  .sink :: ((allLabels A.rules.length).flatMap fun l =>
      (allVecs rA).flatMap fun d =>
        .bad l d true :: (if AccOK A l then [] else [.bad l d false]))

/-- **A register automaton on annotated letters and their copies.** Take the disjoint union of the
component checking for an invalid accepting-run code of `A` and the component simulating an
annotated run of `A` alongside `B`. The initial states are the ready checker with no defined
registers and the ready simulators for the initial states of `B`; the rules are `rulesFrom` over
`allSrc` and `allLabels`. Mark the sink and all copy-pending checker states accepting. A ready
checker accepts when `AccOK` fails; a ready simulator accepts when `AccOK` holds and its `B` state
accepts. No copy-pending simulator accepts. -/
def reduce (A : ListDesc Sig S QA rA) (B : ListDesc Sig S QB rB) :
    ListDesc Sig (Option (Fin A.rules.length)) (RedState A.rules.length rA QB) (rA + rB + 1) where
  init := insert (.bad none (fun _ => false) false) (B.init.image (.good none false))
  accept := (acceptBad A B).toFinset ∪
    ((((allLabels A.rules.length).filter fun l => decide (AccOK A l)).toFinset ×ˢ B.accept).image
      fun p => .good p.1 false p.2)
  rules := (allSrc A B).flatMap fun σ => (allLabels A.rules.length).flatMap (rulesFrom A B σ)

/-! ### Steps of the reduction -/

section Steps

open RegisterAutomaton

variable {M : RelStructure Sig Atom} {A : ListDesc Sig S QA rA} {B : ListDesc Sig S QB rB}

theorem src_label_of_mem_rulesFrom {σ : RedState A.rules.length rA QB}
    {l : Option (Fin A.rules.length)} {t : CRule A B} (ht : t ∈ rulesFrom A B σ l) :
    t.src = σ ∧ t.label = l := by
  rcases σ with _ | ⟨last, d, _ | _⟩ | ⟨_ | last, _ | _, qb⟩ <;> rcases l with _ | k <;>
    simp only [rulesFrom] at ht <;> (try split_ifs at ht) <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_filter] at ht <;>
    first
    | (rcases ht with rfl | rfl <;> exact ⟨rfl, rfl⟩)
    | (obtain ⟨b, -, rfl⟩ := ht; exact ⟨rfl, rfl⟩)

omit [DecidableEq S] [DecidableEq QA] [DecidableEq QB] in
theorem mem_allSrc_sink : (RedState.sink : RedState A.rules.length rA QB) ∈ allSrc A B := by
  simp [allSrc]

omit [DecidableEq S] [DecidableEq QA] [DecidableEq QB] in
theorem mem_allSrc_bad (last : Option (Fin A.rules.length)) (d : Fin rA → Bool) (p : Bool) :
    (RedState.bad last d p : RedState A.rules.length rA QB) ∈ allSrc A B := by
  simp only [allSrc, List.mem_cons, List.mem_append, List.mem_flatMap]
  refine Or.inl (Or.inr ⟨last, mem_allLabels _, d, mem_allVecs _, ?_⟩)
  cases p <;> simp

omit [DecidableEq S] [DecidableEq QA] [DecidableEq QB] in
theorem mem_allSrc_good (last : Option (Fin A.rules.length)) (p : Bool) {qb : QB}
    (hqb : qb ∈ bStates B) :
    (RedState.good last p qb : RedState A.rules.length rA QB) ∈ allSrc A B := by
  simp only [allSrc, List.mem_cons, List.mem_append, List.mem_flatMap]
  refine Or.inr ⟨last, mem_allLabels _, qb, hqb, ?_⟩
  cases p <;> simp

omit [DecidableEq S] [DecidableEq QA] [DecidableEq QB] in
theorem mem_allSrc_good_iff (last : Option (Fin A.rules.length)) (p : Bool) (qb : QB) :
    (RedState.good last p qb : RedState A.rules.length rA QB) ∈ allSrc A B ↔ qb ∈ bStates B := by
  refine ⟨fun h => ?_, mem_allSrc_good last p⟩
  simp only [allSrc, List.mem_cons, List.mem_append, List.mem_flatMap, List.not_mem_nil,
    or_false] at h
  rcases h with (h | ⟨l, -, d, -, h | h⟩) | ⟨l, -, q, hq, h | h⟩
  · cases h
  · cases h
  · cases h
  · cases h
    exact hq
  · cases h
    exact hq

theorem step_iff {c c' : Config (RedState A.rules.length rA QB) Atom (rA + rB + 1)}
    {p : Option (Fin A.rules.length) × Atom} :
    ((reduce A B).toRA M).Step c p c' ↔ c.state ∈ allSrc A B ∧
      ∃ t ∈ rulesFrom A B c.state p.1, QFFormula.evalPartial M c.regs p.2 t.guard ∧
        c' = ⟨t.dst, Config.update c.regs t.store p.2⟩ := by
  constructor
  · rintro ⟨t, ht, hsrc, hlab, hdst, hg, hregs⟩
    simp only [ListDesc.mem_toRA_rules, reduce, List.mem_flatMap] at ht
    obtain ⟨σ, hσ, l, -, ht⟩ := ht
    obtain ⟨h1, h2⟩ := src_label_of_mem_rulesFrom ht
    subst h1 h2
    rw [← hsrc]
    exact ⟨hσ, t, by rw [hlab] at ht; exact ht, hg, Config.ext hdst.symm hregs⟩
  · rintro ⟨hσ, t, ht, hg, rfl⟩
    obtain ⟨h1, h2⟩ := src_label_of_mem_rulesFrom ht
    refine ⟨t, ?_, h1, h2, rfl, hg, rfl⟩
    simp only [ListDesc.mem_toRA_rules, reduce, List.mem_flatMap]
    exact ⟨c.state, hσ, p.1, mem_allLabels _, ht⟩

@[simp]
theorem update_none (R : Fin (rA + rB + 1) → Option Atom) (x : Atom) :
    Config.update R none x = R := rfl

omit [DecidableEq S] [DecidableEq QA] in
theorem evalPartial_renameA (R : Fin (rA + rB + 1) → Option Atom) (x : Atom)
    (g : QFFormula Sig rA) :
    QFFormula.evalPartial M R x (g.renameRegs (embA rB)) ↔
      QFFormula.evalPartial M (aPart rB R) x g :=
  QFFormula.evalPartial_renameRegs M (embA rB) R x g

omit [DecidableEq S] [DecidableEq QA] in
theorem evalPartial_renameB (R : Fin (rA + rB + 1) → Option Atom) (x : Atom)
    (g : QFFormula Sig rB) :
    QFFormula.evalPartial M R x (g.renameRegs (embB rA)) ↔
      QFFormula.evalPartial M (bPart rA R) x g :=
  QFFormula.evalPartial_renameRegs M (embB rA) R x g


@[local simp] private theorem topGuard_enabled {Vocab : ℕ → Type*} {α : Type*} {r : ℕ}
    (M : RelStructure Vocab α) (a : Fin r → Option α) (x : α) :
    QFFormula.evalPartial M a x .top := ⟨fun _ h => (Finset.notMem_empty _ h).elim, trivial⟩

theorem step_sink {R : Fin (rA + rB + 1) → Option Atom} {p : Option (Fin A.rules.length) × Atom}
    {c' : Config (RedState A.rules.length rA QB) Atom (rA + rB + 1)} :
    ((reduce A B).toRA M).Step ⟨.sink, R⟩ p c' ↔ c' = ⟨.sink, R⟩ := by
  rw [step_iff]
  simp [rulesFrom, mem_allSrc_sink]

theorem step_bad_none {last : Option (Fin A.rules.length)} {d : Fin rA → Bool}
    {R : Fin (rA + rB + 1) → Option Atom} {x : Atom}
    {c' : Config (RedState A.rules.length rA QB) Atom (rA + rB + 1)} :
    ((reduce A B).toRA M).Step ⟨.bad last d false, R⟩ (none, x) c' ↔ c' = ⟨.sink, R⟩ := by
  rw [step_iff]
  simp [rulesFrom, mem_allSrc_bad]

theorem step_badp_some {last : Option (Fin A.rules.length)} {d : Fin rA → Bool}
    {R : Fin (rA + rB + 1) → Option Atom} {k : Fin A.rules.length} {x : Atom}
    {c' : Config (RedState A.rules.length rA QB) Atom (rA + rB + 1)} :
    ((reduce A B).toRA M).Step ⟨.bad last d true, R⟩ (some k, x) c' ↔ c' = ⟨.sink, R⟩ := by
  rw [step_iff]
  simp [rulesFrom, mem_allSrc_bad]

theorem step_bad_fresh_ok {last : Option (Fin A.rules.length)} {d : Fin rA → Bool}
    {R : Fin (rA + rB + 1) → Option Atom} {k : Fin A.rules.length} {x : Atom}
    {c' : Config (RedState A.rules.length rA QB) Atom (rA + rB + 1)}
    (h : SrcOK A last k ∧ (ruleA A k).guard.usedRegs ⊆ dset d) :
    ((reduce A B).toRA M).Step ⟨.bad last d false, R⟩ (some k, x) c' ↔
      (QFFormula.evalPartial M R x ((ruleA A k).guard.renameRegs (embA rB)) ∧
          c' = ⟨.bad (some k) (updDef d (ruleA A k).store) true,
            Config.update R (some (copyReg rB (ruleA A k))) x⟩) ∨
        (QFFormula.evalPartial M R x (.neg ((ruleA A k).guard.renameRegs (embA rB))) ∧
          c' = ⟨.sink, R⟩) := by
  rw [step_iff]
  simp only [rulesFrom, ite_eq_left h]
  simp [mem_allSrc_bad]

theorem step_bad_fresh_not {last : Option (Fin A.rules.length)} {d : Fin rA → Bool}
    {R : Fin (rA + rB + 1) → Option Atom} {k : Fin A.rules.length} {x : Atom}
    {c' : Config (RedState A.rules.length rA QB) Atom (rA + rB + 1)}
    (h : ¬(SrcOK A last k ∧ (ruleA A k).guard.usedRegs ⊆ dset d)) :
    ((reduce A B).toRA M).Step ⟨.bad last d false, R⟩ (some k, x) c' ↔ c' = ⟨.sink, R⟩ := by
  rw [step_iff]
  simp only [rulesFrom, ite_eq_right h]
  simp [mem_allSrc_bad]

theorem step_badp_none {last : Option (Fin A.rules.length)} {d : Fin rA → Bool}
    {R : Fin (rA + rB + 1) → Option Atom} {x : Atom}
    {c' : Config (RedState A.rules.length rA QB) Atom (rA + rB + 1)} :
    ((reduce A B).toRA M).Step ⟨.bad last d true, R⟩ (none, x) c' ↔
      (R (crOf A rB last) = some x ∧ c' = ⟨.bad last d false, R⟩) ∨
        (QFFormula.evalPartial M R x (.neg (.eq none (some (crOf A rB last)))) ∧
          c' = ⟨.sink, R⟩) := by
  rw [step_iff]
  simp [rulesFrom, mem_allSrc_bad, QFFormula.evalPartial_eq_input_iff]

theorem step_good_fresh {last : Option (Fin A.rules.length)} {qb : QB}
    {R : Fin (rA + rB + 1) → Option Atom} {k : Fin A.rules.length} {x : Atom}
    {c' : Config (RedState A.rules.length rA QB) Atom (rA + rB + 1)} (hqb : qb ∈ bStates B) :
    ((reduce A B).toRA M).Step ⟨.good last false qb, R⟩ (some k, x) c' ↔
      SrcOK A last k ∧ QFFormula.evalPartial M (aPart rB R) x (ruleA A k).guard ∧
        c' = ⟨.good (some k) true qb, Config.update R (some (copyReg rB (ruleA A k))) x⟩ := by
  rw [step_iff]
  by_cases h : SrcOK A last k
  · simp only [rulesFrom, ite_eq_left h]
    simp [mem_allSrc_good _ _ hqb, h, evalPartial_renameA]
  · simp only [rulesFrom, ite_eq_right h]
    simp [h]

theorem not_step_good_none {last : Option (Fin A.rules.length)} {qb : QB}
    {R : Fin (rA + rB + 1) → Option Atom} {x : Atom}
    {c' : Config (RedState A.rules.length rA QB) Atom (rA + rB + 1)} :
    ¬((reduce A B).toRA M).Step ⟨.good last false qb, R⟩ (none, x) c' := by
  rw [step_iff]
  simp [rulesFrom]

theorem not_step_goodp_some {last : Option (Fin A.rules.length)} {qb : QB}
    {R : Fin (rA + rB + 1) → Option Atom} {k : Fin A.rules.length} {x : Atom}
    {c' : Config (RedState A.rules.length rA QB) Atom (rA + rB + 1)} :
    ¬((reduce A B).toRA M).Step ⟨.good last true qb, R⟩ (some k, x) c' := by
  rw [step_iff]
  simp [rulesFrom]

theorem not_step_goodp_none_none {qb : QB} {R : Fin (rA + rB + 1) → Option Atom} {x : Atom}
    {c' : Config (RedState A.rules.length rA QB) Atom (rA + rB + 1)} :
    ¬((reduce A B).toRA M).Step ⟨.good none true qb, R⟩ (none, x) c' := by
  rw [step_iff]
  simp [rulesFrom]

theorem step_goodp_none {qb : QB} {R : Fin (rA + rB + 1) → Option Atom}
    {k : Fin A.rules.length} {x : Atom}
    {c' : Config (RedState A.rules.length rA QB) Atom (rA + rB + 1)} (hqb : qb ∈ bStates B) :
    ((reduce A B).toRA M).Step ⟨.good (some k) true qb, R⟩ (none, x) c' ↔
      ∃ b ∈ B.rules, b.src = qb ∧ b.label = (ruleA A k).label ∧
        R (copyReg rB (ruleA A k)) = some x ∧ QFFormula.evalPartial M (bPart rA R) x b.guard ∧
        c' = ⟨.good (some k) false b.dst, Config.update R (b.store.map (embB rA)) x⟩ := by
  rw [step_iff]
  simp [rulesFrom, mem_allSrc_good _ _ hqb, QFFormula.evalPartial_and_iff,
    QFFormula.evalPartial_eq_input_iff, evalPartial_renameB, and_assoc]

theorem mem_bStates_of_step {last : Option (Fin A.rules.length)} {pend : Bool} {qb : QB}
    {R : Fin (rA + rB + 1) → Option Atom} {p : Option (Fin A.rules.length) × Atom}
    {c' : Config (RedState A.rules.length rA QB) Atom (rA + rB + 1)}
    (h : ((reduce A B).toRA M).Step ⟨.good last pend qb, R⟩ p c') : qb ∈ bStates B :=
  (mem_allSrc_good_iff last pend qb).mp (step_iff.mp h).1

omit [DecidableEq S] [DecidableEq QA] [DecidableEq QB] in
theorem src_mem_bStates {b : TransitionRule QB S Sig rB} (hb : b ∈ B.rules) :
    b.src ∈ bStates B :=
  List.mem_map.mpr ⟨b, hb, rfl⟩

omit [DecidableEq S] [DecidableEq QA] [DecidableEq QB] in
theorem mem_bStates_of_mem_configLang_cons {qb : QB} {a : Fin rB → Option Atom}
    {p : S × Atom} {w : List (S × Atom)} (h : p :: w ∈ (B.toRA M).configLang ⟨qb, a⟩) :
    qb ∈ bStates B := by
  obtain ⟨c₁, ⟨t, ht, hsrc, -⟩, -⟩ := (mem_configLang_cons _ _ _ _).mp h
  have hq : t.src = qb := hsrc
  exact hq ▸ src_mem_bStates ((ListDesc.mem_toRA_rules _ _).mp ht)

theorem mem_reduce_init (σ : RedState A.rules.length rA QB) :
    σ ∈ (reduce A B).init ↔
      σ = .bad none (fun _ => false) false ∨ ∃ qb ∈ B.init, σ = .good none false qb := by
  simp [reduce, eq_comm]

theorem sink_mem_accept :
    (RedState.sink : RedState A.rules.length rA QB) ∈ (reduce A B).accept := by
  simp [reduce, acceptBad]

theorem badp_mem_accept (last : Option (Fin A.rules.length)) (d : Fin rA → Bool) :
    (RedState.bad last d true : RedState A.rules.length rA QB) ∈ (reduce A B).accept := by
  simp only [reduce, acceptBad, Finset.mem_union, List.mem_toFinset, List.mem_cons,
    List.mem_flatMap]
  exact Or.inl (Or.inr ⟨last, mem_allLabels _, d, mem_allVecs _, by simp⟩)

theorem bad_mem_accept_iff (last : Option (Fin A.rules.length)) (d : Fin rA → Bool) :
    (RedState.bad last d false : RedState A.rules.length rA QB) ∈ (reduce A B).accept ↔
      ¬AccOK A last := by
  simp only [reduce, acceptBad, Finset.mem_union, List.mem_toFinset, Finset.mem_image,
    List.mem_cons, List.mem_flatMap]
  constructor
  · rintro ((h | ⟨l, -, d', -, h⟩) | ⟨p, -, h⟩)
    · cases h
    · split_ifs at h with hl
      · simp at h
      · simp only [List.mem_cons, RedState.bad.injEq, List.not_mem_nil, or_false] at h
        rcases h with ⟨-, -, h⟩ | ⟨rfl, rfl, -⟩
        · cases h
        · exact hl
    · cases h
  · intro hl
    refine Or.inl (Or.inr ⟨last, mem_allLabels _, d, mem_allVecs _, ?_⟩)
    simp [hl]

theorem good_mem_accept_iff (last : Option (Fin A.rules.length)) (qb : QB) :
    (RedState.good last false qb : RedState A.rules.length rA QB) ∈ (reduce A B).accept ↔
      AccOK A last ∧ qb ∈ B.accept := by
  simp only [reduce, acceptBad, Finset.mem_union, List.mem_toFinset, Finset.mem_image,
    List.mem_cons, List.mem_flatMap]
  constructor
  · rintro ((h | ⟨l, -, d', -, h⟩) | ⟨⟨l, q⟩, hp, h⟩)
    · cases h
    · split_ifs at h <;> simp at h
    · simp only [Finset.mem_product, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
        RedState.good.injEq, true_and] at hp h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hp.1.2, hp.2⟩
  · rintro ⟨hl, hq⟩
    exact Or.inr ⟨(last, qb), by simp [mem_allLabels, hl, hq], rfl⟩

theorem goodp_not_mem_accept (last : Option (Fin A.rules.length)) (qb : QB) :
    (RedState.good last true qb : RedState A.rules.length rA QB) ∉ (reduce A B).accept := by
  simp only [reduce, acceptBad, Finset.mem_union, List.mem_toFinset, Finset.mem_image,
    List.mem_cons, List.mem_flatMap, not_or]
  refine ⟨⟨by simp, ?_⟩, ?_⟩
  · rintro ⟨l, -, d', -, h⟩
    split_ifs at h <;> simp at h
  · rintro ⟨p, -, h⟩
    simp at h

end Steps

end InclusionReduction

end Cslib.Automata.Register
