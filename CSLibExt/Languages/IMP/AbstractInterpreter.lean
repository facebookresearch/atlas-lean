/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.IMP.Collecting
public import CSLibExt.Languages.AbstractInterpretation

/-!
# A generic abstract interpreter for IMP

A generic abstract interpreter for the small-step semantics of IMP, with its soundness theorem.

* **Value domains.** A non-relational value domain `ValueDomain V` is a complete lattice `V`
  with a Galois connection to sets of natural numbers (the IMP values), a concretization of `⊥`
  that is empty, a sound abstract constant for every `n`, meaning `n ∈ gamma (const n)`, and
  three sound binary operations for `+`, `-` and `*` of `Cslib.IMP.AExp`, each monotone in both
  abstract arguments.
* **Stores and configurations.** Abstract stores `AbsState V` give an abstract value to every
  variable, and abstract configurations `AbsConfig V` give an abstract store to every command.
  Each comes with its Galois connection: `ValueDomain.gc_state` with sets of states and
  `ValueDomain.gc_config` with sets of configurations.
* **Abstract steps and the analysis.** The abstract small-step relation `AbsStep` mirrors
  `Cslib.IMP.Step`. The abstract transformer `ValueDomain.transfer` adds the abstract successors
  of every command to an initial abstract configuration, and the analysis
  `ValueDomain.analysis` is its least fixed point.
* **Soundness.** `ValueDomain.alphaConfig_collecting_le` states
  `alphaConfig (collecting initial) ≤ analysis init` when the initial configurations lie in the
  concretization of `init`. It is proved with `Cslib.AbstractInterpretation.abs_lfp_sound` over
  the collecting semantics of `CSLibExt.Languages.IMP.Collecting`. The corollary
  `ValueDomain.reachableConfigs_subset_gammaConfig` states that the analysis describes every
  reachable configuration.

**Strictness.** A command whose abstract store is `⊥` contributes no successors. Together with
`gamma ⊥ = ∅` this is sound, since no concrete configuration sits at such a command. The
transformer therefore ignores sources already assigned `⊥`; it does not by itself eliminate
every concretely unreachable command.

**What this is not.**
* The least fixed point here is the lattice-theoretic one. No iteration strategy and no
  termination is claimed.
* The work-list algorithm of `CSLibExt.Languages.StaticAnalysis.WorkList` is not used.
* Program points are residual IMP command terms, not only reachable ones and not nodes of a
  control-flow graph. Monotone frameworks over control-flow graphs and Kildall's
  maximal-fixed-point solution are not covered.

**Not formalized:** widening and narrowing, effective iteration, a denotational or big-step
bridge for the analysis, filtering by branch conditions, relational domains, and optimality and
completeness of abstractions.

## References

* P. Cousot, R. Cousot, *Abstract interpretation: a unified lattice model for static analysis
  of programs by construction or approximation of fixpoints*, POPL 1977, pp. 238-252,
  Sections 5-7.
* P. Cousot, R. Cousot, *Systematic design of program analysis frameworks*, POPL 1979,
  Section 5.3 (Definition 5.3.0.1 and Corollary 5.3.0.5).
* A. Møller, M. I. Schwartzbach, *Static Program Analysis*, official version of October 15,
  2026, Sections 12.2-12.3.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.IMP.Abstract

/-- A non-relational value domain for IMP values: a complete lattice `V` of abstract values with
a Galois connection `alpha`/`gamma` to sets of natural numbers, whose bottom element concretizes
to the empty set, together with a sound abstract constant for every `n`, meaning
`n ∈ gamma (const n)`, and three sound binary operations (addition, truncated subtraction and
multiplication), each monotone in both abstract arguments. A binary operation is sound when,
applied to abstract values containing `m` and `n`, it gives an abstract value containing the
result of the concrete operation on `m` and `n`. -/
structure ValueDomain (V : Type*) [CompleteLattice V] where
  /-- Abstraction of a set of natural numbers. -/
  alpha : Set Nat → V
  /-- Concretization of an abstract value. -/
  gamma : V → Set Nat
  /-- Abstraction and concretization form a Galois connection. -/
  gc : GaloisConnection alpha gamma
  /-- The bottom element concretizes to the empty set. -/
  gamma_bot : gamma ⊥ = ∅
  /-- The abstract value of a constant. -/
  const : Nat → V
  /-- Abstract addition. -/
  add : V → V → V
  /-- Abstract truncated subtraction. -/
  sub : V → V → V
  /-- Abstract multiplication. -/
  mul : V → V → V
  /-- Abstract addition is monotone. -/
  add_mono : ∀ {a a' b b' : V}, a ≤ a' → b ≤ b' → add a b ≤ add a' b'
  /-- Abstract subtraction is monotone. -/
  sub_mono : ∀ {a a' b b' : V}, a ≤ a' → b ≤ b' → sub a b ≤ sub a' b'
  /-- Abstract multiplication is monotone. -/
  mul_mono : ∀ {a a' b b' : V}, a ≤ a' → b ≤ b' → mul a b ≤ mul a' b'
  /-- The abstract value of a constant contains it. -/
  const_mem : ∀ n, n ∈ gamma (const n)
  /-- Abstract addition is sound. -/
  add_mem : ∀ {a b : V} {m n : Nat}, m ∈ gamma a → n ∈ gamma b → m + n ∈ gamma (add a b)
  /-- Abstract subtraction is sound for truncated subtraction. -/
  sub_mem : ∀ {a b : V} {m n : Nat}, m ∈ gamma a → n ∈ gamma b → m - n ∈ gamma (sub a b)
  /-- Abstract multiplication is sound. -/
  mul_mem : ∀ {a b : V} {m n : Nat}, m ∈ gamma a → n ∈ gamma b → m * n ∈ gamma (mul a b)

/-- Abstract stores: an abstract value for every variable. -/
abbrev AbsState (V : Type*) : Type _ := Nat → V

/-- Abstract configurations: an abstract store for every command. -/
abbrev AbsConfig (V : Type*) : Type _ := Cmd → AbsState V

/-- Concretization of an abstract store: the states whose value at every variable lies in the
concretization of the abstract value at that variable. -/
def ValueDomain.gammaState {V : Type*} [CompleteLattice V] (D : ValueDomain V)
    (s : AbsState V) : Set State :=
  {σ | ∀ x, σ x ∈ D.gamma (s x)}

/-- Abstraction of a set of states: at every variable, the abstraction of the set of values the
states take there. -/
def ValueDomain.alphaState {V : Type*} [CompleteLattice V] (D : ValueDomain V)
    (S : Set State) : AbsState V :=
  fun x => D.alpha ((fun σ : State => σ x) '' S)

/-- A state lies in the concretization of an abstract store exactly when its value at every
variable lies in the concretization of the abstract value at that variable. -/
@[simp] theorem ValueDomain.mem_gammaState {V : Type*} [CompleteLattice V] (D : ValueDomain V)
    {s : AbsState V} {σ : State} :
    σ ∈ D.gammaState s ↔ ∀ x, σ x ∈ D.gamma (s x) := by
  exact Iff.rfl

/-- The bottom abstract store concretizes to the empty set of states. -/
theorem ValueDomain.gammaState_bot {V : Type*} [CompleteLattice V] (D : ValueDomain V) :
    D.gammaState ⊥ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun σ h => ?_
  simpa [Pi.bot_apply, D.gamma_bot] using D.mem_gammaState.mp h 0

/-- Abstraction and concretization of stores form a Galois connection between sets of states
and abstract stores. -/
theorem ValueDomain.gc_state {V : Type*} [CompleteLattice V] (D : ValueDomain V) :
    GaloisConnection D.alphaState D.gammaState := by
  intro S s
  constructor
  · intro h σ hσ
    refine D.mem_gammaState.mpr fun x => ?_
    exact D.gc.le_iff_le.mp (h x) (Set.mem_image_of_mem (fun τ : State => τ x) hσ)
  · intro h x
    refine D.gc.le_iff_le.mpr ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact D.mem_gammaState.mp (h hσ) x

/-- Concretization of an abstract configuration: the configurations whose state lies in the
concretization of the abstract store at their command. -/
def ValueDomain.gammaConfig {V : Type*} [CompleteLattice V] (D : ValueDomain V)
    (f : AbsConfig V) : Set Config :=
  {p | p.2 ∈ D.gammaState (f p.1)}

/-- Abstraction of a set of configurations: at every command, the abstraction of the set of
states the configurations at that command carry. -/
def ValueDomain.alphaConfig {V : Type*} [CompleteLattice V] (D : ValueDomain V)
    (S : Set Config) : AbsConfig V :=
  fun c => D.alphaState {σ | (c, σ) ∈ S}

/-- A configuration lies in the concretization of an abstract configuration exactly when its
state lies in the concretization of the abstract store at its command. -/
@[simp] theorem ValueDomain.mem_gammaConfig {V : Type*} [CompleteLattice V] (D : ValueDomain V)
    {f : AbsConfig V} {p : Config} :
    p ∈ D.gammaConfig f ↔ p.2 ∈ D.gammaState (f p.1) := by
  exact Iff.rfl

/-- Abstraction and concretization of configurations form a Galois connection between sets of
configurations and abstract configurations. -/
theorem ValueDomain.gc_config {V : Type*} [CompleteLattice V] (D : ValueDomain V) :
    GaloisConnection D.alphaConfig D.gammaConfig := by
  intro S f
  constructor
  · intro h p hp
    refine D.mem_gammaConfig.mpr ?_
    exact D.gc_state.le_iff_le.mp (h p.1) (hp : (p.1, p.2) ∈ S)
  · intro h c
    refine D.gc_state.le_iff_le.mpr ?_
    intro σ hσ
    exact D.mem_gammaConfig.mp (h hσ)

/-- Abstract evaluation of an arithmetic expression in an abstract store, by the abstract
operations of the value domain. -/
def ValueDomain.aeval {V : Type*} [CompleteLattice V] (D : ValueDomain V) :
    AExp → AbsState V → V
  | .const n, _ => D.const n
  | .var x, s => s x
  | .add a b, s => D.add (D.aeval a s) (D.aeval b s)
  | .sub a b, s => D.sub (D.aeval a s) (D.aeval b s)
  | .mul a b, s => D.mul (D.aeval a s) (D.aeval b s)

/-- Abstract evaluation is monotone in the abstract store. -/
theorem ValueDomain.aeval_mono {V : Type*} [CompleteLattice V] (D : ValueDomain V) (a : AExp)
    {s t : AbsState V} (h : s ≤ t) : D.aeval a s ≤ D.aeval a t := by
  induction a with
  | const n => exact le_rfl
  | var x => exact h x
  | add a b iha ihb => exact D.add_mono iha ihb
  | sub a b iha ihb => exact D.sub_mono iha ihb
  | mul a b iha ihb => exact D.mul_mono iha ihb

/-- Abstract evaluation is sound: in a state that lies in the concretization of an abstract
store, the value of an arithmetic expression lies in the concretization of its abstract
value. -/
theorem ValueDomain.eval_mem_gamma_aeval {V : Type*} [CompleteLattice V] (D : ValueDomain V)
    (a : AExp) {s : AbsState V} {σ : State} (hσ : σ ∈ D.gammaState s) :
    a.eval σ ∈ D.gamma (D.aeval a s) := by
  induction a with
  | const n => exact D.const_mem n
  | var x => exact D.mem_gammaState.mp hσ x
  | add a b iha ihb => exact D.add_mem iha ihb
  | sub a b iha ihb => exact D.sub_mem iha ihb
  | mul a b iha ihb => exact D.mul_mem iha ihb

/-- Abstract small steps, mirroring `Cslib.IMP.Step` on abstract stores. An assignment updates
the abstract store with the abstract value of its expression. Guards are not evaluated: a
conditional steps to both of its branches, and a loop unfolds into a conditional. -/
inductive AbsStep {V : Type*} [CompleteLattice V] (D : ValueDomain V) :
    Cmd × AbsState V → Cmd × AbsState V → Prop
  /-- An assignment updates the abstract store at its variable. -/
  | assign (s : AbsState V) (x : Nat) (a : AExp) :
      AbsStep D (.assign x a, s) (.skip, Function.update s x (D.aeval a s))
  /-- A sequence whose first command is `skip` steps to its second command. -/
  | seqSkip (c : Cmd) (s : AbsState V) : AbsStep D (.seq .skip c, s) (c, s)
  /-- A step of the first command lifts to the sequence. -/
  | seqStep {c₁ c₁' c₂ : Cmd} {s s' : AbsState V} :
      AbsStep D (c₁, s) (c₁', s') → AbsStep D (.seq c₁ c₂, s) (.seq c₁' c₂, s')
  /-- A conditional steps to its first branch. -/
  | iteThen (b : BExp) (c₁ c₂ : Cmd) (s : AbsState V) : AbsStep D (.ite b c₁ c₂, s) (c₁, s)
  /-- A conditional steps to its second branch. -/
  | iteElse (b : BExp) (c₁ c₂ : Cmd) (s : AbsState V) : AbsStep D (.ite b c₁ c₂, s) (c₂, s)
  /-- A loop unfolds into a conditional. -/
  | whileStep (b : BExp) (c : Cmd) (s : AbsState V) :
      AbsStep D (.while b c, s) (.ite b (.seq c (.while b c)) .skip, s)

/-- Abstract steps are monotone in the abstract store: if an abstract step starts in a store
below `t`, then the same command steps from `t` to the same target command, with a target store
above the original one. -/
theorem AbsStep.exists_of_le {V : Type*} [CompleteLattice V] {D : ValueDomain V}
    {p q : Cmd × AbsState V} (h : AbsStep D p q) :
    ∀ t : AbsState V, p.2 ≤ t → ∃ t', AbsStep D (p.1, t) (q.1, t') ∧ q.2 ≤ t' := by
  induction h with
  | assign s x a =>
    intro t hst
    refine ⟨Function.update t x (D.aeval a t), AbsStep.assign t x a, ?_⟩
    intro y
    by_cases hy : y = x
    · subst hy
      simp only [Function.update_self]
      exact D.aeval_mono a hst
    · simp only [Function.update_of_ne hy]
      exact hst y
  | seqSkip c _ => intro t hst; exact ⟨t, AbsStep.seqSkip c t, hst⟩
  | seqStep _ ih =>
    intro t hst
    obtain ⟨t', h', ht'⟩ := ih t hst
    exact ⟨t', AbsStep.seqStep h', ht'⟩
  | iteThen b c₁ c₂ _ => intro t hst; exact ⟨t, AbsStep.iteThen b c₁ c₂ t, hst⟩
  | iteElse b c₁ c₂ _ => intro t hst; exact ⟨t, AbsStep.iteElse b c₁ c₂ t, hst⟩
  | whileStep b c _ => intro t hst; exact ⟨t, AbsStep.whileStep b c t, hst⟩

/-- Simulation: if a configuration takes a concrete small step and its state lies in the
concretization of an abstract store, then its command takes an abstract step from that store to
the target command, with a target store whose concretization contains the target state. -/
theorem ValueDomain.exists_absStep_of_step {V : Type*} [CompleteLattice V] (D : ValueDomain V)
    {p q : Config} (h : Step p q) :
    ∀ s : AbsState V, p.2 ∈ D.gammaState s →
      ∃ s', AbsStep D (p.1, s) (q.1, s') ∧ q.2 ∈ D.gammaState s' := by
  induction h with
  | assign state name value =>
    intro s hs
    refine ⟨Function.update s name (D.aeval value s), AbsStep.assign s name value, ?_⟩
    change Function.update state name (value.eval state) ∈
      D.gammaState (Function.update s name (D.aeval value s))
    refine D.mem_gammaState.mpr fun x => ?_
    by_cases hx : x = name
    · subst hx
      simp only [Function.update_self]
      exact D.eval_mem_gamma_aeval value hs
    · simp only [Function.update_of_ne hx]
      exact D.mem_gammaState.mp hs x
  | seqSkip second _ => intro s hs; exact ⟨s, AbsStep.seqSkip second s, hs⟩
  | seqStep _ ih =>
    intro s hs
    obtain ⟨s', h', hs'⟩ := ih s hs
    exact ⟨s', AbsStep.seqStep h', hs'⟩
  | iteTrue _ => intro s hs; exact ⟨s, AbsStep.iteThen _ _ _ s, hs⟩
  | iteFalse _ => intro s hs; exact ⟨s, AbsStep.iteElse _ _ _ s, hs⟩
  | whileStep guard body _ => intro s hs; exact ⟨s, AbsStep.whileStep guard body s, hs⟩

/-- The abstract post: at every command `c'`, the join of the stores of all abstract steps into
`c'` from a command `c` whose store `f c` is not `⊥`. -/
def ValueDomain.post {V : Type*} [CompleteLattice V] (D : ValueDomain V) (f : AbsConfig V) :
    AbsConfig V :=
  fun c' => sSup {s' | ∃ c, f c ≠ ⊥ ∧ AbsStep D (c, f c) (c', s')}

/-- The abstract transformer for an initial abstract configuration `init`: the join of `init` and
the abstract post. -/
def ValueDomain.transfer {V : Type*} [CompleteLattice V] (D : ValueDomain V)
    (init f : AbsConfig V) : AbsConfig V :=
  init ⊔ D.post f

/-- The abstract post is monotone. -/
theorem ValueDomain.post_mono {V : Type*} [CompleteLattice V] (D : ValueDomain V) :
    Monotone D.post := by
  intro f g hfg c'
  apply sSup_le
  rintro s' ⟨c, hc, h⟩
  obtain ⟨t', h', ht'⟩ := AbsStep.exists_of_le h (g c) (hfg c)
  refine le_trans ht' (le_sSup ⟨c, ?_, h'⟩)
  intro hg
  exact hc (le_bot_iff.mp (le_of_le_of_eq (hfg c) hg))

/-- The abstract transformer is monotone. -/
theorem ValueDomain.transfer_monotone {V : Type*} [CompleteLattice V] (D : ValueDomain V)
    (init : AbsConfig V) : Monotone (D.transfer init) := by
  exact fun _ _ h => sup_le_sup_left (D.post_mono h) init

/-- The analysis for an initial abstract configuration `init`: the least fixed point of the
abstract transformer. -/
def ValueDomain.analysis {V : Type*} [CompleteLattice V] (D : ValueDomain V)
    (init : AbsConfig V) : AbsConfig V :=
  OrderHom.lfp ⟨D.transfer init, D.transfer_monotone init⟩

/-- The analysis is below every abstract configuration that the abstract transformer does not
increase. -/
theorem ValueDomain.analysis_le_of_transfer_le {V : Type*} [CompleteLattice V]
    (D : ValueDomain V) {init a : AbsConfig V} (h : D.transfer init a ≤ a) :
    D.analysis init ≤ a := by
  exact OrderHom.lfp_le _ h

/-- The transfer condition: if the initial configurations lie in the concretization of `init`,
then for every abstract configuration `f`, the abstraction of one collecting step from the
concretization of `f` is below the abstract transformer applied to `f`. -/
theorem ValueDomain.alphaConfig_collectingStep_le {V : Type*} [CompleteLattice V]
    (D : ValueDomain V) (init : AbsConfig V) (initial : Set Config)
    (hinit : initial ⊆ D.gammaConfig init) (f : AbsConfig V) :
    D.alphaConfig (collectingStep initial (D.gammaConfig f)) ≤ D.transfer init f := by
  change D.alphaConfig (initial ⊔ stepPost (D.gammaConfig f)) ≤ init ⊔ D.post f
  rw [D.gc_config.l_sup]
  refine sup_le_sup (D.gc_config.le_iff_le.mpr hinit) ?_
  refine D.gc_config.le_iff_le.mpr ?_
  rintro q ⟨p, hp, hstep⟩
  obtain ⟨s', h', hs'⟩ := D.exists_absStep_of_step hstep (f p.1) hp
  refine D.mem_gammaConfig.mpr (D.gc_state.monotone_u ?_ hs')
  refine le_sSup ⟨p.1, fun hbot => ?_, h'⟩
  have hp' : p.2 ∈ D.gammaState (f p.1) := hp
  rw [hbot, D.gammaState_bot] at hp'
  exact hp'

/-- Soundness of the abstract interpreter: if the initial configurations lie in the
concretization of `init`, then the abstraction of the collecting semantics is below the
analysis. -/
theorem ValueDomain.alphaConfig_collecting_le {V : Type*} [CompleteLattice V]
    (D : ValueDomain V) (init : AbsConfig V) (initial : Set Config)
    (hinit : initial ⊆ D.gammaConfig init) :
    D.alphaConfig (collecting initial) ≤ D.analysis init := by
  exact Cslib.AbstractInterpretation.abs_lfp_sound D.alphaConfig D.gammaConfig D.gc_config
    (collectingStep initial) (collectingStep_monotone initial) (D.transfer init)
    (D.transfer_monotone init) (D.alphaConfig_collectingStep_le init initial hinit)

/-- The analysis describes every reachable configuration: if the initial configurations lie in
the concretization of `init`, then every configuration reachable from them lies in the
concretization of the analysis. -/
theorem ValueDomain.reachableConfigs_subset_gammaConfig {V : Type*} [CompleteLattice V]
    (D : ValueDomain V) (init : AbsConfig V) (initial : Set Config)
    (hinit : initial ⊆ D.gammaConfig init) :
    reachableConfigs initial ⊆ D.gammaConfig (D.analysis init) := by
  rw [← collecting_eq_reachableConfigs]
  exact D.gc_config.le_iff_le.mp (D.alphaConfig_collecting_le init initial hinit)

end Cslib.IMP.Abstract
