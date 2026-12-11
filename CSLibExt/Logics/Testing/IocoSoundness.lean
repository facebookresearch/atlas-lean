/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Testing.Ioco

/-!
# Test representation, execution and generation for ioco

Following Tretmans, *Model Based Testing with Labelled Transition Systems*,
LNCS 4949 (2008), Definitions 10 and 16 and Algorithm 1, this file defines
test trees, synchronized execution and structural generation. Tests are
well-founded trees with total output branching (with infinite Output they
may have infinitely many nodes and unbounded finite branch depths); finite
acyclic source tests embed by unfolding, without claiming coinductive
behavior. This file proves soundness of generated tests; no exhaustiveness
is claimed.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Testing.Ioco

/-- Well-founded test trees with total output branching. -/
inductive TestCase (Input Output : Type*) where
  /-- Terminal verdict: the test passed. -/
  | pass : TestCase Input Output
  /-- Terminal verdict: the test failed. -/
  | fail : TestCase Input Output
  /-- Offer one input while still handling every output (outputs can interrupt). -/
  | offer (a : Input) (ti : TestCase Input Output)
      (tout : Output → TestCase Input Output) : TestCase Input Output
  /-- Wait for an output or observe quiescence (delta) in the second continuation. -/
  | observe (tout : Output → TestCase Input Output)
      (tq : TestCase Input Output) : TestCase Input Output

/-- Synchronized execution of an implementation with a test. -/
inductive Step {Impl Input Output : Type*}
    (lts : LTS Impl (Action Input Output)) :
    Impl × TestCase Input Output → Impl × TestCase Input Output → Prop where
  | tau {s s' : Impl} {t : TestCase Input Output} :
      (suspension lts).Tr s .tau s' → Step lts (s, t) (s', t)
  | input {s s' : Impl} {a : Input} {ti : TestCase Input Output}
      {tout : Output → TestCase Input Output} :
      (suspension lts).Tr s (.input a) s' →
        Step lts (s, .offer a ti tout) (s', ti)
  | outputOffer {s s' : Impl} {a : Input} {ti : TestCase Input Output}
      {tout : Output → TestCase Input Output} {o : Output} :
      (suspension lts).Tr s (.output (some o)) s' →
        Step lts (s, .offer a ti tout) (s', tout o)
  | outputObserve {s s' : Impl} {tout : Output → TestCase Input Output}
      {tq : TestCase Input Output} {o : Output} :
      (suspension lts).Tr s (.output (some o)) s' →
        Step lts (s, .observe tout tq) (s', tout o)
  | theta {s s' : Impl} {tout : Output → TestCase Input Output}
      {tq : TestCase Input Output} :
      (suspension lts).Tr s (.output none) s' →
        Step lts (s, .observe tout tq) (s', tq)

/-- A test passes if no reachable configuration ends in `fail`. -/
def Passes {Impl Input Output : Type*}
    (lts : LTS Impl (Action Input Output))
    (i : Impl) (t : TestCase Input Output) : Prop :=
  ∀ c, Relation.ReflTransGen (Step lts) (i, t) c → c.2 ≠ .fail

/-- Residual states of a set after a suspension trace. -/
def afterSet {State Input Output : Type*}
    (lts : LTS State (Action Input Output))
    (S : Set State) (w : List (Observable Input Output)) : Set State :=
  Set.iUnion fun s => Set.iUnion fun (_ : s ∈ S) => after lts s w

/-- Structural test generation in the style of Algorithm 1. -/
inductive Generated {Spec Input Output : Type*}
    (spec : LTS Spec (Action Input Output)) :
    Set Spec → TestCase Input Output → Prop where
  | stop (S : Set Spec) : Generated spec S .pass
  | offer (S : Set Spec) (a : Input) (ti : TestCase Input Output)
      (tout : Output → TestCase Input Output) :
      (afterSet spec S [Sum.inl a]).Nonempty →
      Generated spec (afterSet spec S [Sum.inl a]) ti →
      (∀ o, some o ∈ out spec S →
        Generated spec (afterSet spec S [Sum.inr (some o)]) (tout o)) →
      (∀ o, some o ∉ out spec S → tout o = .fail) →
      Generated spec S (.offer a ti tout)
  | observe (S : Set Spec) (tout : Output → TestCase Input Output)
      (tq : TestCase Input Output) :
      (∀ o, some o ∈ out spec S →
        Generated spec (afterSet spec S [Sum.inr (some o)]) (tout o)) →
      (∀ o, some o ∉ out spec S → tout o = .fail) →
      (none ∈ out spec S →
        Generated spec (afterSet spec S [Sum.inr none]) tq) →
      (none ∉ out spec S → tq = .fail) →
      Generated spec S (.observe tout tq)

/-- Generation from the initial residual after the empty word. -/
def GeneratedFrom {Spec Input Output : Type*}
    (spec : LTS Spec (Action Input Output)) (s : Spec)
    (t : TestCase Input Output) : Prop :=
  Generated spec (after spec s []) t

/-- The `pass` test always passes. -/
theorem passes_pass {Impl Input Output : Type*}
    (lts : LTS Impl (Action Input Output)) (i : Impl) :
    Passes lts i .pass := by
  intro c h
  have hEq : c.2 = TestCase.pass := by
    induction h with
    | refl => rfl
    | tail _ hstep ih =>
        cases hstep with
        | tau _ => exact ih
        | input _ => cases ih
        | outputOffer _ => cases ih
        | outputObserve _ => cases ih
        | theta _ => cases ih
  simp [hEq]

/-- The `pass` test is generated from any state. -/
theorem generatedFrom_pass {Spec Input Output : Type*}
    (spec : LTS Spec (Action Input Output)) (s : Spec) :
    GeneratedFrom spec s .pass :=
  Generated.stop _

theorem mem_afterSet {State Input Output : Type*}
    {lts : LTS State (Action Input Output)} {S : Set State}
    {w : List (Observable Input Output)} {t : State} :
    t ∈ afterSet lts S w ↔ ∃ s ∈ S, t ∈ after lts s w := by
  simp [afterSet]

theorem afterSet_singleton {State Input Output : Type*}
    {lts : LTS State (Action Input Output)} {s : State}
    {w : List (Observable Input Output)} :
    afterSet lts {s} w = after lts s w := by
  ext t
  simp [mem_afterSet]

theorem afterSet_empty_set {State Input Output : Type*}
    {lts : LTS State (Action Input Output)}
    {w : List (Observable Input Output)} :
    afterSet lts ∅ w = ∅ := by
  ext t
  simp [mem_afterSet]

theorem afterSet_mono {State Input Output : Type*}
    {lts : LTS State (Action Input Output)} {S T : Set State}
    {w : List (Observable Input Output)} (h : S ⊆ T) :
    afterSet lts S w ⊆ afterSet lts T w := by
  intro t ht
  rw [mem_afterSet] at ht ⊢
  obtain ⟨s, hs, hst⟩ := ht
  exact ⟨s, h hs, hst⟩

theorem smtr_append_split {State Label : Type*} [HasTau Label]
    {l : LTS State Label} {s t : State} {w1 w2 : List Label}
    (h : l.SMTr s (w1 ++ w2) t) :
    ∃ u, l.SMTr s w1 u ∧ l.SMTr u w2 t := by
  induction w1 generalizing s t with
  | nil =>
      simp only [List.nil_append] at h
      exact ⟨s, LTS.SMTr.refl _ _, h⟩
  | cons hd tl ih =>
      rw [List.cons_append] at h
      cases h with
      | stepL hstr hrest =>
          obtain ⟨u, hu1, hu2⟩ := ih hrest
          exact ⟨u, LTS.SMTr.stepL hstr hu1, hu2⟩

theorem after_append {State Input Output : Type*}
    {lts : LTS State (Action Input Output)} {s : State}
    {w1 w2 : List (Observable Input Output)} :
    after lts s (w1 ++ w2) = afterSet lts (after lts s w1) w2 := by
  ext t
  simp only [mem_afterSet, after, Set.mem_ofPred_eq, List.map_append]
  constructor
  · intro h
    exact smtr_append_split h
  · rintro ⟨u, h1, h2⟩
    exact LTS.SMTr.comp h1 h2

theorem after_tau_closed {State Input Output : Type*}
    {lts : LTS State (Action Input Output)} {s t t' : State}
    {w : List (Observable Input Output)}
    (h : t ∈ after lts s w) (ht : (suspension lts).τSTr t t') :
    t' ∈ after lts s w := by
  simp only [after, Set.mem_ofPred_eq] at h ⊢
  have hnil : (suspension lts).SMTr t [] t' :=
    LTS.sMTr_τSTr_iff.mp ht
  have hcomp := LTS.SMTr.comp h hnil
  simpa using hcomp

theorem after_tr_tau {State Input Output : Type*}
    {lts : LTS State (Action Input Output)} {s t t' : State}
    {w : List (Observable Input Output)}
    (h : t ∈ after lts s w)
    (ht : (suspension lts).Tr t .tau t') :
    t' ∈ after lts s w :=
  after_tau_closed h ((LTS.sTr_τSTr_iff _).mp (LTS.STr.single ht))

theorem after_step_input {State Input Output : Type*}
    {lts : LTS State (Action Input Output)} {s t t' : State}
    {w : List (Observable Input Output)} {a : Input}
    (h : t ∈ after lts s w)
    (ht : (suspension lts).Tr t (.input a) t') :
    t' ∈ after lts s (w ++ [Sum.inl a]) := by
  have htail : (suspension lts).SMTr t [Action.input a] t' :=
    LTS.SMTr.stepL (LTS.STr.single ht) (LTS.SMTr.refl _ _)
  have hcomp := LTS.SMTr.comp h htail
  simpa [after, List.map_append] using hcomp

theorem after_step_output {State Input Output : Type*}
    {lts : LTS State (Action Input Output)} {s t t' : State}
    {w : List (Observable Input Output)} {o : Option Output}
    (h : t ∈ after lts s w)
    (ht : (suspension lts).Tr t (.output o) t') :
    t' ∈ after lts s (w ++ [Sum.inr o]) := by
  have htail : (suspension lts).SMTr t [Action.output o] t' :=
    LTS.SMTr.stepL (LTS.STr.single ht) (LTS.SMTr.refl _ _)
  have hcomp := LTS.SMTr.comp h htail
  simpa [after, List.map_append] using hcomp

theorem mem_out_of_step {State Input Output : Type*}
    {lts : LTS State (Action Input Output)} {s t t' : State}
    {w : List (Observable Input Output)} {o : Output}
    (h : t ∈ after lts s w)
    (ht : (suspension lts).Tr t (.output (some o)) t') :
    some o ∈ out lts (after lts s w) :=
  ⟨t, h, t', ht⟩

theorem mem_out_none_of_quiescent {State Input Output : Type*}
    {lts : LTS State (Action Input Output)} {s t : State}
    {w : List (Observable Input Output)}
    (h : t ∈ after lts s w) (hq : Quiescent lts t) :
    none ∈ out lts (after lts s w) :=
  ⟨t, h, hq⟩

theorem after_nonempty_of_mem_out {State Input Output : Type*}
    {lts : LTS State (Action Input Output)} {s : State}
    {w : List (Observable Input Output)} {o : Option Output}
    (hm : o ∈ out lts (after lts s w)) :
    (after lts s (w ++ [Sum.inr o])).Nonempty := by
  obtain ⟨u, hu, hstep⟩ := hm
  cases o with
  | some a =>
      obtain ⟨v, huv⟩ := hstep
      exact ⟨v, after_step_output hu huv⟩
  | none =>
      exact ⟨u, after_step_output hu ⟨rfl, hstep⟩⟩

theorem traces_append_out {State Input Output : Type*}
    {lts : LTS State (Action Input Output)} {s : State}
    {w : List (Observable Input Output)} {o : Option Output}
    (_hw : w ∈ suspensionTraces lts s)
    (hm : o ∈ out lts (after lts s w)) :
    (w ++ [Sum.inr o]) ∈ suspensionTraces lts s :=
  after_nonempty_of_mem_out hm

theorem suspension_tauSTr_eq {State Input Output : Type*}
    {lts : LTS State (Action Input Output)} :
    (suspension lts).τSTr = lts.τSTr :=
  rfl

theorem quiescent_of_suspension_none {State Input Output : Type*}
    {lts : LTS State (Action Input Output)} {t t' : State}
    (h : (suspension lts).Tr t (.output none) t') :
    t = t' ∧ Quiescent lts t :=
  h

/-- If `t ∈ after impl i0 v`, `t` has a suspension output step `o` (an output or
    quiescence) to `t'`, the implementation outputs after `v` are among the specification
    outputs after `v`, and `T` is generated from `afterSet spec (after spec s0 v) [Sum.inr o]`
    whenever `o` is a specification output after `v`, then
    `t' ∈ after impl i0 (v ++ [Sum.inr o])`, `v ++ [Sum.inr o]` is a specification
    suspension trace, and `T` is generated from `after spec s0 (v ++ [Sum.inr o])`. -/
private theorem generated_step_output {Spec Impl Input Output : Type*}
    {spec : LTS Spec (Action Input Output)} {impl : LTS Impl (Action Input Output)}
    {s0 : Spec} {i0 : Impl} {v : List (Observable Input Output)} {t t' : Impl}
    {o : Option Output} {T : TestCase Input Output}
    (hs : t ∈ after impl i0 v) (hτ : (suspension impl).Tr t (.output o) t')
    (hsub : out impl (after impl i0 v) ⊆ out spec (after spec s0 v))
    (hg : o ∈ out spec (after spec s0 v) →
      Generated spec (afterSet spec (after spec s0 v) [Sum.inr o]) T) :
    t' ∈ after impl i0 (v ++ [Sum.inr o]) ∧
      (v ++ [Sum.inr o]) ∈ suspensionTraces spec s0 ∧
      Generated spec (after spec s0 (v ++ [Sum.inr o])) T := by
  have himpl : o ∈ out impl (after impl i0 v) := by
    cases o with
    | some a => exact mem_out_of_step hs hτ
    | none => exact mem_out_none_of_quiescent hs (quiescent_of_suspension_none hτ).2
  have hmem : o ∈ out spec (after spec s0 v) := hsub himpl
  refine ⟨after_step_output hs hτ, after_nonempty_of_mem_out hmem, ?_⟩
  rw [after_append]
  exact hg hmem

/-- Start after a specification suspension trace `w`, with an implementation state
    reachable after `w` and a test generated from the specification residual after `w`.
    Assuming the implementation's outputs are included in the specification's after every
    specification suspension trace, every state-test pair reachable from that start admits
    a continuation `w'` such that `w ++ w'` is still a specification suspension trace,
    the implementation residual after `w ++ w'` contains the pair's state, and the
    specification residual after `w ++ w'` generates the pair's remaining test. -/
theorem generated_step_closure {Spec Impl Input Output : Type*}
    (spec : LTS Spec (Action Input Output))
    (impl : LTS Impl (Action Input Output))
    (s0 : Spec) (i0 : Impl)
    (w : List (Observable Input Output)) (t : TestCase Input Output)
    (hw : w ∈ suspensionTraces spec s0)
    (i : Impl) (hi : i ∈ after impl i0 w)
    (hg : Generated spec (after spec s0 w) t)
    (hinc : ∀ v ∈ suspensionTraces spec s0,
      out impl (after impl i0 v) ⊆ out spec (after spec s0 v))
    (c : Impl × TestCase Input Output)
    (h : Relation.ReflTransGen (Step impl) (i, t) c) :
    ∃ w', c.1 ∈ after impl i0 (w ++ w') ∧
      (w ++ w') ∈ suspensionTraces spec s0 ∧
      Generated spec (after spec s0 (w ++ w')) c.2 := by
  induction h with
  | refl =>
      refine ⟨[], ?_, ?_, ?_⟩
      · change i ∈ after impl i0 (w ++ [])
        simpa using hi
      · change (w ++ []) ∈ suspensionTraces spec s0
        simpa using hw
      · change Generated spec (after spec s0 (w ++ [])) t
        simpa using hg
  | tail _ hstep ih =>
      obtain ⟨w1, hs, hw1, hg1⟩ := ih
      match hstep with
      | @Step.tau _ _ _ _ s s' t' hτ =>
          exact ⟨w1, after_tr_tau hs hτ, hw1, hg1⟩
      | @Step.input _ _ _ _ s s' a ti tout hτ =>
          cases hg1 with
          | offer _ _ _ _ hne hgenI _ _ =>
              refine ⟨w1 ++ [Sum.inl a], ?_, ?_, ?_⟩
              · rw [← List.append_assoc]
                exact after_step_input hs hτ
              · rw [← List.append_assoc]
                change (after spec s0 ((w ++ w1) ++ [Sum.inl a])).Nonempty
                rw [after_append]
                exact hne
              · rw [← List.append_assoc]
                change Generated spec (after spec s0 ((w ++ w1) ++ [Sum.inl a]))
                  ti
                rw [after_append]
                exact hgenI
      | @Step.outputOffer _ _ _ _ s s' a ti tout o hτ =>
          cases hg1 with
          | offer _ _ _ _ _ _ hgenO _ =>
              refine ⟨w1 ++ [Sum.inr (some o)], ?_⟩
              rw [← List.append_assoc]
              exact generated_step_output hs hτ (hinc (w ++ w1) hw1) (hgenO o)
      | @Step.outputObserve _ _ _ _ s s' tout tq o hτ =>
          cases hg1 with
          | observe _ _ _ hgenO _ _ _ =>
              refine ⟨w1 ++ [Sum.inr (some o)], ?_⟩
              rw [← List.append_assoc]
              exact generated_step_output hs hτ (hinc (w ++ w1) hw1) (hgenO o)
      | @Step.theta _ _ _ _ s s' tout tq hτ =>
          cases hg1 with
          | observe _ _ _ _ _ hgenQ _ =>
              refine ⟨w1 ++ [Sum.inr none], ?_⟩
              rw [← List.append_assoc]
              exact generated_step_output hs hτ (hinc (w ++ w1) hw1) hgenQ

/-- Generation never produces `fail` at the root. -/
theorem not_generated_fail {Spec Input Output : Type*}
    (spec : LTS Spec (Action Input Output)) (S : Set Spec)
    (h : Generated spec S .fail) : False := by
  cases h

/-- Generated tests are sound for conforming implementations. -/
theorem ioco_tests_sound {Spec Impl Input Output : Type*}
    (spec : LTS Spec (Action Input Output))
    (impl : LTS Impl (Action Input Output))
    (s0 : Spec) (i0 : Impl)
    (t : TestCase Input Output)
    (hconf : Conforms impl i0 spec s0)
    (hgen : GeneratedFrom spec s0 t) :
    Passes impl i0 t := by
  intro c hreach
  have hw0 : [] ∈ suspensionTraces spec s0 :=
    ⟨s0, mem_after_nil.mpr LTS.τSTr.refl⟩
  have hi0 : i0 ∈ after impl i0 [] := mem_after_nil.mpr LTS.τSTr.refl
  obtain ⟨w', _, _, hgen'⟩ :=
    generated_step_closure spec impl s0 i0 [] t hw0 i0 hi0 hgen hconf.2 c
      hreach
  intro hfail
  rw [hfail] at hgen'
  exact not_generated_fail spec _ hgen'

end Cslib.Testing.Ioco
