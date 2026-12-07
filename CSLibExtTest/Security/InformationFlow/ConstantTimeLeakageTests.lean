/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LTS.CslibBridge
import CSLibExt.Foundations.Semantics.LTS.OmegaExecution
import CSLibExt.Security.InformationFlow.ConstantTimeLeakage

/-! Regression tests for finite concatenation and positionwise infinite leakage. -/

namespace Cslib.Security.InformationFlow.Tests

attribute [local simp] BranchObservingLeakage.observe_of_extras

private inductive PC where
  | skip | test | entry | loopBranch | loopTest | loopBody
  deriving DecidableEq

-- Only one cell in each array can be nonzero. `test` is `if secret[2] then skip else skip`.
-- From `entry` there is a silent sequencing step, then the same secret test with a diverging
-- `while true do skip` in both arms.
private abbrev Config := PC × Bool × Bool

private def next? : Config → Option Config
  | (.skip, _, _) => none
  | (.test, l, h) => some (.skip, l, h)
  | (.entry, l, h) => some (.loopBranch, l, h)
  | (.loopBranch, l, h) => some (.loopTest, l, h)
  | (.loopTest, l, h) => some (.loopBody, l, h)
  | (.loopBody, l, h) => some (.loopTest, l, h)

private def system : LTS Config Unit := ⟨fun c _ d => next? c = some d⟩

private def entry (p : PC) : Set Config := {c | c.1 = p}
private def final : Set Config := {c | c.1 = .skip}
private def publicVars : Set Bool := {false}
private def secretVars : Set Bool := {true}

private def store (c : Config) (x : Bool) (i : ℕ) : Bool :=
  if x then (i == 2) && c.2.2 else (i == 1) && c.2.1

private def normalStore (c : Config) : Option (Bool → ℕ → Bool) := some (store c)

private def guard : Config → Option Bool
  | (.test, _, h) | (.loopBranch, _, h) => some h
  | (.loopTest, _, _) => some true
  | _ => none

private def branches : BranchObservingLeakage guard Bool := .ofExtras guard fun _ => []

private def traceOf {C O : Type*} {branchValue : C → Option Bool}
    (L : BranchObservingLeakage branchValue O) (r : ℕ → C) (n : ℕ) : List (Bool ⊕ O) :=
  (List.range (n + 1)).flatMap fun i => L.observe (r i)

private theorem trace_zero {C O : Type*} {branchValue : C → Option Bool}
    (L : BranchObservingLeakage branchValue O) (r : ℕ → C) :
    traceOf L r 0 = L.observe (r 0) := by
  simp [traceOf, show List.range (0 + 1) = [0] by decide]

private theorem public_agrees (c d : PC) (h k : Bool) :
    ∀ x ∈ publicVars, ∀ i, (normalStore (c, false, h)).map (fun s => s x i) =
      (normalStore (d, false, k)).map (fun s => s x i) := by
  intro x hx i
  have hx' : x = false := hx
  subst x
  rfl

private theorem test_run (h : Bool) :
    ∃ r : ℕ → Config, r 0 = (.test, false, h) ∧ r 1 = (.skip, false, h) ∧ system.FiniteRun r 1 :=
  LTS.exists_finiteRun_of_mtr (.stepL (by rfl) .refl :
    system.MTr (.test, false, h) [()] (.skip, false, h))

-- An empty initial/final observation is not a token. A zero-step `skip` reveals no secret.
example :
    store (.skip, false, false) true 2 ≠ store (.skip, false, true) true 2 ∧
    traceOf branches (fun _ => (.skip, false, false)) 0 = [] ∧
    traceOf branches (fun _ => (.skip, false, true)) 0 = [] := by
  simp [trace_zero, branches, guard, store]

private theorem branches_at_test {c : Config} (hc : c.1 = .test) :
    branches.observe c = [Sum.inl c.2.2] := by
  obtain ⟨pc, l, h⟩ := c
  change pc = .test at hc
  subst pc
  simp [branches, guard]

private theorem branches_at_skip {c : Config} (hc : c.1 = .skip) : branches.observe c = [] := by
  obtain ⟨pc, l, h⟩ := c
  change pc = .skip at hc
  subst pc
  simp [branches, guard]

-- These exact traces are computed without the security predicate. The last configuration is silent.
private theorem test_trace (r : ℕ → Config) (h₀ : (r 0).1 = .test) (h₁ : (r 1).1 = .skip) :
    traceOf branches r 1 = [Sum.inl (r 0).2.2] := by
  have hr : List.range (1 + 1) = [0, 1] := by decide
  simp [traceOf, hr, branches_at_test h₀, branches_at_skip h₁]

-- The two complete one-step runs have the same public arrays at both ends, but different traces.
example : ¬ ConstantTimeSecure system entry final normalStore branches publicVars publicVars .test := by
  intro secure
  obtain ⟨r, r₀, r₁, hr⟩ := test_run false
  obtain ⟨s, s₀, s₁, hs⟩ := test_run true
  have hi : ∀ x ∈ publicVars, ∀ i, (normalStore (r 0)).map (fun s => s x i) =
      (normalStore (s 0)).map (fun s => s x i) := by
    rw [r₀, s₀]
    exact public_agrees _ _ _ _
  have ho : ∀ x ∈ publicVars, ∀ i, (normalStore (r 1)).map (fun s => s x i) =
      (normalStore (s 1)).map (fun s => s x i) := by
    rw [r₁, s₁]
    exact public_agrees _ _ _ _
  have htrace := ((constantTimeSecure_iff ..).1 secure).1 r s 1 1
    (r₀ ▸ (rfl : (PC.test, false, false) ∈ entry PC.test))
    (s₀ ▸ (rfl : (PC.test, false, true) ∈ entry PC.test)) hr hs
    (r₁ ▸ (rfl : (PC.skip, false, false) ∈ final))
    (s₁ ▸ (rfl : (PC.skip, false, true) ∈ final)) hi ho
  change traceOf branches r 1 = traceOf branches s 1 at htrace
  rw [test_trace r (by rw [r₀]) (by rw [r₁]), test_trace s (by rw [s₀]) (by rw [s₁]), r₀, s₀]
    at htrace
  exact (by decide : ([Sum.inl false] : List (Bool ⊕ Bool)) ≠ [Sum.inl true]) htrace

-- Disclosing the secret array as an output changes which pair is constrained. Its cells at index 0
-- agree, but index 2 disqualifies the pair even though the traces differ.
example :
    ¬ (∀ x ∈ secretVars, ∀ i, store (.skip, false, false) x i = store (.skip, false, true) x i) ∧
    traceOf branches (fun i => (if i = 0 then .test else .skip, false, false)) 1 ≠
      traceOf branches (fun i => (if i = 0 then .test else .skip, false, true)) 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · exact (by decide : false ≠ true) (h true rfl 2)
  · rw [test_trace _ rfl rfl, test_trace _ rfl rfl]
    decide

-- An extra observation at `skip` is included even in a zero-step run. The tail adds nothing.
private def exitLeak : BranchObservingLeakage guard Bool :=
  .ofExtras guard fun c => if c.1 = .skip then [c.2.2] else []

example : traceOf exitLeak (fun i => (if i = 0 then .skip else .test, false, true)) 0 =
    [Sum.inr true] := by
  simp [trace_zero, exitLeak, guard]

example : ¬ ConstantTimeSecure system entry final normalStore exitLeak publicVars publicVars .skip := by
  intro secure
  let r : ℕ → Config := fun i => (if i = 0 then .skip else .test, false, false)
  let s : ℕ → Config := fun i => (if i = 0 then .skip else .loopTest, false, true)
  have htrace := ((constantTimeSecure_iff ..).1 secure).1 r s 0 0 rfl rfl
    LTS.finiteRun_zero LTS.finiteRun_zero rfl rfl
    (public_agrees _ _ _ _) (public_agrees _ _ _ _)
  change traceOf exitLeak r 0 = traceOf exitLeak s 0 at htrace
  simp [trace_zero, r, s, exitLeak, guard] at htrace

private theorem no_step_from_skip {c d : Config} {a : Unit} (hc : c.1 = .skip) :
    ¬ system.Tr c a d := by
  obtain ⟨pc, l, h⟩ := c
  change pc = .skip at hc
  subst pc
  simp [system, next?]

private theorem next_of_test {c d : Config} {a : Unit} (hc : c.1 = .test)
    (hstep : system.Tr c a d) : d = (.skip, c.2) := by
  obtain ⟨pc, l, h⟩ := c
  change pc = .test at hc
  subst pc
  exact (Option.some.inj hstep).symm

-- Use the public execution bridge: applying `hr i hi` would unfold `FiniteRun`.
private theorem finite_step {C A : Type*} {lts : LTS C A} {r : ℕ → C} {k i : ℕ}
    (hr : lts.FiniteRun r k) (hi : i < k) : ∃ a, lts.Tr (r i) a (r (i + 1)) := by
  obtain ⟨labels, states, exec, hlen, hat⟩ := Semantics.LTS.execution_of_finiteRun hr
  have hi' : i < labels.length := by omega
  refine ⟨labels[i], ?_⟩
  simpa only [Semantics.LTS.toCslib_tr, hat] using exec.trans i hi'

private theorem complete_test {r : ℕ → Config} {k : ℕ} (h₀ : (r 0).1 = .test)
    (hf : (r k).1 = .skip) (hr : system.FiniteRun r k) : k = 1 ∧ r 1 = (.skip, (r 0).2) := by
  have hk : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    rw [hz, h₀] at hf
    contradiction
  obtain ⟨_, hstep⟩ := finite_step hr hk
  have h₁ := next_of_test h₀ hstep
  have hle : k ≤ 1 := by
    by_contra! h
    obtain ⟨_, hstep'⟩ := finite_step hr h
    exact no_step_from_skip (by rw [h₁]) hstep'
  exact ⟨by omega, h₁⟩

-- The same test program is secure when the tested array is a public output. The finite clause
-- enforces equality only for the pairs still eligible. The program cannot run infinitely.
example : ConstantTimeSecure system entry final normalStore branches publicVars secretVars .test := by
  apply (constantTimeSecure_iff ..).2
  constructor
  · intro r s m n hr₀ hs₀ hr hs hrm hsn _ ho
    obtain ⟨rfl, hr₁⟩ := complete_test hr₀ hrm hr
    obtain ⟨rfl, hs₁⟩ := complete_test hs₀ hsn hs
    have hout := ho true rfl 2
    rw [hr₁, hs₁] at hout
    have hguard : (r 0).2.2 = (s 0).2.2 := Option.some.inj hout
    change traceOf branches r 1 = traceOf branches s 1
    rw [test_trace r hr₀ hrm, test_trace s hs₀ hsn, hguard]
  · intro r s hr₀ _ hr _ _ _
    obtain ⟨a, start⟩ := finite_step (LTS.omegaRun_finiteRun (k := 2) hr) (i := 0) (by decide)
    obtain ⟨b, next⟩ := finite_step (LTS.omegaRun_finiteRun (k := 2) hr) (i := 1) (by decide)
    exact (no_step_from_skip (by rw [next_of_test hr₀ start]) next).elim

-- Both branches of `if h[2] then assert false else assert false` take the same command step.
-- The failed assertion discards the store and steps to `⟨⊥, skip⟩`, a complete endpoint.
private inductive AssertConfig where
  | test (h : Bool)
  | assertFalse (h : Bool)
  | ordinarySkip (h : Bool)
  | errorSkip

private def assertLts : LTS AssertConfig Unit := ⟨fun c _ d =>
  match c with
  | .test h => d = .assertFalse h
  | .assertFalse _ => d = .errorSkip
  | .ordinarySkip _ | .errorSkip => False⟩

private def assertInitial (_ : Unit) : Set AssertConfig := {c | ∃ h, c = .test h}
private def assertFinal : Set AssertConfig := {c | c = .errorSkip ∨ ∃ h, c = .ordinarySkip h}

private def assertStore : AssertConfig → Option (Unit → ℕ → Bool)
  | .test h | .assertFalse h | .ordinarySkip h => some (fun _ i => (i == 2) && h)
  | .errorSkip => none

private def assertGuard : AssertConfig → Option Bool
  | .test h => some h
  | _ => none

private def assertLeak : BranchObservingLeakage assertGuard Bool := .ofExtras assertGuard fun _ => []

private theorem assert_run (h : Bool) :
    ∃ r : ℕ → AssertConfig, r 0 = .test h ∧ r 1 = .assertFalse h ∧ r 2 = .errorSkip ∧
      assertLts.FiniteRun r 2 := by
  have path : assertLts.MTr (.test h) [(), ()] .errorSkip :=
    .stepL (rfl : assertLts.Tr (.test h) () (.assertFalse h)) (.stepL rfl .refl)
  obtain ⟨r, h₀, h₂, hr⟩ := LTS.exists_finiteRun_of_mtr path
  obtain ⟨_, hstep⟩ := finite_step hr (i := 0) (by decide)
  rw [h₀] at hstep
  exact ⟨r, h₀, hstep, h₂, hr⟩

-- The finite trace is exactly the guard bit, regardless of the shared error endpoint.
private theorem assert_trace (r : ℕ → AssertConfig) (h : Bool) (h₀ : r 0 = .test h)
    (h₁ : r 1 = .assertFalse h) (h₂ : r 2 = .errorSkip) :
    traceOf assertLeak r 2 = [Sum.inl h] := by
  have indices : List.range (2 + 1) = [0, 1, 2] := by decide
  simp [traceOf, indices, h₀, h₁, h₂, assertLeak, assertGuard]

-- An error cell and an ordinary cell have different tags even if the ordinary value is false.
example : (assertStore .errorSkip).map (fun s => s () 0) = none ∧
    (assertStore (.ordinarySkip false)).map (fun s => s () 0) = some false := by decide

-- The two runs start with no public inputs. Both end in the same error store, so they agree
-- on every output set, including the empty public-output set of the counterexample.
example (Xₒ : Set Unit) :
    ¬ ConstantTimeSecure assertLts assertInitial assertFinal assertStore assertLeak ∅ Xₒ () := by
  intro secure
  obtain ⟨r, r₀, r₁, r₂, hr⟩ := assert_run false
  obtain ⟨s, s₀, s₁, s₂, hs⟩ := assert_run true
  have htrace := ((constantTimeSecure_iff ..).1 secure).1 r s 2 2
    (by rw [r₀]; exact ⟨false, rfl⟩) (by rw [s₀]; exact ⟨true, rfl⟩) hr hs
    (Or.inl r₂) (Or.inl s₂) (by simp) (by rw [r₂, s₂]; intro _ _ _; rfl)
  change traceOf assertLeak r 2 = traceOf assertLeak s 2 at htrace
  rw [assert_trace r false r₀ r₁ r₂, assert_trace s true s₀ s₁ s₂] at htrace
  exact (by decide : ([Sum.inl false] : List (Bool ⊕ Bool)) ≠ [Sum.inl true]) htrace

private def loopState (h : Bool) : ℕ → Config
  | 0 => (.entry, false, h)
  | 1 => (.loopBranch, false, h)
  | i + 2 => (if i % 2 = 0 then .loopTest else .loopBody, false, h)

private theorem loop_step (h : Bool) (i : ℕ) : system.Tr (loopState h i) () (loopState h (i + 1)) := by
  change next? (loopState h i) = some (loopState h (i + 1))
  rcases i with _ | _ | i
  · rfl
  · rfl
  · by_cases hi : i % 2 = 0
    · have hj : (i + 1) % 2 ≠ 0 := by omega
      simp [loopState, hi, hj, next?]
    · have hj : (i + 1) % 2 = 0 := by omega
      simp [loopState, hi, hj, next?]

private theorem loop_run (h : Bool) : system.OmegaRun (loopState h) :=
  LTS.omegaRun_of_omegaExecution (oss := ⟨loopState h⟩) (μs := ⟨fun _ => ()⟩) (loop_step h)

-- The infinite runs agree at the silent entry and first differ at position 1.
example : branches.observe (loopState false 0) = [] ∧ branches.observe (loopState true 0) = [] ∧
    branches.observe (loopState false 1) = [Sum.inl false] ∧
    branches.observe (loopState true 1) = [Sum.inl true] := by
  simp [branches, loopState, guard]

example : ¬ ConstantTimeSecure system entry final normalStore branches publicVars secretVars .entry := by
  intro secure
  have hobs := ((constantTimeSecure_iff ..).1 secure).2 (loopState false) (loopState true)
    rfl rfl (loop_run false) (loop_run true) (public_agrees _ _ _ _) 1
  simp [branches, loopState, guard] at hobs

-- A tiny abstract semantics with a silent administrative step, a blocked command, and a successful
-- exit. From entry 0 one can go straight to exit 3 or pass through silent state 1. State 2 is
-- blocked, not an exit. The abstract transition system need not be deterministic.
private def padding : LTS ℕ Unit := ⟨fun c _ d => c < 2 ∧ c < d ∧ d ≤ 3⟩
private def padEntry (_ : Unit) : Set ℕ := {0}
private def padFinal : Set ℕ := {3}
private def padStore (_ : ℕ) : Option (Unit → ℕ → Unit) := some (fun _ _ => ())

private def padLeak : BranchObservingLeakage (fun _ : ℕ => none) Bool :=
  .ofExtras (fun _ => none) fun c => if c = 3 then [true] else if c = 2 then [false] else []

private theorem pad_tr {c d : ℕ} (h : c < 2 ∧ c < d ∧ d ≤ 3) : padding.Tr c () d := h

-- The complete executions take one and two steps respectively but emit the same nonempty word.
example : padding.Execution 0 [()] 3 [0, 3] ∧
    padding.Execution 0 [(), ()] 3 [0, 1, 3] ∧
    [0, 3].flatMap padLeak.observe = [Sum.inr true] ∧
    [0, 1, 3].flatMap padLeak.observe = [Sum.inr true] := by
  refine ⟨.of_tr (pad_tr (by decide)), .stepL (pad_tr (by decide)) (.of_tr (pad_tr (by decide))),
    ?_, ?_⟩ <;> simp [padLeak]

-- A real execution reaches the stuck non-exit. Its observation would violate the policy if it
-- were compared as a complete execution against either successful path.
example : padding.Execution 0 [()] 2 [0, 2] ∧ (∀ (a : Unit) (d : ℕ), ¬ padding.Tr 2 a d) ∧
    2 ∉ padFinal ∧ [0, 2].flatMap padLeak.observe = [Sum.inr false] := by
  refine ⟨.of_tr (pad_tr (by decide)), ?_, ?_, by simp [padLeak]⟩
  · intro a d h
    exact (Nat.lt_irrefl 2) h.1
  · change 2 ≠ 3
    decide

private theorem pad_trace (r : ℕ → ℕ) (n : ℕ) (hr : padding.FiniteRun r n) (hf : r n ∈ padFinal) :
    traceOf padLeak r n = [Sum.inr true] := by
  have hlast : r n = 3 := hf
  have hprefix : (List.range n).flatMap (fun i => padLeak.observe (r i)) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro i hi
    obtain ⟨a, step⟩ := finite_step hr (List.mem_range.mp hi)
    have hlt : r i < 2 := step.1
    simp [padLeak, show r i ≠ 3 by omega, show r i ≠ 2 by omega]
  rw [traceOf, List.range_succ, List.flatMap_append, hprefix]
  simp [hlast, padLeak]

-- Every successful path emits the same word; the blocked endpoint is not compared.
example : ConstantTimeSecure padding padEntry padFinal padStore padLeak Set.univ Set.univ () := by
  apply (constantTimeSecure_iff ..).2
  constructor
  · intro r s m n _ _ hr hs hrf hsf _ _
    exact (pad_trace r m hr hrf).trans (pad_trace s n hs hsf).symm
  · intro r s _ _ hr _ _ _
    have steps (i : ℕ) : r i < 2 ∧ r i < r (i + 1) := by
      obtain ⟨a, h⟩ := finite_step (LTS.omegaRun_finiteRun hr) (Nat.lt_succ_self i)
      exact ⟨h.1, h.2.1⟩
    have h₀ : r 0 < 2 ∧ r 0 < r 1 := steps 0
    have h₁ : r 1 < 2 ∧ r 1 < r 2 := steps 1
    have h₂ : r 2 < 2 := (steps 2).1
    omega

private def pulse (i : ℕ) : Config := loopState false (i + 2)

private def delayedPulse : ℕ → Config
  | 0 => (.loopBody, false, false)
  | i + 1 => pulse i

private def pulseEntry (_ : Unit) : Set Config := {c | c.1 = .loopTest ∨ c.1 = .loopBody}

private theorem pulse_run : system.OmegaRun pulse :=
  LTS.omegaRun_of_omegaExecution (oss := ⟨pulse⟩) (μs := ⟨fun _ => ()⟩)
    (fun i => loop_step false (i + 2))

private theorem delayed_pulse_run : system.OmegaRun delayedPulse := by
  apply LTS.omegaRun_of_omegaExecution (oss := ⟨delayedPulse⟩) (μs := ⟨fun _ => ()⟩)
  intro i
  cases i with
  | zero => rfl
  | succ i => exact loop_step false (i + 2)

-- The delayed run has one extra empty frame, followed by the very same stream. The concatenated
-- prefixes match at all shifted cutoffs, and there is a token at every even index of `pulse`.
-- Thus the infinite concatenations agree, not just some initial segment of their tokens.
example (n : ℕ) : traceOf branches delayedPulse (n + 1) = traceOf branches pulse n := by
  have hsilent : branches.observe (delayedPulse 0) = [] := by
    simp [branches, delayedPulse, guard]
  simp only [traceOf, List.range_succ_eq_map (n := n + 1), List.flatMap_cons, List.flatMap_map,
    hsilent, List.nil_append]
  rfl

example (k : ℕ) : branches.observe (pulse (2 * k)) = [Sum.inl true] := by
  simp [pulse, loopState, show (2 * k) % 2 = 0 by omega, branches, guard]

example : branches.observe (delayedPulse 0) = [] ∧ branches.observe (pulse 0) = [Sum.inl true] := by
  simp [branches, delayedPulse, pulse, loopState, guard]

-- Equal concatenated streams do not suffice: the two runs already differ in frame 0.
example : ¬ ConstantTimeSecure system pulseEntry final normalStore branches publicVars secretVars
    () := by
  intro secure
  have hobs := ((constantTimeSecure_iff ..).1 secure).2 delayedPulse pulse
    (Or.inr rfl) (Or.inl rfl) delayed_pulse_run pulse_run (public_agrees _ _ _ _) 0
  simp [branches, delayedPulse, pulse, loopState, guard] at hobs

end Cslib.Security.InformationFlow.Tests
