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

private def guard : Config → Option Bool
  | (.test, _, h) | (.loopBranch, _, h) => some h
  | (.loopTest, _, _) => some true
  | _ => none

private def leakage (extras : Config → List Bool) : BranchObservingLeakage guard Bool where
  observe c := (guard c).toList.map Sum.inl ++ (extras c).map Sum.inr
  branch_tags c := by cases guard c <;> simp [List.filterMap_map, Function.comp_def]

private def branches : BranchObservingLeakage guard Bool := leakage fun _ => []

private def traceOf (L : BranchObservingLeakage guard Bool) (r : ℕ → Config) (n : ℕ) :
    List (Bool ⊕ Bool) := (List.range (n + 1)).flatMap fun i => L.observe (r i)

private theorem public_agrees (c d : PC) (h k : Bool) :
    ∀ x ∈ publicVars, ∀ i, store (c, false, h) x i = store (d, false, k) x i := by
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
    traceOf branches (fun _ => (.skip, false, true)) 0 = [] := by decide

private theorem branches_at_test {c : Config} (hc : c.1 = .test) :
    branches.observe c = [Sum.inl c.2.2] := by
  obtain ⟨pc, l, h⟩ := c
  change pc = .test at hc
  subst pc
  rfl

private theorem branches_at_skip {c : Config} (hc : c.1 = .skip) : branches.observe c = [] := by
  obtain ⟨pc, l, h⟩ := c
  change pc = .skip at hc
  subst pc
  rfl

-- These exact traces are computed without the security predicate. The last configuration is silent.
private theorem test_trace (r : ℕ → Config) (h₀ : (r 0).1 = .test) (h₁ : (r 1).1 = .skip) :
    traceOf branches r 1 = [Sum.inl (r 0).2.2] := by
  have hr : List.range (1 + 1) = [0, 1] := by decide
  simp [traceOf, hr, branches_at_test h₀, branches_at_skip h₁]

-- The two complete one-step runs have the same public arrays at both ends, but different traces.
example : ¬ ConstantTimeSecure system entry final store branches publicVars publicVars .test := by
  intro secure
  obtain ⟨r, r₀, r₁, hr⟩ := test_run false
  obtain ⟨s, s₀, s₁, hs⟩ := test_run true
  have hi : ∀ x ∈ publicVars, ∀ i, store (r 0) x i = store (s 0) x i := by
    rw [r₀, s₀]
    exact public_agrees _ _ _ _
  have ho : ∀ x ∈ publicVars, ∀ i, store (r 1) x i = store (s 1) x i := by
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
  refine ⟨fun h => ?_, by decide⟩
  exact (by decide : false ≠ true) (h true rfl 2)

-- An extra observation at `skip` is included even in a zero-step run. The tail adds nothing.
private def exitLeak : BranchObservingLeakage guard Bool :=
  leakage fun c => if c.1 = .skip then [c.2.2] else []

example : traceOf exitLeak (fun i => (if i = 0 then .skip else .test, false, true)) 0 =
    [Sum.inr true] := by decide

example : ¬ ConstantTimeSecure system entry final store exitLeak publicVars publicVars .skip := by
  intro secure
  let r : ℕ → Config := fun i => (if i = 0 then .skip else .test, false, false)
  let s : ℕ → Config := fun i => (if i = 0 then .skip else .loopTest, false, true)
  have htrace := ((constantTimeSecure_iff ..).1 secure).1 r s 0 0 rfl rfl
    LTS.finiteRun_zero LTS.finiteRun_zero rfl rfl
    (public_agrees _ _ _ _) (public_agrees _ _ _ _)
  exact (by decide : ([Sum.inr false] : List (Bool ⊕ Bool)) ≠ [Sum.inr true]) htrace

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

private theorem finite_step {r : ℕ → Config} {k i : ℕ} (hr : system.FiniteRun r k) (hi : i < k) :
    ∃ a, system.Tr (r i) a (r (i + 1)) := by
  obtain ⟨labels, states, exec, hlen, hat⟩ := Semantics.LTS.execution_of_finiteRun hr
  have step := exec.trans i (by omega)
  rw [Semantics.LTS.toCslib_tr, hat, hat] at step
  exact ⟨_, step⟩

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
example : ConstantTimeSecure system entry final store branches publicVars secretVars .test := by
  apply (constantTimeSecure_iff ..).2
  constructor
  · intro r s m n hr₀ hs₀ hr hs hrm hsn _ ho
    obtain ⟨rfl, hr₁⟩ := complete_test hr₀ hrm hr
    obtain ⟨rfl, hs₁⟩ := complete_test hs₀ hsn hs
    have hout := ho true rfl 2
    rw [hr₁, hs₁] at hout
    have hguard : (r 0).2.2 = (s 0).2.2 := hout
    change traceOf branches r 1 = traceOf branches s 1
    rw [test_trace r hr₀ hrm, test_trace s hs₀ hsn, hguard]
  · intro r s hr₀ _ hr _ _ _
    obtain ⟨a, start⟩ := finite_step (LTS.omegaRun_finiteRun (k := 2) hr) (i := 0) (by decide)
    obtain ⟨b, next⟩ := finite_step (LTS.omegaRun_finiteRun (k := 2) hr) (i := 1) (by decide)
    exact (no_step_from_skip (by rw [next_of_test hr₀ start]) next).elim

private def loopState (h : Bool) : ℕ → Config
  | 0 => (.entry, false, h)
  | 1 => (.loopBranch, false, h)
  | i + 2 => (if i % 2 = 0 then .loopTest else .loopBody, false, h)

private theorem loop_run (h : Bool) : system.OmegaRun (loopState h) := by
  apply LTS.omegaRun_of_omegaExecution (oss := ⟨loopState h⟩) (μs := ⟨fun _ => ()⟩)
  intro i
  change next? (loopState h i) = some (loopState h (i + 1))
  rcases i with _ | _ | i
  · rfl
  · rfl
  · by_cases hi : i % 2 = 0
    · have hj : (i + 1) % 2 ≠ 0 := by omega
      simp [loopState, hi, hj, next?]
    · have hj : (i + 1) % 2 = 0 := by omega
      simp [loopState, hi, hj, next?]

-- The infinite runs agree at the silent entry and first differ at position 1.
example : branches.observe (loopState false 0) = [] ∧ branches.observe (loopState true 0) = [] ∧
    branches.observe (loopState false 1) = [Sum.inl false] ∧
    branches.observe (loopState true 1) = [Sum.inl true] := by decide

example : ¬ ConstantTimeSecure system entry final store branches publicVars secretVars .entry := by
  intro secure
  have hobs := ((constantTimeSecure_iff ..).1 secure).2 (loopState false) (loopState true)
    rfl rfl (loop_run false) (loop_run true) (public_agrees _ _ _ _) 1
  exact (by decide : ([Sum.inl false] : List (Bool ⊕ Bool)) ≠ [Sum.inl true]) hobs

end Cslib.Security.InformationFlow.Tests
