/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LTS.OmegaExecution
import CSLibExt.Security.InformationFlow.ObservationalDeterminism

/-! Regression tests for per-location stuttering and prefix comparisons of complete runs. -/

namespace Cslib.Security.InformationFlow.Tests

private abbrev eqClass : Setoid ℕ := ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩

private theorem q_eq (a b : ℕ) : Quotient.mk eqClass a = Quotient.mk eqClass b ↔ a = b :=
  Quotient.eq

-- The three traces from §2.4 specialize to [0,1,2], [0,1], and [0,1,3]. The shorter
-- one is compatible with both longer ones, but the latter disagree at their third value.
private def fork (last : ℕ) : ℕ → Unit → ℕ
  | 0, _ => 0
  | 1, _ => 1
  | _, _ => last

private theorem fork_short (k : ℕ) (hk : k ≠ 1) :
    LocationTracesCompatible (fun _ => eqClass) (fork k) (fork 9) (some 2) (some 1) := by
  apply (locationTracesCompatible_iff ..).2
  intro x i j hi hj
  have hi' : 2 = i := hi
  have hj' : 1 = j := hj
  subst i j
  simp [List.range_succ, fork, List.destutter_cons_cons, q_eq, Ne.symm hk]

example : LocationTracesCompatible (fun _ => eqClass) (fork 2) (fork 9) (some 2) (some 1) ∧
    LocationTracesCompatible (fun _ => eqClass) (fork 9) (fork 3) (some 1) (some 2) ∧
    ¬ LocationTracesCompatible (fun _ => eqClass) (fork 2) (fork 3) (some 2) (some 2) := by
  refine ⟨fork_short 2 (by decide), ?_, ?_⟩
  · apply (locationTracesCompatible_iff ..).2
    intro x i j hi hj
    exact ((locationTracesCompatible_iff ..).1 (fork_short 3 (by decide)) x j i hj hi).symm
  · intro h
    have hp := (locationTracesCompatible_iff ..).1 h () 2 2 rfl rfl
    simp [List.range_succ, fork, List.destutter_cons_cons, List.cons_prefix_cons, q_eq] at hp

-- Project the two locations separately. One schedule writes x first, stutters, writes y, and
-- writes x again. The other writes y first, then x, then y again. The prefix directions differ.
private def xy : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | 1 | 2 => (1, 0)
  | 3 => (1, 1)
  | _ => (2, 1)

private def yx : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (1, 1)
  | _ => (1, 2)

private def atLoc (s : ℕ × ℕ) (x : Bool) : ℕ := if x then s.1 else s.2

private def race : LTS (ℕ × ℕ) Unit := ⟨fun s _ t =>
  (s = (0, 0) ∧ (t = (1, 0) ∨ t = (0, 1))) ∨
  (s = (1, 0) ∧ (t = (1, 0) ∨ t = (1, 1))) ∨
  (s = (0, 1) ∧ t = (1, 1)) ∨
  (s = (1, 1) ∧ (t = (2, 1) ∨ t = (1, 2)))⟩

example : race.Execution (0, 0) [(), (), (), ()] (2, 1) [(0, 0), (1, 0), (1, 0), (1, 1), (2, 1)] ∧
    race.Execution (0, 0) [(), (), ()] (1, 2) [(0, 0), (0, 1), (1, 1), (1, 2)] := by
  exact ⟨.stepL (by simp [race]) (.stepL (by simp [race])
      (.stepL (by simp [race]) (.of_tr (by simp [race])))),
    .stepL (by simp [race]) (.stepL (by simp [race]) (.of_tr (by simp [race])))⟩

-- The change sequences are [0,1,2] vs [0,1] at x and [0,1] vs [0,1,2] at y.
example :
    LocationTracesCompatible (fun _ => eqClass) (atLoc ∘ xy) (atLoc ∘ yx) (some 4) (some 3) := by
  apply (locationTracesCompatible_iff ..).2
  intro x i j hi hj
  have hi' : 4 = i := hi
  have hj' : 3 = j := hj
  subst i j
  cases x <;>
    simp [List.range_succ, xy, yx, atLoc, List.destutter_cons_cons, q_eq]

-- The change from (0,false) to (0,true) is invisible. Collapse classes, not raw values.
private def withSecret (i : ℕ) (_ : Unit) : ℕ × Bool :=
  if i = 0 then (0, false) else if i = 1 then (0, true) else (1, false)

private def withoutSecret (i : ℕ) (_ : Unit) : ℕ × Bool := (i, true)

private abbrev publicPart : Setoid (ℕ × Bool) where
  r a b := a.1 = b.1
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

private theorem publicPart_eq (a b : ℕ × Bool) :
    Quotient.mk publicPart a = Quotient.mk publicPart b ↔ a.1 = b.1 := Quotient.eq

example :
    LocationTracesCompatible (fun _ => publicPart) withSecret withoutSecret (some 2) (some 1) := by
  apply (locationTracesCompatible_iff ..).2
  intro x i j hi hj
  have hi' : 2 = i := hi
  have hj' : 1 = j := hj
  subst i j
  simp [List.range_succ, withSecret, withoutSecret, List.destutter_cons_cons, publicPart_eq,
    List.cons_prefix_cons]

private def store (s : ℕ) (_ : Unit) : ℕ := if s = 4 then 0 else s
private def stutter (_ : ℕ) : ℕ := 0
private def diverge (i : ℕ) : ℕ := if i = 0 then 4 else 2
private def system : LTS ℕ Unit := ⟨fun c _ d =>
  (c = 0 ∧ (d = 0 ∨ d = 1)) ∨ ((c = 4 ∨ c = 2) ∧ d = 2)⟩

private theorem stutter_run : system.OmegaRun stutter :=
  LTS.omegaRun_of_omegaExecution (oss := ⟨stutter⟩) (μs := ⟨fun _ => ()⟩) (fun _ => by
    change system.Tr 0 () 0
    simp [system])

private theorem diverge_run : system.OmegaRun diverge :=
  LTS.omegaRun_of_omegaExecution (oss := ⟨diverge⟩) (μs := ⟨fun _ => ()⟩) (by
    intro i
    change system.Tr (diverge i) () (diverge (i + 1))
    cases i <;> simp [system, diverge])

private theorem one_step : ∃ r : ℕ → ℕ, r 0 = 0 ∧ r 1 = 1 ∧ system.FiniteRun r 1 :=
  LTS.exists_finiteRun_of_mtr (.stepL (by simp [system]) .refl : system.MTr 0 [()] 1)

private theorem collapse_repeat {α : Type*} [DecidableRel (fun a b : α => a ≠ b)]
    (a : α) (n : ℕ) : (List.replicate n a).destutter' (· ≠ ·) a = [a] := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

-- The actual infinite run produces just one distinct class, even though the finite run
-- changes value. A rule demanding that the finite trace always be the shorter one would fail.
example : ∃ r : ℕ → ℕ, system.FiniteRun r 1 ∧ r 0 = stutter 0 ∧ r 1 = 1 ∧
    system.OmegaRun stutter ∧
    LocationTracesCompatible (fun _ => eqClass) (store ∘ r) (store ∘ stutter) (some 1) none := by
  obtain ⟨r, h0, h1, hr⟩ := one_step
  refine ⟨r, hr, h0, h1, stutter_run, (locationTracesCompatible_iff ..).2 ?_⟩
  intro x i j hi _
  have hi' : 1 = i := hi
  subst i
  have hrange : List.range (1 + 1) = [0, 1] := by decide
  simp [hrange, store, h0, h1, stutter, List.map_const', List.replicate_succ,
    List.destutter_cons', collapse_repeat, q_eq]

-- An unconstrained tail must not be read, but the state at index zero must be read.
private def padding (i : ℕ) : ℕ := if i = 0 then 0 else 3

example : system.FiniteRun padding 0 ∧
    LocationTracesCompatible (fun _ => eqClass) (store ∘ padding) (store ∘ stutter) (some 0) none ∧
    ¬ LocationTracesCompatible (fun _ => eqClass) (store ∘ padding) (fun _ _ => 3)
      (some 0) (some 0) := by
  refine ⟨LTS.finiteRun_zero, (locationTracesCompatible_iff ..).2 ?_, fun h => ?_⟩
  · intro x i j hi _
    have hi' : 0 = i := hi
    subst i
    simp [List.range_succ (n := 0), store, padding, stutter, List.map_const',
      List.replicate_succ, List.destutter_cons', collapse_repeat]
  · have hp := (locationTracesCompatible_iff ..).1 h () 0 0 rfl rfl
    simp [List.range_succ, store, padding, List.cons_prefix_cons, q_eq] at hp

private def entryRel (c d : ℕ) : Prop := LowEquiv (fun _ : Unit => true) true (store c) (store d)

-- At the final state of the finite run the value is 1; at the first step of the infinite
-- run it is 2. The distinct starts have low-equivalent stores. Comparing only identical
-- initial configurations or only pairs of the same kind would miss this mismatch.
example : ¬ ObservationallyDeterministic system ({0, 4} : Set ℕ) ({1} : Set ℕ)
    store entryRel (fun _ => eqClass) := by
  intro h
  obtain ⟨r, h0, h1, hr⟩ := one_step
  have he : entryRel (r 0) (diverge 0) := by
    apply lowEquiv_iff.mpr
    intro x _
    simp [store, h0, diverge]
  have hcases := (observationallyDeterministic_iff ..).1 h r diverge
    (by simp [h0]) (by simp [diverge]) he
  have hmix := hcases.2.1 1 hr (by simpa using h1) diverge_run
  have hp := (locationTracesCompatible_iff ..).1 hmix () 1 1 rfl rfl
  simp [List.range_succ, store, h0, h1, diverge, List.destutter_cons_cons,
    q_eq, List.cons_prefix_cons] at hp

-- A stuck state at 1 has a visible value but is not a complete endpoint. The only
-- observable traces of this system are therefore the singleton [0], not [0] and [1].
private def halted : LTS ℕ Unit := ⟨fun _ _ _ => False⟩

private theorem halted_reaches_eq {c d : ℕ} (h : halted.CanReach c d) : c = d := by
  obtain ⟨_, path⟩ := h
  cases path with
  | refl => rfl
  | stepL hstep _ => exact False.elim hstep

private theorem halted_no_omega {r : ℕ → ℕ} (h : halted.OmegaRun r) : False := by
  obtain ⟨_, run⟩ := LTS.omegaExecution_of_omegaRun h
  exact run 0

example : halted.FiniteRun (fun _ => 1) 0 ∧ store 1 () ≠ store 0 () ∧
    ObservationallyDeterministic halted Set.univ ({0} : Set ℕ) store
      (fun _ _ => True) (fun _ => eqClass) := by
  refine ⟨LTS.finiteRun_zero, by decide, (observationallyDeterministic_iff ..).2 ?_⟩
  intro r s _ _ _
  refine ⟨?_, fun _ _ _ hs => (halted_no_omega hs).elim,
    fun _ hr _ _ => (halted_no_omega hr).elim, fun hr _ => (halted_no_omega hr).elim⟩
  intro m n hr hm hs hn
  apply (locationTracesCompatible_iff ..).2
  intro x i j hi hj
  have hi' : m = i := hi
  have hj' : n = j := hj
  subst i j
  have word (t : ℕ → ℕ) (k : ℕ) (ht : halted.FiniteRun t k) (hk : t k = 0) :
      ((List.range (k + 1)).map fun l => Quotient.mk eqClass (store (t l) x)) =
        List.replicate (k + 1) (Quotient.mk eqClass 0) := by
    conv_rhs => rw [← List.length_range (n := k + 1), ← List.map_const']
    apply List.map_congr_left
    intro l hl
    have h₀ := halted_reaches_eq (LTS.finiteRun_canReach ht)
    have hl' := halted_reaches_eq (LTS.finiteRun_canReach
      (LTS.finiteRun_mono ht (Nat.lt_succ_iff.mp (List.mem_range.mp hl))))
    simp [← hl', h₀, hk, store]
  dsimp only [Function.comp_apply]
  rw [word r m hr hm, word s n hs hn]
  simp [List.replicate_succ, List.destutter_cons', collapse_repeat]

-- The reader-facing restriction API preserves the same observation policy when the scheduler
-- permits only self-loops at 0, dropping both writes.
private def restricted : LTS ℕ Unit := ⟨fun c _ d => c = 0 ∧ d = 0⟩

example (h : ObservationallyDeterministic system ({0, 4} : Set ℕ) {1} store entryRel
    (fun _ => eqClass)) :
    ObservationallyDeterministic restricted ({0, 4} : Set ℕ) {1} store entryRel
      (fun _ => eqClass) := by
  apply h.restrict
  intro c a d hstep
  exact Or.inl ⟨hstep.1, Or.inl hstep.2⟩

end Cslib.Security.InformationFlow.Tests
