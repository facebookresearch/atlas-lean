/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.OptimalDeleteFreePlanningDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# OPTIMAL DELETE-FREE PLANNING belongs to NP

An instance `(O, I, G, K)` lists actions `O[j] = (pre, add)`, the initial atoms `I`, the goal atoms
`G` and a bound `K`; it is a yes-instance when some plan of at most `K` actions of `O` takes `I` to
a state containing `G` (`OptimalDeleteFreePlanningFeasible`).

* `exists_nodup_result_eq`: a plan can be shortened to one whose actions are pairwise distinct, so
  that it has at most `|O|` actions, without changing the state it reaches. A repeated action finds
  its add list already present, as states only grow, so leaving out every later repetition changes
  no state.
* A certificate lists the steps of a plan as pairs `(τ, a)`: a time `τ` and a position `a` in `O`.
  The check `check i E` asks for at most `K` steps, each naming an action of `O` whose preconditions
  are in `I` or added by a step of smaller time, and for each goal atom to be in `I` or added by a
  step of time below `K`. Times are only compared, never added, so no arithmetic is needed, and the
  steps need not be distinct.
* `check_sound`: a passing certificate, with its steps sorted by time, is a plan of at most `K`
  actions that reaches every goal atom. `check_complete`: a plan of at most `K` actions passes its
  own certificate, step `t` getting time `t`; for a plan with distinct actions it has at most
  `9 (|x| + 1)²` bits on an encoding `x` (`length_certificateOf_le_of_decode`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates it
  to `check`.
* `optimalDeleteFreePlanning_mem_NP`: OPTIMAL DELETE-FREE PLANNING belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OptimalDeleteFreePlanning

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Short plans -/

private theorem applyAction_eq_some {S S' : Finset ℕ} {o : List ℕ × List ℕ} :
    applyAction S o = some S' ↔ o.1.toFinset ⊆ S ∧ S' = S ∪ o.2.toFinset := by
  unfold applyAction
  split_ifs with h
  · simp only [Option.some.injEq, h, true_and]
    exact eq_comm
  · simp [h]

private theorem result_cons_eq_some {O : List (List ℕ × List ℕ)} {S S' : Finset ℕ}
    {a : Fin O.length} {p : List (Fin O.length)} :
    result O S (a :: p) = some S' ↔
      O[a].1.toFinset ⊆ S ∧ result O (S ∪ O[a].2.toFinset) p = some S' := by
  simp only [result, Option.bind_eq_some_iff, applyAction_eq_some]
  constructor
  · rintro ⟨S₁, ⟨hpre, rfl⟩, h⟩
    exact ⟨hpre, h⟩
  · rintro ⟨hpre, h⟩
    exact ⟨_, ⟨hpre, rfl⟩, h⟩

/-- The plan `p` without the actions of `used` and without repetitions: each action is kept at its
first occurrence. -/
private def shorten {n : ℕ} (used : List (Fin n)) : List (Fin n) → List (Fin n)
  | [] => []
  | a :: p => if a ∈ used then shorten used p else a :: shorten (a :: used) p

/-- Leaving out actions whose add lists are already present changes no state. -/
private theorem result_shorten {O : List (List ℕ × List ℕ)} :
    ∀ (used p : List (Fin O.length)) {S S' : Finset ℕ},
      (∀ a ∈ used, O[a].2.toFinset ⊆ S) → result O S p = some S' →
        result O S (shorten used p) = some S'
  | _, [], _, _, _, h => h
  | used, a :: p, S, S', hu, h => by
    obtain ⟨hpre, h⟩ := result_cons_eq_some.mp h
    by_cases ha : a ∈ used
    · rw [Finset.union_eq_left.mpr (hu a ha)] at h
      simpa only [shorten, ha, ite_true] using result_shorten used p hu h
    · simp only [shorten, ha, ite_false]
      refine result_cons_eq_some.mpr ⟨hpre, result_shorten (a :: used) p ?_ h⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Finset.subset_union_right
      · exact (hu b hb).trans Finset.subset_union_left

private theorem notMem_shorten {n : ℕ} :
    ∀ (used p : List (Fin n)) {b : Fin n}, b ∈ shorten used p → b ∉ used
  | _, [], _, h => by simp [shorten] at h
  | used, a :: p, b, h => by
    by_cases ha : a ∈ used
    · simp only [shorten, ha, ite_true] at h
      exact notMem_shorten used p h
    · simp only [shorten, ha, ite_false, List.mem_cons] at h
      rcases h with rfl | h
      · exact ha
      · exact fun hb => notMem_shorten (a :: used) p h (List.mem_cons_of_mem a hb)

private theorem nodup_shorten {n : ℕ} : ∀ (used p : List (Fin n)), (shorten used p).Nodup
  | _, [] => List.nodup_nil
  | used, a :: p => by
    by_cases ha : a ∈ used
    · simpa only [shorten, ha, ite_true] using nodup_shorten used p
    · simp only [shorten, ha, ite_false]
      exact List.Nodup.cons (fun h => notMem_shorten (a :: used) p h List.mem_cons_self)
        (nodup_shorten _ p)

private theorem length_shorten_le {n : ℕ} :
    ∀ (used p : List (Fin n)), (shorten used p).length ≤ p.length
  | _, [] => le_rfl
  | used, a :: p => by
    by_cases ha : a ∈ used
    · simp only [shorten, ha, ite_true, List.length_cons]
      exact (length_shorten_le used p).trans (Nat.le_succ _)
    · simp only [shorten, ha, ite_false, List.length_cons]
      exact Nat.succ_le_succ (length_shorten_le _ p)

/-- **Delete-free plans can be shortened to distinct actions.** Let $O = (o_0, \dots, o_{m-1})$ be
a list of actions, each a pair $o_j = (\mathrm{pre}(o_j), \mathrm{add}(o_j))$ of lists of natural
numbers, and call a finite set of natural numbers a state. Applying $o_j$ to a state $S$ gives the
state $S \cup \mathrm{add}(o_j)$ when every element of $\mathrm{pre}(o_j)$ lies in $S$, and is
undefined otherwise; a plan, a list $(j_1, \dots, j_n)$ of positions in $O$, is applied from left to
right and is undefined as soon as one of its actions is inapplicable. If a plan $p$ of length $n$
applied to a state $S$ gives the state $S'$, then some plan $q$ whose positions are pairwise
distinct, of length at most $n$ and at most $m$, applied to $S$ also gives $S'$.

Source: derived here. -/
theorem exists_nodup_result_eq {O : List (List ℕ × List ℕ)} {S S' : Finset ℕ}
    {p : List (Fin O.length)} (h : result O S p = some S') :
    ∃ q : List (Fin O.length), q.Nodup ∧ q.length ≤ p.length ∧ q.length ≤ O.length ∧
      result O S q = some S' :=
  ⟨shorten [] p, nodup_shorten [] p, length_shorten_le [] p,
    by simpa using (nodup_shorten [] p).length_le_card, result_shorten [] p (by simp) h⟩

/-! ### The check on decoded instances -/

/-- The certificate: a time `τ` and a position `a` in the action list for each step. -/
private abbrev Certificate := List (ℕ × ℕ)

/-- The atom `f` is in `I`, or is added by the action of a step of `E` with a time below `τ`. -/
private def supported (O : List (List ℕ × List ℕ)) (I : List ℕ) (E : Certificate) (τ f : ℕ) :
    Bool :=
  I.any (fun g => decide (g = f)) ||
    E.any fun e => decide (e.2 < O.length) && decide (e.1 < τ) &&
      (O.getD e.2 ([], [])).2.any fun g => decide (g = f)

/-- The check of a certificate against a decoded instance: at most `K` steps, each naming an action
whose preconditions are supported at its time, and goal atoms supported at time `K`. -/
private def check (i : OptimalDeleteFreePlanningInstance) (E : Certificate) : Bool :=
  !decide (i.2.2.2 < E.length) &&
    E.all (fun e => decide (e.2 < i.1.length) &&
      (i.1.getD e.2 ([], [])).1.all (supported i.1 i.2.1 E e.1)) &&
    i.2.2.1.all (supported i.1 i.2.1 E i.2.2.2)

private theorem supported_eq_true {O : List (List ℕ × List ℕ)} {I : List ℕ} {E : Certificate}
    {τ f : ℕ} :
    supported O I E τ f = true ↔
      f ∈ I ∨ ∃ e ∈ E, e.2 < O.length ∧ e.1 < τ ∧ f ∈ (O.getD e.2 ([], [])).2 := by
  simp [supported, List.any_eq_true, and_assoc]

/-- Steps sorted by time, each with its preconditions in `S` or added by an earlier step, form a
plan from `S` that reaches a state containing every add list of its actions. -/
private theorem run {O : List (List ℕ × List ℕ)} :
    ∀ (L : Certificate) (S : Finset ℕ), L.Pairwise (fun e e' => e.1 ≤ e'.1) →
      (∀ e ∈ L, e.2 < O.length) →
      (∀ e ∈ L, ∀ f ∈ (O.getD e.2 ([], [])).1, f ∈ S ∨
        ∃ e' ∈ L, e'.1 < e.1 ∧ f ∈ (O.getD e'.2 ([], [])).2) →
      ∃ p : List (Fin O.length), p.length = L.length ∧ ∃ S', result O S p = some S' ∧
        S ⊆ S' ∧ ∀ e ∈ L, (O.getD e.2 ([], [])).2.toFinset ⊆ S'
  | [], S, _, _, _ => ⟨[], rfl, S, rfl, subset_refl _, by simp⟩
  | e :: L, S, hpw, hlt, hsup => by
    obtain ⟨hle, hpw⟩ := List.pairwise_cons.mp hpw
    have he := hlt e List.mem_cons_self
    have hget : O[(⟨e.2, he⟩ : Fin O.length)] = O.getD e.2 ([], []) :=
      (List.getD_eq_getElem _ _ he).symm
    have hpre : (O.getD e.2 ([], [])).1.toFinset ⊆ S := by
      intro f hf
      rcases hsup e List.mem_cons_self f (List.mem_toFinset.mp hf) with h | ⟨e', he', hlt', -⟩
      · exact h
      · rcases List.mem_cons.mp he' with rfl | he'
        · exact absurd hlt' (lt_irrefl _)
        · exact absurd hlt' (not_lt.mpr (hle e' he'))
    obtain ⟨p, hp, S', hres, hsub, hadd⟩ := run L (S ∪ (O.getD e.2 ([], [])).2.toFinset) hpw
      (fun e' he' => hlt e' (List.mem_cons_of_mem _ he'))
      (fun e'' he'' f hf => by
        rcases hsup e'' (List.mem_cons_of_mem _ he'') f hf with h | ⟨e', he', hlt', hf'⟩
        · exact Or.inl (Finset.mem_union_left _ h)
        · rcases List.mem_cons.mp he' with rfl | he'
          · exact Or.inl (Finset.mem_union_right _ (List.mem_toFinset.mpr hf'))
          · exact Or.inr ⟨e', he', hlt', hf'⟩)
    refine ⟨⟨e.2, he⟩ :: p, by simp [hp], S', ?_, ?_, ?_⟩
    · rw [result_cons_eq_some, hget]
      exact ⟨hpre, hres⟩
    · exact Finset.subset_union_left.trans hsub
    · intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact Finset.subset_union_right.trans hsub
      · exact hadd e' he'

/-- **Soundness.** A passing certificate gives a plan of at most `K` actions that reaches the
goals. -/
private theorem check_sound {i : OptimalDeleteFreePlanningInstance} {E : Certificate}
    (h : check i E = true) : OptimalDeleteFreePlanningFeasible i := by
  obtain ⟨O, I, G, K⟩ := i
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hK, hE⟩, hG⟩ := h
  let L := E.mergeSort fun e e' => decide (e.1 ≤ e'.1)
  have hperm : L.Perm E := List.mergeSort_perm _ _
  have hpw : L.Pairwise fun e e' => e.1 ≤ e'.1 :=
    (List.pairwise_mergeSort (le := fun e e' : ℕ × ℕ => decide (e.1 ≤ e'.1))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) E).imp
      (fun h => by simpa using h)
  obtain ⟨p, hp, S', hres, hsub, hadd⟩ := run (O := O) L I.toFinset hpw
    (fun e he => (hE e (hperm.mem_iff.mp he)).1)
    (fun e he f hf => by
      rcases supported_eq_true.mp ((hE e (hperm.mem_iff.mp he)).2 f hf) with h |
        ⟨e', he', -, hlt', hf'⟩
      · exact Or.inl (List.mem_toFinset.mpr h)
      · exact Or.inr ⟨e', hperm.mem_iff.mpr he', hlt', hf'⟩)
  refine ⟨p, by rw [hp, hperm.length_eq]; exact hK, S', hres, fun g hg => ?_⟩
  rcases supported_eq_true.mp (hG g (List.mem_toFinset.mp hg)) with h | ⟨e', he', -, -, hf'⟩
  · exact hsub (List.mem_toFinset.mpr h)
  · exact hadd e' (hperm.mem_iff.mpr he') (List.mem_toFinset.mpr hf')

/-- The certificate of a plan: the step at position `t` of the plan gets time `t₀ + t`. -/
private def certificateOf {n : ℕ} : List (Fin n) → ℕ → Certificate
  | [], _ => []
  | a :: p, t => (t, (a : ℕ)) :: certificateOf p (t + 1)

private theorem length_certificateOf {n : ℕ} :
    ∀ (p : List (Fin n)) (t : ℕ), (certificateOf p t).length = p.length
  | [], _ => rfl
  | a :: p, t => by simp [certificateOf, length_certificateOf p (t + 1)]

private theorem mem_certificateOf {n : ℕ} :
    ∀ {p : List (Fin n)} {t : ℕ} {e : ℕ × ℕ}, e ∈ certificateOf p t →
      t ≤ e.1 ∧ e.1 < t + p.length ∧ e.2 < n
  | [], _, _, h => by simp [certificateOf] at h
  | a :: p, t, e, h => by
    simp only [certificateOf, List.mem_cons] at h
    rcases h with rfl | h
    · simp only [List.length_cons, le_refl, true_and]
      exact ⟨by omega, a.isLt⟩
    · have := mem_certificateOf h
      simp only [List.length_cons]
      omega

/-- Along a plan, each precondition is in the initial state or added by an earlier step, and so is
each atom of the final state. -/
private theorem certificateOf_spec {O : List (List ℕ × List ℕ)} :
    ∀ {p : List (Fin O.length)} {S S' : Finset ℕ} (t : ℕ), result O S p = some S' →
      (∀ e ∈ certificateOf p t, ∀ f ∈ (O.getD e.2 ([], [])).1, f ∈ S ∨
        ∃ e' ∈ certificateOf p t, e'.1 < e.1 ∧ f ∈ (O.getD e'.2 ([], [])).2) ∧
      (∀ g ∈ S', g ∈ S ∨
        ∃ e' ∈ certificateOf p t, e'.1 < t + p.length ∧ g ∈ (O.getD e'.2 ([], [])).2)
  | [], S, S', _, h => by
    have hS : S' = S := (Option.some.inj h).symm
    subst hS
    exact ⟨by simp [certificateOf], fun g hg => Or.inl hg⟩
  | a :: p, S, S', t, h => by
    obtain ⟨hpre, h⟩ := result_cons_eq_some.mp h
    have hget : O.getD (a : ℕ) ([], []) = O[a] := List.getD_eq_getElem _ _ a.isLt
    obtain ⟨ih₁, ih₂⟩ := certificateOf_spec (t + 1) h
    refine ⟨fun e he f hf => ?_, fun g hg => ?_⟩
    · simp only [certificateOf, List.mem_cons] at he
      rcases he with rfl | he
      · rw [hget] at hf
        exact Or.inl (hpre (List.mem_toFinset.mpr hf))
      · have ht := (mem_certificateOf he).1
        rcases ih₁ e he f hf with h | ⟨e', he', hlt, hf'⟩
        · rcases Finset.mem_union.mp h with h | h
          · exact Or.inl h
          · refine Or.inr ⟨(t, a), List.mem_cons_self, by simp only; omega, ?_⟩
            rw [hget]
            exact List.mem_toFinset.mp h
        · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hlt, hf'⟩
    · rcases ih₂ g hg with h | ⟨e', he', hlt, hf'⟩
      · rcases Finset.mem_union.mp h with h | h
        · exact Or.inl h
        · refine Or.inr ⟨(t, a), List.mem_cons_self, by simp, ?_⟩
          rw [hget]
          exact List.mem_toFinset.mp h
      · refine Or.inr ⟨e', List.mem_cons_of_mem _ he', ?_, hf'⟩
        simp only [List.length_cons]
        omega

/-- **Completeness.** A plan of at most `K` actions that reaches the goals passes its own
certificate. -/
private theorem check_complete {O : List (List ℕ × List ℕ)} {I G : List ℕ} {K : ℕ}
    {q : List (Fin O.length)} {S : Finset ℕ} (hres : result O I.toFinset q = some S)
    (hG : G.toFinset ⊆ S) (hK : q.length ≤ K) :
    check (O, I, G, K) (certificateOf q 0) = true := by
  obtain ⟨hpre, hgoal⟩ := certificateOf_spec 0 hres
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, decide_eq_true_eq, length_certificateOf]
  refine ⟨⟨hK, fun e he => ⟨(mem_certificateOf he).2.2, fun f hf => ?_⟩⟩, fun g hg => ?_⟩
  · rw [supported_eq_true]
    rcases hpre e he f hf with h | ⟨e', he', hlt, hf'⟩
    · exact Or.inl (List.mem_toFinset.mp h)
    · exact Or.inr ⟨e', he', (mem_certificateOf he').2.2, hlt, hf'⟩
  · rw [supported_eq_true]
    rcases hgoal g (hG (List.mem_toFinset.mpr hg)) with h | ⟨e', he', hlt, hf'⟩
    · exact Or.inl (List.mem_toFinset.mp h)
    · exact Or.inr ⟨e', he', (mem_certificateOf he').2.2, by omega, hf'⟩

/-! ### The check on raw bit strings -/

/-- An atom `y` equal to the atom `c`, read on `delimit c ++ y`. -/
private def eqRaw (c y : List Bool) : Bool :=
  decide (decodeNat y = decodeNat c)

/-- A step `e` with a time below `τ` whose action adds the atom `f`, read on
`delimit (delimit f ++ delimit τ ++ O) ++ e`. -/
private def stepAddsRaw (c e : List Bool) : Bool :=
  frameLt (afterFrame e) (afterFrame (afterFrame c)) &&
    decide (decodeNat (firstFrame e) < decodeNat (firstFrame (afterFrame c))) &&
    anyF eqRaw (firstFrame c) (afterFrame (frameAt (afterFrame e) (afterFrame (afterFrame c))))

/-- `supported O I E τ f`, read on `delimit (delimit τ ++ delimit O ++ delimit I ++ E) ++ f`. -/
private def supportedRaw (c f : List Bool) : Bool :=
  anyF eqRaw f (firstFrame (afterFrame (afterFrame c))) ||
    anyF stepAddsRaw (delimit f ++ (delimit (firstFrame c) ++ firstFrame (afterFrame c)))
      (afterFrame (afterFrame (afterFrame c)))

/-- A step `e` of a certificate `E`, read on `delimit (delimit O ++ delimit I ++ E) ++ e`. -/
private def stepOkRaw (c e : List Bool) : Bool :=
  frameLt (afterFrame e) (firstFrame c) &&
    allF supportedRaw (delimit (firstFrame e) ++ c)
      (firstFrame (frameAt (afterFrame e) (firstFrame c)))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  !frameLt (afterFrame (afterFrame (afterFrame x))) w &&
    allF stepOkRaw (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ w)) w &&
    allF supportedRaw (delimit (afterFrame (afterFrame (afterFrame x))) ++
        (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ w)))
      (firstFrame (afterFrame (afterFrame x)))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := OptimalDeleteFreePlanningInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem anyF_eqRaw_eq (c : List Bool) {y : List Bool} {l : List ℕ}
    (hy : bitDecode y = some l) : anyF eqRaw c y = l.any fun g => decide (g = decodeNat c) := by
  rw [anyF_decode hy]
  intro b g hb
  rw [eqRaw, decodeNat_eq_of_decode hb]

private theorem stepAddsRaw_eq (f τ Ow e : List Bool) {O : List (List ℕ × List ℕ)}
    {st : ℕ × ℕ} (hO : bitDecode Ow = some O) (he : bitDecode e = some st) :
    stepAddsRaw (delimit f ++ (delimit τ ++ Ow)) e =
      (decide (st.2 < O.length) && decide (st.1 < decodeNat τ) &&
        (O.getD st.2 ([], [])).2.any fun g => decide (g = decodeNat f)) := by
  obtain ⟨t, a⟩ := st
  obtain ⟨ht, ha⟩ := decode_pair_fields he
  simp only [stepAddsRaw, firstFrame_delimit, afterFrame_delimit, frameLt_decode hO,
    decodeNat_eq_of_decode ht, decodeNat_eq_of_decode ha]
  by_cases hlt : a < O.length
  · have hr : bitDecode (frameAt (afterFrame e) Ow) = some (O.getD a ([], [])) := by
      have h := frameAt_decode hO (j := afterFrame e) (by rwa [decodeNat_eq_of_decode ha])
      simp only [decodeNat_eq_of_decode ha] at h
      rw [List.getD_eq_getElem _ _ hlt]
      exact h
    generalize O.getD a ([], []) = o at hr ⊢
    obtain ⟨pre, add⟩ := o
    rw [anyF_eqRaw_eq _ (decode_pair_fields hr).2]
  · simp [hlt]

private theorem supportedRaw_eq (τ Ow Iw Ew f : List Bool) {O : List (List ℕ × List ℕ)}
    {I : List ℕ} {E : Certificate} (hO : bitDecode Ow = some O) (hI : bitDecode Iw = some I)
    (hE : bitDecode Ew = some E) :
    supportedRaw (delimit τ ++ (delimit Ow ++ (delimit Iw ++ Ew))) f =
      supported O I E (decodeNat τ) (decodeNat f) := by
  simp only [supportedRaw, supported, firstFrame_delimit, afterFrame_delimit,
    anyF_eqRaw_eq _ hI]
  rw [anyF_decode hE (fun e st he => stepAddsRaw_eq f τ Ow e hO he)]

private theorem stepOkRaw_eq (Ow Iw Ew e : List Bool) {O : List (List ℕ × List ℕ)}
    {I : List ℕ} {E : Certificate} {st : ℕ × ℕ} (hO : bitDecode Ow = some O)
    (hI : bitDecode Iw = some I) (hE : bitDecode Ew = some E) (he : bitDecode e = some st) :
    stepOkRaw (delimit Ow ++ (delimit Iw ++ Ew)) e =
      (decide (st.2 < O.length) && (O.getD st.2 ([], [])).1.all (supported O I E st.1)) := by
  obtain ⟨t, a⟩ := st
  obtain ⟨ht, ha⟩ := decode_pair_fields he
  simp only [stepOkRaw, firstFrame_delimit, frameLt_decode hO, decodeNat_eq_of_decode ha]
  by_cases hlt : a < O.length
  · have hr : bitDecode (frameAt (afterFrame e) Ow) = some (O.getD a ([], [])) := by
      have h := frameAt_decode hO (j := afterFrame e) (by rwa [decodeNat_eq_of_decode ha])
      simp only [decodeNat_eq_of_decode ha] at h
      rw [List.getD_eq_getElem _ _ hlt]
      exact h
    generalize O.getD a ([], []) = o at hr ⊢
    obtain ⟨pre, add⟩ := o
    rw [allF_decode (decode_pair_fields hr).1 (fun f g hf => by
      rw [supportedRaw_eq _ Ow Iw Ew f hO hI hE, decodeNat_eq_of_decode ht,
        decodeNat_eq_of_decode hf])]
  · simp [hlt]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : OptimalDeleteFreePlanningInstance}
    {E : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some E) :
    checkRaw x w = check i E := by
  obtain ⟨O, I, G, K⟩ := i
  obtain ⟨hO, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hI, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hG, hK⟩ := decode_pair_fields hx₂
  simp only [checkRaw, check, frameLt_decode hw, decodeNat_eq_of_decode hK]
  rw [allF_decode hw (fun e st he => stepOkRaw_eq _ _ w e hO hI hw he),
    allF_decode hG (fun f g hf => by
      rw [supportedRaw_eq _ _ _ w f hO hI hw, decodeNat_eq_of_decode hK,
        decodeNat_eq_of_decode hf])]

private theorem verify_of_decode {x w : List Bool} {i : OptimalDeleteFreePlanningInstance}
    {E : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some E) :
    verify (x, w) = check i E := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := OptimalDeleteFreePlanningInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hEq : IsPolyTime fun s => eqRaw (firstFrame s) (afterFrame s) := polyNatEq hA hF
  have hAdds : IsPolyTime fun s => stepAddsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and
      (polyFrameLt (hA.comp hA) ((hF.comp hA).comp hA))
      (polyNatLt (hA.comp hF) ((hF.comp hA).comp hF)))
      (polyAnyF hEq (hF.comp hF) ((polyFrameAt (hA.comp hA) ((hF.comp hA).comp hA)).comp hA))
  have hSupp : IsPolyTime fun s => supportedRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyAnyF hEq hA (((hF.comp hA).comp hA).comp hF))
      (polyAnyF hAdds (polyPack hA (polyPack (hF.comp hF) ((hF.comp hA).comp hF)))
        (((hF.comp hA).comp hA).comp hA))
  have hStep : IsPolyTime fun s => stepOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt (hA.comp hA) (hF.comp hF))
      (polyAllF hSupp (polyPack (hA.comp hF) hF)
        ((polyFrameAt (hA.comp hA) (hF.comp hF)).comp hF))
  have hO := hX.comp hF
  have hI := (hX.comp hA).comp hF
  have hG := ((hX.comp hA).comp hA).comp hF
  have hK := ((hX.comp hA).comp hA).comp hA
  exact combine Bool.and (combine Bool.and (polyNotB (polyFrameLt hK hW))
      (polyAllF hStep (polyPack hO (polyPack hI hW)) hW))
    (polyAllF hSupp (polyPack hK (polyPack hO (polyPack hI hW))) hG)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hlist := polyDecodable_list polyDecodable_nat
  have hinst : PolyDecodable OptimalDeleteFreePlanningInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod hlist hlist))
      (polyDecodable_prod hlist (polyDecodable_prod hlist polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_encode_le (E : Certificate) (b : ℕ) (h : ∀ e ∈ E, e.1 ≤ b ∧ e.2 ≤ b) :
    (bitEncode E).length ≤ E.length * (6 * b + 3) := by
  induction E with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons e E ih =>
    have he := h e List.mem_cons_self
    have hE := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
    have h₁ : e.1.size ≤ b := Nat.size_le.mpr (lt_of_le_of_lt he.1 Nat.lt_two_pow_self)
    have h₂ : e.2.size ≤ b := Nat.size_le.mpr (lt_of_le_of_lt he.2 Nat.lt_two_pow_self)
    change (delimit (bitEncode e) ++ bitEncode E).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul]
    omega

/-- An encoding lists at most as many actions as it has bits. -/
private theorem length_actions_le_of_decode {x : List Bool} {i : OptimalDeleteFreePlanningInstance}
    (hx : bitDecode x = some i) : i.1.length ≤ x.length := by
  obtain ⟨O, rest⟩ := i
  obtain ⟨Op, r, rfl, hOp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have h := sum_le_of_decode (fun _ : List ℕ × List ℕ => 1) (fun b o hb => by
    obtain ⟨p, r', rfl, -, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hb
    simp only [List.length_append, length_delimit]
    omega) hOp
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h
  simp only [List.length_append, length_delimit]
  omega

/-- **The certificate is short.** The certificate of a plan with at most `|O|` actions is at most
`9 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certificateOf_le_of_decode {x : List Bool}
    {i : OptimalDeleteFreePlanningInstance} (hx : bitDecode x = some i)
    {q : List (Fin i.1.length)} (hq : q.length ≤ i.1.length) :
    (bitEncode (certificateOf q 0)).length ≤ 9 * (x.length + 1) ^ 2 := by
  have hO := length_actions_le_of_decode hx
  have h := length_encode_le (certificateOf q 0) x.length (fun e he => by
    have := mem_certificateOf he
    omega)
  rw [length_certificateOf] at h
  have h' : q.length * (6 * x.length + 3) ≤ x.length * (6 * x.length + 3) :=
    Nat.mul_le_mul_right _ (hq.trans hO)
  nlinarith

/-- **OPTIMAL DELETE-FREE PLANNING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem optimalDeleteFreePlanning_mem_NP :
    optimalDeleteFreePlanningDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 9 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := OptimalDeleteFreePlanningInstance) x with
  | none => simp [optimalDeleteFreePlanningDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [optimalDeleteFreePlanningDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨p, hp, S, hres, hG⟩
      obtain ⟨q, -, hqp, hqO, hq⟩ := exists_nodup_result_eq hres
      refine ⟨bitEncode (certificateOf q 0), ?_, ?_⟩
      · simpa using length_certificateOf_le_of_decode hx hqO
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        obtain ⟨O, I, G, K⟩ := i
        exact check_complete hq hG (hqp.trans hp)
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some E =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.OptimalDeleteFreePlanning
