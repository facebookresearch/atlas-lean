/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
public import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import Mathlib.Data.Set.Finite.List

/-!
# Fueled polynomial-time verifiers

A language is in `NP` as soon as it has a polynomial-time verifier `R (x, w)` for certificates
`w` of polynomial length. This module builds such verifiers without writing a machine.

* `Rep g` says that a function `g : α → β` between types with canonical bitstring encodings has a
  *raw implementation*: a polynomial-time map of bit strings sending the encoding of each `a` to
  the encoding of `g a`. It is closed under composition, pairing, projections, `cons`,
  conditionals and case analysis on lists; any function whose arguments have encodings of bounded
  length has one. `Rep.isPolyTime` turns a raw implementation into `IsPolyTime g`.
* `mem_NP_of_fueled` is the NP-membership criterion for a *fueled step machine*: the certificate
  carries padding ("fuel"), and the verifier runs a polynomial-time step function for as many steps
  as the encoding of the initial state is long, which `IsPolyTime.iterate` makes polynomial-time.
  Padding the certificate pays for loops that are nested deeper than the input is long.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.Fueled

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan


theorem isPolyTime_id : IsPolyTime (id : List Bool → List Bool) := by
  have := polyScan (Q := Unit) (fun _ b => ((), [b])) (fun _ => []) ()
  convert this using 1
  funext x
  induction x with
  | nil => rfl
  | cons b x ih => rw [id_eq] at ih ⊢; simp only [scan, List.singleton_append]; rw [← ih]

theorem scan_const_output {Q : Type} (q : Q) (finish : Q → List Bool) (x : List Bool) :
    scan (fun q _ => (q, [])) finish q x = finish q := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [scan, ih]

theorem isPolyTime_const (c : List Bool) : IsPolyTime (fun _ : List Bool => c) := by
  have := polyScan (Q := Unit) (fun _ _ => ((), [])) (fun _ => c) ()
  convert this using 1
  funext x
  rw [scan_const_output]

theorem bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

theorem bitEncode_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl

theorem bitEncode_nil {α : Type} [BitstringEncoding α] : bitEncode ([] : List α) = [] := rfl

theorem bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl

/-- A raw implementation of `g`: a polynomial-time bit-string function that maps the encoding of
each `a` to the encoding of `g a`. -/
def Rep {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (g : α → β) : Prop :=
  ∃ F : List Bool → List Bool, IsPolyTime F ∧ ∀ a, F (bitEncode a) = bitEncode (g a)

namespace Rep
variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

theorem isPolyTime {g : α → β} (h : Rep g) : IsPolyTime g :=
  let ⟨_, hF, he⟩ := h
  polyEncoded hF he

theorem id : Rep (fun a : α => a) := ⟨_root_.id, Fueled.isPolyTime_id, fun _ => rfl⟩

theorem comp {f : α → β} {g : β → γ} (hf : Rep f) (hg : Rep g) : Rep (fun a => g (f a)) := by
  obtain ⟨F, hF, hFe⟩ := hf
  obtain ⟨G, hG, hGe⟩ := hg
  exact ⟨G ∘ F, hF.comp hG, fun a => by simp [hFe, hGe]⟩

theorem const (c : β) : Rep (fun _ : α => c) :=
  ⟨fun _ => bitEncode c, isPolyTime_const _, fun _ => rfl⟩

theorem pair {f : α → β} {g : α → γ} (hf : Rep f) (hg : Rep g) :
    Rep (fun a => (f a, g a)) := by
  obtain ⟨F, hF, hFe⟩ := hf
  obtain ⟨G, hG, hGe⟩ := hg
  refine ⟨fun x => delimit (F x) ++ G x, polyAppend (hF.comp polyDelimit) hG, fun a => ?_⟩
  simp [hFe, hGe, bitEncode_pair]


theorem fst : Rep (fun p : α × β => p.1) :=
  ⟨field true false, polyField true false, by
    rintro ⟨a, b⟩; simp [bitEncode_pair, field_delimit]⟩

theorem snd : Rep (fun p : α × β => p.2) :=
  ⟨field false true, polyField false true, by
    rintro ⟨a, b⟩; simp [bitEncode_pair, field_delimit]⟩

theorem cons : Rep (fun p : α × List α => p.1 :: p.2) :=
  ⟨_root_.id, Fueled.isPolyTime_id, by
    rintro ⟨a, l⟩; simp [bitEncode_cons, bitEncode_pair]⟩


/-- Any function whose arguments have encodings of bounded length has a raw implementation: a
finite-state scan buffers the input and applies the function at the end. -/
theorem ofBounded (g : α → β) (B : ℕ) (hB : ∀ a : α, (bitEncode a).length ≤ B) : Rep g := by
  classical
  let Q := {l : List Bool // l.length ≤ B}
  have : Finite Q := (List.finite_length_le Bool B).to_subtype
  let step : Q → Bool → Q × List Bool := fun q b =>
    (if h : q.1.length < B then
      ⟨q.1 ++ [b], by simp only [List.length_append, List.length_singleton]; omega⟩
    else q, [])
  let finish : Q → List Bool := fun q =>
    match bitDecode (α := α) q.1 with
    | some a => bitEncode (g a)
    | none => []
  have key : ∀ (l acc : List Bool) (h : (acc ++ l).length ≤ B) (hq : acc.length ≤ B),
      scan step finish ⟨acc, hq⟩ l = finish ⟨acc ++ l, h⟩ := by
    intro l
    induction l with
    | nil => intro acc h hq; simp [scan]
    | cons b l ih =>
      intro acc h hq
      have hlt : acc.length < B := by simp at h; omega
      have h2 : (acc ++ [b] ++ l).length ≤ B := by simpa using h
      simp only [scan, step, hlt, dite_true, List.nil_append]
      rw [ih (acc ++ [b]) h2 (by simp; omega)]
      simp
  refine ⟨scan step finish ⟨[], Nat.zero_le _⟩, polyScan _ _ _, fun a => ?_⟩
  have h := hB a
  rw [key (bitEncode a) [] (by simpa using h) (Nat.zero_le _)]
  simp [finish]

end Rep

/-- One transition of the gate automaton: skip the three bits of the flag frame `delimit [b]`,
remembering whether `b = keep`, then copy or drop the rest. -/
def gateStep (keep : Bool) : Fin 4 × Bool → Bool → (Fin 4 × Bool) × List Bool
  | (0, z), _ => ((1, z), [])
  | (1, _), bit => ((2, bit), [])
  | (2, b), _ => ((3, decide (b = keep)), [])
  | (3, true), bit => ((3, true), [bit])
  | (_, f), _ => ((3, f), [])

/-- Keep the data after a flag frame `delimit [b]` when `b = keep`, else drop it. -/
def gate (keep : Bool) : List Bool → List Bool :=
  scan (gateStep keep) (fun _ => []) (0, false)

theorem gate_pass (keep f : Bool) (y : List Bool) :
    scan (gateStep keep) (fun _ => []) (3, f) y = if f then y else [] := by
  induction y with
  | nil => cases f <;> rfl
  | cons c y ih =>
    cases f
    · simpa [scan, gateStep] using ih
    · simp [scan, gateStep, ih]

theorem gate_delimit (keep b : Bool) (y : List Bool) :
    gate keep (delimit [b] ++ y) = if b = keep then y else [] := by
  have h1 : gate keep (delimit [b] ++ y) =
      scan (gateStep keep) (fun _ => []) (3, decide (b = keep)) y := by
    cases b <;> cases keep <;> rfl
  rw [h1, gate_pass]
  cases b <;> cases keep <;> rfl

theorem isPolyTime_gate (keep : Bool) : IsPolyTime (gate keep) := polyScan _ _ _


/-- First bit is `false`: the first frame is empty, i.e. the leading list is empty. -/
def nilFlag : List Bool → List Bool :=
  scan (Q := Bool × Bool)
    (fun q bit => if q.1 then (q, []) else ((true, decide (bit = false)), []))
    (fun q => [q.2]) (false, false)

theorem nilFlag_eq (l : List Bool) :
    nilFlag l = [decide (l.head? = some false)] := by
  cases l with
  | nil => rfl
  | cons b l =>
    have h : ∀ (f : Bool) (l : List Bool),
        scan (Q := Bool × Bool)
          (fun q bit => if q.1 then (q, []) else ((true, decide (bit = false)), []))
          (fun q => [q.2]) (true, f) l = [f] := by
      intro f l
      induction l with
      | nil => rfl
      | cons c l ih => simpa [scan] using ih
    simpa [nilFlag, scan] using h (decide (b = false)) l

theorem isPolyTime_nilFlag : IsPolyTime nilFlag := polyScan _ _ _

namespace Rep
variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

theorem cond {c : α → Bool} {f g : α → β} (hc : Rep c) (hf : Rep f) (hg : Rep g) :
    Rep (fun a => if c a then f a else g a) := by
  obtain ⟨C, hC, hCe⟩ := hc
  obtain ⟨F, hF, hFe⟩ := hf
  obtain ⟨G, hG, hGe⟩ := hg
  refine ⟨fun x => gate true (delimit (C x) ++ F x) ++ gate false (delimit (C x) ++ G x),
    polyAppend ((polyAppend (hC.comp polyDelimit) hF).comp (isPolyTime_gate true))
      ((polyAppend (hC.comp polyDelimit) hG).comp (isPolyTime_gate false)), fun a => ?_⟩
  have h1 : delimit (C (bitEncode a)) = delimit [c a] := by rw [hCe, bitEncode_bool]
  simp only []
  rw [h1, gate_delimit, gate_delimit, hFe, hGe]
  cases c a <;> simp

theorem delimit_ne_nil (l : List Bool) : delimit l ≠ [] := by
  cases l <;> simp [delimit]

theorem bitEncode_eq_nil_iff (l : List α) : bitEncode l = [] ↔ l = [] := by
  cases l with
  | nil => simp [bitEncode_nil]
  | cons a t => rw [bitEncode_cons]; simp [delimit_ne_nil]

theorem nilFlag_enc' (a : α) (b : β) :
    nilFlag (bitEncode (a, b)) = [decide (bitEncode a = [])] := by
  rw [nilFlag_eq, bitEncode_pair]
  by_cases h : bitEncode a = []
  · simp [h, delimit]
  · obtain ⟨c, rest, hcr⟩ := List.exists_cons_of_ne_nil h
    rw [hcr]
    simp [delimit, hcr] at h ⊢

theorem nilFlag_enc (l : List α) (b : β) :
    nilFlag (bitEncode (l, b)) = [l.isEmpty] := by
  rw [nilFlag_enc']
  cases l <;> simp [bitEncode_eq_nil_iff]

/-- Whether the encoding of the first component is empty. -/
theorem isEmptyEnc : Rep (fun p : α × β => decide (bitEncode p.1 = [])) :=
  ⟨nilFlag, isPolyTime_nilFlag, by rintro ⟨a, b⟩; rw [nilFlag_enc', bitEncode_bool]⟩

theorem isNil : Rep (fun p : List α × β => p.1.isEmpty) :=
  ⟨nilFlag, isPolyTime_nilFlag, by rintro ⟨l, b⟩; rw [nilFlag_enc, bitEncode_bool]⟩

theorem bitEncode_append (l₁ l₂ : List α) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  induction l₁ with
  | nil => simp [bitEncode_nil]
  | cons a t ih => simp [bitEncode_cons, ih]

theorem bitEncode_singleton (a : α) : bitEncode [a] = delimit (bitEncode a) := by
  simp [bitEncode_cons, bitEncode_nil]

/-- Concatenating two lists. -/
theorem append : Rep (fun p : List α × List α => p.1 ++ p.2) :=
  ⟨fun x => field true false x ++ field false true x,
    polyAppend (polyField true false) (polyField false true), by
      rintro ⟨l₁, l₂⟩
      simp [bitEncode_pair, bitEncode_append, field_delimit]⟩

/-- Appending one element at the end of a list. -/
theorem snoc : Rep (fun p : α × List α => p.2 ++ [p.1]) :=
  ⟨fun x => field false true x ++ delimit (field true false x),
    polyAppend (polyField false true) ((polyField true false).comp polyDelimit), by
      rintro ⟨a, l⟩
      simp [bitEncode_pair, bitEncode_append, bitEncode_singleton, field_delimit]⟩

theorem listCase {g0 : β → γ} {g1 : α × List α × β → γ} (h0 : Rep g0) (h1 : Rep g1) :
    Rep (fun p : List α × β => match p.1 with | [] => g0 p.2 | a :: t => g1 (a, t, p.2)) := by
  obtain ⟨F0, hF0, hF0e⟩ := h0
  obtain ⟨F1, hF1, hF1e⟩ := h1
  have hP1 := polyField true false
  have hP2 := polyField false true
  refine ⟨fun S => gate true (delimit (nilFlag S) ++ F0 (field false true S)) ++
      gate false (delimit (nilFlag S) ++ F1 (delimit (field true false (field true false S)) ++
        (delimit (field false true (field true false S)) ++ field false true S))), ?_, ?_⟩
  · refine polyAppend
      ((polyAppend (isPolyTime_nilFlag.comp polyDelimit) (hP2.comp hF0)).comp (isPolyTime_gate
          true))
      ((polyAppend (isPolyTime_nilFlag.comp polyDelimit)
        ((polyAppend ((hP1.comp hP1).comp polyDelimit)
          (polyAppend ((hP1.comp hP2).comp polyDelimit) hP2)).comp hF1)).comp (isPolyTime_gate
              false))
  · rintro ⟨l, b⟩
    simp only []
    rw [nilFlag_enc]
    cases l with
    | nil =>
      have hS : bitEncode (([] : List α), b) = delimit [] ++ bitEncode b := by
        rw [bitEncode_pair, bitEncode_nil]
      rw [hS]
      have e1 : field true false (delimit [] ++ bitEncode b) = [] := by
        rw [field_delimit]; simp
      have e2 : field false true (delimit [] ++ bitEncode b) = bitEncode b := by
        rw [field_delimit]; simp
      rw [e2, e1]
      simp only [List.isEmpty_nil]
      rw [gate_delimit, gate_delimit, hF0e]
      simp
    | cons a t =>
      have hS : bitEncode (a :: t, b) =
          delimit (delimit (bitEncode a) ++ bitEncode t) ++ bitEncode b := by
        rw [bitEncode_pair, bitEncode_cons]
      rw [hS]
      have e1 : field true false (delimit (delimit (bitEncode a) ++ bitEncode t) ++ bitEncode b)
          = delimit (bitEncode a) ++ bitEncode t := by rw [field_delimit]; simp
      have e2 : field false true (delimit (delimit (bitEncode a) ++ bitEncode t) ++ bitEncode b)
          = bitEncode b := by rw [field_delimit]; simp
      have e3 : field true false (delimit (bitEncode a) ++ bitEncode t) = bitEncode a := by
        rw [field_delimit]; simp
      have e4 : field false true (delimit (bitEncode a) ++ bitEncode t) = bitEncode t := by
        rw [field_delimit]; simp
      rw [e1, e2, e3, e4]
      simp only [List.isEmpty_cons]
      rw [gate_delimit, gate_delimit]
      have h := hF1e (a, t, b)
      rw [bitEncode_pair, bitEncode_pair] at h
      simp [h]

/-- Case analysis on a list that is a function of a context. -/
theorem listCase' {δ : Type} [BitstringEncoding δ] {l : δ → List α} {g0 : δ → γ}
    {g1 : α × List α × δ → γ} (hl : Rep l) (h0 : Rep g0) (h1 : Rep g1) :
    Rep (fun d => match l d with | [] => g0 d | a :: t => g1 (a, t, d)) :=
  Rep.comp (Rep.pair hl Rep.id) (Rep.listCase (β := δ) h0 h1)

/-- The tail of a list. -/
theorem tail : Rep (fun l : List α => l.tail) := by
  have := Rep.listCase' (δ := List α) (l := fun l => l) (g0 := fun _ => ([] : List α))
    (g1 := fun a : α × List α × List α => a.2.1) Rep.id (Rep.const []) (Rep.comp Rep.snd Rep.fst)
  convert this using 1
  funext l
  cases l <;> rfl

/-- The head of a list, with a default for the empty list. -/
theorem headD (d : α) : Rep (fun l : List α => l.headD d) := by
  have := Rep.listCase' (δ := List α) (l := fun l => l) (g0 := fun _ => d)
    (g1 := fun a : α × List α × List α => a.1) Rep.id (Rep.const d) Rep.fst
  convert this using 1
  funext l
  cases l <;> rfl

/-- Whether a list is empty. -/
theorem isEmpty : Rep (fun l : List α => l.isEmpty) := by
  refine ⟨scan (fun _ _ => (true, [])) (fun seen => [!seen]) false,
    polyScan _ _ _, fun l => ?_⟩
  have key : ∀ (b : Bool) (x : List Bool),
      scan (fun (_ : Bool) (_ : Bool) => (true, ([] : List Bool))) (fun seen => [!seen]) b x =
        [!(b || !x.isEmpty)] := by
    intro b x
    induction x generalizing b with
    | nil => simp [scan]
    | cons c x ih => simp [scan, ih]
  rw [key]
  cases l with
  | nil => simp [bitEncode_nil, bitEncode_bool]
  | cons a t =>
    have hne : bitEncode (a :: t) ≠ [] := by rw [bitEncode_cons]; simp [delimit_ne_nil]
    simp [bitEncode_bool, hne]

end Rep


/-- **NP membership from a fueled step machine.** If the verifier's initial state, its step
function and its acceptance test are polynomial-time, the step has bounded growth, and a state
that accepts after `|enc b₀| + 1` steps only for members, while every member has a certificate
(of polynomial length, including padding) whose run accepts, then the language is in NP. -/
theorem mem_NP_of_fueled {L : DecisionProblem} {β : Type} [BitstringEncoding β]
    (init : List Bool × List Bool → β) (hinit : IsPolyTime init)
    (step : β → β) (hstep : IsPolyTime step) (c : ℕ)
    (hc : ∀ b, (bitEncode (step b)).length ≤ (bitEncode b).length + c)
    (acc : β → Bool) (hacc : IsPolyTime acc) (p : Polynomial ℕ)
    (hsound : ∀ x w, acc (step^[(bitEncode (init (x, w))).length + 1] (init (x, w))) = true →
      L x = true)
    (hcomplete : ∀ x, L x = true → ∃ w, w.length ≤ p.eval x.length ∧
      acc (step^[(bitEncode (init (x, w))).length + 1] (init (x, w))) = true) :
    L ∈ NP := by
  refine ⟨p, fun q => acc (step^[(bitEncode (init q)).length + 1] (init q)), ?_, ?_⟩
  · exact hinit.comp ((hstep.iterate c hc).comp hacc)
  · intro x
    constructor
    · intro hx
      obtain ⟨w, hw, h⟩ := hcomplete x (by simpa using hx)
      exact ⟨w, hw, h⟩
    · rintro ⟨w, -, h⟩
      simpa using hsound x w h


end Cslib.Complexity.PolynomialEncoding.Fueled
