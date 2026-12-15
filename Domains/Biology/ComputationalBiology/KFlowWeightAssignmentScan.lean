/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
public import Domains.Biology.ComputationalBiology.KFlowWeightAssignmentCheck
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.CookLevin

/-!
# Finite-state scans for k-Flow Weight Assignment

The verifier for k-Flow Weight Assignment reads its input through finite-state scans
(`Cslib.Complexity.PolynomialEncoding.StreamScan.scan`), which take polynomial time
(`StreamScan.polyScan`). This file builds the scans from three combinators on step functions:

* `frameStep`: run an inner step on the payload of every frame of a sequence of frames, with an
  output at each frame end;
* `thenStep`: run one step on the payload of a first frame and another on what follows it;
* `copyStep`: emit a fixed word for every bit.

`run_frameStep_flatten` and `run_thenStep` give their runs on framed input. The scans extract,
from the encoding of an instance, the tails, heads and flows of its arcs, the entries of its paths,
the marks of the entries that start a path, and one mark for each empty path; and they test
whether an input decodes.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.KFlowWeightAssignment.Scan

open Cslib.Complexity.PolynomialEncoding.StreamScan MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory Domains.Biology.ComputationalBiology.FlowDecomposition

/-! ## Runs of step functions -/

/- The final state and the output of a step function from state `q` on a bit string. -/
def run {Q : Type} (step : Q → Bool → Q × List Bool) : Q → List Bool → Q × List Bool
  | q, [] => (q, [])
  | q, b :: x => ((run step (step q b).1 x).1, (step q b).2 ++ (run step (step q b).1 x).2)

theorem scan_eq_run {Q : Type} (step : Q → Bool → Q × List Bool) (finish : Q → List Bool) :
    ∀ (q : Q) (x : List Bool), scan step finish q x = (run step q x).2 ++ finish (run step q x).1
  | q, [] => by simp [scan, run]
  | q, b :: x => by simp [scan, run, scan_eq_run step finish _ x]

theorem run_append {Q : Type} (step : Q → Bool → Q × List Bool) :
    ∀ (q : Q) (x y : List Bool), run step q (x ++ y) =
      ((run step (run step q x).1 y).1, (run step q x).2 ++ (run step (run step q x).1 y).2)
  | q, [], y => by simp [run]
  | q, b :: x, y => by simp [run, run_append step _ x y]

/-! ## Combinators -/

/- Emit `f b` for every bit `b`. -/
def copyStep (f : Bool → List Bool) : Unit → Bool → Unit × List Bool := fun _ b => ((), f b)

theorem run_copyStep (f : Bool → List Bool) (x : List Bool) :
    run (copyStep f) () x = ((), x.flatMap f) := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [run, copyStep, ih]

/- Over a sequence of frames: on each payload bit run `istep`, and at each frame end emit `fin`
of the inner state and restart the inner state at `q₀`. The first component of the state is true
when a payload bit is due. -/
def frameStep {σ : Type} (istep : σ → Bool → σ × List Bool) (fin : σ → List Bool) (q₀ : σ) :
    Bool × σ → Bool → (Bool × σ) × List Bool
  | (false, q), true => ((true, q), [])
  | (false, q), false => ((false, q₀), fin q)
  | (true, q), b => ((false, (istep q b).1), (istep q b).2)

theorem run_frameStep_delimit {σ : Type} (istep : σ → Bool → σ × List Bool)
    (fin : σ → List Bool) (q₀ : σ) :
    ∀ (p : List Bool) (q : σ), run (frameStep istep fin q₀) (false, q) (delimit p) =
      ((false, q₀), (run istep q p).2 ++ fin (run istep q p).1)
  | [], q => by simp [run, frameStep, delimit]
  | b :: p, q => by
      simp [delimit, run, frameStep, run_frameStep_delimit istep fin q₀ p]

/- The output of an inner run on a payload, followed by the frame-end output. -/
def frameOut {σ : Type} (istep : σ → Bool → σ × List Bool) (fin : σ → List Bool) (q₀ : σ)
    (p : List Bool) : List Bool :=
  (run istep q₀ p).2 ++ fin (run istep q₀ p).1

theorem run_frameStep_flatten {σ : Type} (istep : σ → Bool → σ × List Bool)
    (fin : σ → List Bool) (q₀ : σ) :
    ∀ ps : List (List Bool), run (frameStep istep fin q₀) (false, q₀) (ps.map delimit).flatten =
      ((false, q₀), (ps.map (frameOut istep fin q₀)).flatten)
  | [] => by simp [run]
  | p :: ps => by
      rw [List.map_cons, List.flatten_cons, run_append, run_frameStep_delimit,
        run_frameStep_flatten istep fin q₀ ps]
      simp [frameOut]

/- On a first frame and what follows: run `step₁` on the payload of the first frame, emit `fin₁`
of its state at the frame end, then run `step₂` from `q₂` on the rest. -/
def thenStep {σ₁ σ₂ : Type} (step₁ : σ₁ → Bool → σ₁ × List Bool) (fin₁ : σ₁ → List Bool)
    (step₂ : σ₂ → Bool → σ₂ × List Bool) (q₂ : σ₂) :
    (Bool × σ₁) ⊕ σ₂ → Bool → ((Bool × σ₁) ⊕ σ₂) × List Bool
  | .inl (false, q), true => (.inl (true, q), [])
  | .inl (false, q), false => (.inr q₂, fin₁ q)
  | .inl (true, q), b => (.inl (false, (step₁ q b).1), (step₁ q b).2)
  | .inr q, b => (.inr (step₂ q b).1, (step₂ q b).2)

theorem run_thenStep_inr {σ₁ σ₂ : Type} (step₁ : σ₁ → Bool → σ₁ × List Bool)
    (fin₁ : σ₁ → List Bool) (step₂ : σ₂ → Bool → σ₂ × List Bool) (q₂ : σ₂) :
    ∀ (z : List Bool) (q : σ₂), run (thenStep step₁ fin₁ step₂ q₂) (.inr q) z =
      (.inr (run step₂ q z).1, (run step₂ q z).2)
  | [], q => rfl
  | b :: z, q => by simp [run, thenStep, run_thenStep_inr step₁ fin₁ step₂ q₂ z]

theorem run_thenStep {σ₁ σ₂ : Type} (step₁ : σ₁ → Bool → σ₁ × List Bool)
    (fin₁ : σ₁ → List Bool) (step₂ : σ₂ → Bool → σ₂ × List Bool) (q₂ : σ₂) :
    ∀ (y z : List Bool) (q : σ₁), run (thenStep step₁ fin₁ step₂ q₂) (.inl (false, q))
      (delimit y ++ z) = (.inr (run step₂ q₂ z).1,
        (run step₁ q y).2 ++ fin₁ (run step₁ q y).1 ++ (run step₂ q₂ z).2)
  | [], z, q => by
      simp [delimit, run, thenStep, run_thenStep_inr]
  | b :: y, z, q => by
      simp [delimit, run, thenStep, run_thenStep step₁ fin₁ step₂ q₂ y z]

/-! ## Polynomial time -/

/- A finite automaton decides in polynomial time. -/
theorem polyAccept {Q : Type} [Finite Q] (δ : Q → Bool → Q) (acc : Q → Bool) (q₀ : Q) :
    IsPolyTime (fun x : List Bool => acc (x.foldl δ q₀)) := by
  let step : Q → Bool → Q × List Bool := fun q b => (δ q b, [])
  have he : ∀ (x : List Bool) (q : Q), scan step (fun q => [acc q]) q x = [acc (x.foldl δ q)] := by
    intro x
    induction x with
    | nil => intro q; simp [scan]
    | cons b x ih => intro q; simp [scan, step, ih]
  have hh : IsPolyTime (fun x : List Bool => x.headD false) :=
    isPolyTime_dup.comp (isPolyTime_heads fun b _ => b)
  have ht := (polyScan step (fun q => [acc q]) q₀).comp hh
  simpa only [Function.comp_def, he, List.headD_cons] using ht

/- Testing whether a bit string is empty takes polynomial time. -/
theorem polyIsEmpty : IsPolyTime (List.isEmpty : List Bool → Bool) := by
  have h := polyAccept (Q := Bool) (fun _ _ => false) id true
  have he : ∀ (x : List Bool) (q : Bool), x.foldl (fun _ _ => false) q = (q && x.isEmpty) := by
    intro x
    induction x with
    | nil => simp
    | cons b x ih => intro q; simp [ih]
  simpa [he] using h

/-! ## Framed lists of naturals -/

/- A bit written as a payload pair `1 b` of a frame. -/
def pairBit (b : Bool) : List Bool := [true, b]

theorem flatMap_pairBit (p : List Bool) : p.flatMap pairBit ++ [false] = delimit p := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [pairBit, delimit, ← ih]

@[simp] theorem flatMap_nil_fun (l : List Bool) : l.flatMap (fun _ => ([] : List Bool)) = [] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp

theorem mapM_decode_nat (qs : List (List Bool)) :
    qs.mapM (bitDecode (α := ℕ)) = some (qs.map Computability.decodeNat) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.mapM_cons, ih]
    rfl

/- Frames of raw payloads decode, as a list of naturals, to the decoded payloads. -/
theorem decode_flatten_nat (qs : List (List Bool)) :
    bitDecode (α := List ℕ) (qs.map delimit).flatten = some (qs.map Computability.decodeNat) := by
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit, Option.bind_some, mapM_decode_nat]

/- Frames of raw columns decode, as a list of lists of naturals, to the decoded columns. -/
theorem decode_flatten_cols (cs : List (List Bool)) (ls : List (List ℕ))
    (h : List.Forall₂ (fun c l => bitDecode (α := List ℕ) c = some l) cs ls) :
    bitDecode (α := List (List ℕ)) (cs.map delimit).flatten = some ls := by
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit, Option.bind_some]
  induction h with
  | nil => rfl
  | cons hc _ ih =>
    rw [List.mapM_cons, hc, ih]
    rfl

/-! ## The raw structure of a decoded instance -/

/- A decoded list of arcs comes from frames `delimit (delimit (delimit u ++ v) ++ c)` of raw
payloads. -/
theorem arcs_raw {a : List Bool} {A : List ((ℕ × ℕ) × ℕ)}
    (h : bitDecode a = some A) :
    ∃ bl : List (List Bool × List Bool × List Bool),
      a = (bl.map fun q => delimit (delimit (delimit q.1 ++ q.2.1) ++ q.2.2)).flatten ∧
      A = bl.map fun q => ((Computability.decodeNat q.1, Computability.decodeNat q.2.1),
        Computability.decodeNat q.2.2) := by
  obtain ⟨bs, rfl, h₂⟩ := decoded_list_parts h
  clear h
  induction h₂ with
  | nil => exact ⟨[], rfl, rfl⟩
  | @cons b a' bs as' hb _ ih =>
    obtain ⟨bl, hbl, hA⟩ := ih
    open Cslib.Complexity.PolynomialEncoding in
    obtain ⟨q₁, qc, rfl, hq₁, hqc⟩ := decoded_pair_parts (a := a'.1) (b := a'.2) hb
    obtain ⟨qu, qv, rfl, hqu, hqv⟩ := decoded_pair_parts (a := a'.1.1) (b := a'.1.2) hq₁
    refine ⟨(qu, qv, qc) :: bl, by simp [hbl], ?_⟩
    change some (Computability.decodeNat qu) = some a'.1.1 at hqu
    change some (Computability.decodeNat qv) = some a'.1.2 at hqv
    change some (Computability.decodeNat qc) = some a'.2 at hqc
    simp only [Option.some_inj] at hqu hqv hqc
    simp [hA, hqu, hqv, hqc]

/- A decoded list of lists of naturals comes from frames of frames of raw payloads. -/
theorem paths_raw {r : List Bool} {P : List (List ℕ)} (h : bitDecode r = some P) :
    ∃ nss : List (List (List Bool)),
      r = (nss.map fun ns => delimit (ns.map delimit).flatten).flatten ∧
      P = nss.map fun ns => ns.map Computability.decodeNat := by
  obtain ⟨bs, rfl, h₂⟩ := decoded_list_parts h
  clear h
  induction h₂ with
  | nil => exact ⟨[], rfl, rfl⟩
  | @cons b l bs ls hb _ ih =>
    obtain ⟨nss, hr, hP⟩ := ih
    obtain ⟨ns, rfl, hns⟩ := decoded_list_parts hb
    have : l = ns.map Computability.decodeNat := by
      have := decode_flatten_nat ns
      rw [hb] at this
      exact Option.some_inj.1 this
    exact ⟨ns :: nss, by simp [hr], by simp [hP, this]⟩

/-! ## Arc fields -/

/- Skip every bit. -/
abbrev skipStep : Unit → Bool → Unit × List Bool := copyStep fun _ => []

/- On `delimit u ++ v`: copy `u` as a frame. -/
def uY := thenStep (copyStep pairBit) (fun _ => [false]) skipStep ()
/- On `delimit u ++ v`: copy the bits of `v` as payload pairs. -/
def vY := thenStep skipStep (fun _ => []) (copyStep pairBit) ()
/- On `delimit (delimit u ++ v) ++ c`: copy `u` as a frame. -/
def uX := thenStep uY (fun _ => []) skipStep ()
/- On `delimit (delimit u ++ v) ++ c`: copy `v` as a frame. -/
def vX := thenStep vY (fun _ => [false]) skipStep ()
/- On `delimit (delimit u ++ v) ++ c`: copy the bits of `c` as payload pairs. -/
def cX := thenStep skipStep (fun _ => []) (copyStep pairBit) ()

/- The start state of `uX` and `vX`. -/
def q0XY : (Bool × ((Bool × Unit) ⊕ Unit)) ⊕ Unit := .inl (false, .inl (false, ()))
/- The start state of `cX`. -/
def q0C : (Bool × Unit) ⊕ Unit := .inl (false, ())

/- The tails of the arcs, as frames of raw payloads. -/
def uCol : List Bool → List Bool :=
  scan (frameStep uX (fun _ => []) q0XY) (fun _ => []) (false, q0XY)
/- The heads of the arcs, as frames of raw payloads. -/
def vCol : List Bool → List Bool :=
  scan (frameStep vX (fun _ => []) q0XY) (fun _ => []) (false, q0XY)
/- The flows of the arcs, as frames of raw payloads. -/
def cCol : List Bool → List Bool :=
  scan (frameStep cX (fun _ => [false]) q0C) (fun _ => []) (false, q0C)

theorem polyUCol : IsPolyTime uCol := polyScan _ _ _
theorem polyVCol : IsPolyTime vCol := polyScan _ _ _
theorem polyCCol : IsPolyTime cCol := polyScan _ _ _

/- The arc payload of raw payloads `u`, `v`, `c`. -/
def arcPay (q : List Bool × List Bool × List Bool) : List Bool :=
  delimit (delimit q.1 ++ q.2.1) ++ q.2.2

/- The arc encoding of raw payloads `u`, `v`, `c`. -/
def arcBlock (q : List Bool × List Bool × List Bool) : List Bool := delimit (arcPay q)

theorem map_arcBlock (bl : List (List Bool × List Bool × List Bool)) :
    bl.map arcBlock = (bl.map arcPay).map delimit := by
  simp [arcBlock, Function.comp_def]

theorem uCol_arcs (bl : List (List Bool × List Bool × List Bool)) :
    uCol (bl.map arcBlock).flatten = (bl.map fun q => delimit q.1).flatten := by
  unfold uCol
  rw [map_arcBlock, scan_eq_run, run_frameStep_flatten]
  simp only [List.append_nil, List.map_map]
  congr 1
  apply List.map_congr_left
  intro q _
  simp [frameOut, arcPay, q0XY, uX, uY, run_thenStep, run_copyStep, flatMap_pairBit]

theorem vCol_arcs (bl : List (List Bool × List Bool × List Bool)) :
    vCol (bl.map arcBlock).flatten = (bl.map fun q => delimit q.2.1).flatten := by
  unfold vCol
  rw [map_arcBlock, scan_eq_run, run_frameStep_flatten]
  simp only [List.append_nil, List.map_map]
  congr 1
  apply List.map_congr_left
  intro q _
  simp [frameOut, arcPay, q0XY, vX, vY, run_thenStep, run_copyStep, flatMap_pairBit]

theorem cCol_arcs (bl : List (List Bool × List Bool × List Bool)) :
    cCol (bl.map arcBlock).flatten = (bl.map fun q => delimit q.2.2).flatten := by
  unfold cCol
  rw [map_arcBlock, scan_eq_run, run_frameStep_flatten]
  simp only [List.append_nil, List.map_map]
  congr 1
  apply List.map_congr_left
  intro q _
  simp [frameOut, arcPay, q0C, cX, run_thenStep, run_copyStep, flatMap_pairBit]

/-! ## Path columns -/

/- The encoding of raw path entries, path by path. -/
def pathBlocks (nss : List (List (List Bool))) : List Bool :=
  (nss.map fun ns => delimit (ns.map delimit).flatten).flatten

theorem pathBlocks_eq (nss : List (List (List Bool))) :
    pathBlocks nss = ((nss.map fun ns => (ns.map delimit).flatten).map delimit).flatten := by
  simp [pathBlocks, Function.comp_def]

theorem delimit_ne_nil (p : List Bool) : delimit p ≠ [] := by
  cases p <;> simp [delimit]

/- The entries of all paths, as frames of raw payloads. -/
def posCol : List Bool → List Bool :=
  scan (frameStep (copyStep fun b => [b]) (fun _ => []) ()) (fun _ => []) (false, ())

theorem polyPosCol : IsPolyTime posCol := polyScan _ _ _

theorem posCol_paths (nss : List (List (List Bool))) :
    posCol (pathBlocks nss) = (nss.flatten.map delimit).flatten := by
  unfold posCol
  rw [pathBlocks_eq, scan_eq_run, run_frameStep_flatten]
  simp only [List.append_nil, List.map_map]
  induction nss with
  | nil => rfl
  | cons ns nss ih =>
    simp only [List.map_cons, List.flatten_cons, List.flatten_cons, List.map_append,
      List.flatten_append]
    rw [ih]
    simp [frameOut, run_copyStep]

/- On the entries of one path: emit, for each entry, the frame of `1` if it is the first entry
and the frame of `0` otherwise. The state records whether a payload bit is due and whether the next
entry is the first. -/
def fstStep : Bool × Bool → Bool → (Bool × Bool) × List Bool
  | (false, f), true => ((true, f), [])
  | (false, f), false => ((false, false), if f then delimit [true] else delimit [])
  | (true, f), _ => ((false, f), [])

theorem run_fstStep_delimit : ∀ (n : List Bool) (f : Bool),
    run fstStep (false, f) (delimit n) =
      ((false, false), if f then delimit [true] else delimit [])
  | [], f => by simp [run, fstStep, delimit]
  | b :: n, f => by simp [delimit, run, fstStep, run_fstStep_delimit n f]

/- The marks of the entries of one path: `1` for the first, `0` for the others. -/
def fstMarks : List (List Bool) → List Bool
  | [] => []
  | _ :: ns => delimit [true] ++ (ns.map fun _ => delimit []).flatten

theorem run_fstStep_rest : ∀ (ns : List (List Bool)),
    (run fstStep (false, false) (ns.map delimit).flatten).2 = (ns.map fun _ => delimit []).flatten
  | [] => rfl
  | n :: ns => by
      rw [List.map_cons, List.flatten_cons, run_append, run_fstStep_delimit]
      simp [run_fstStep_rest ns]

theorem run_fstStep_marks (ns : List (List Bool)) :
    (run fstStep (false, true) (ns.map delimit).flatten).2 = fstMarks ns := by
  cases ns with
  | nil => rfl
  | cons n ns =>
    rw [List.map_cons, List.flatten_cons, run_append, run_fstStep_delimit]
    simp [fstMarks, run_fstStep_rest ns]

/- The first-entry marks of all entries, path by path. -/
def fstCol : List Bool → List Bool :=
  scan (frameStep fstStep (fun _ => []) (false, true)) (fun _ => []) (false, (false, true))

theorem polyFstCol : IsPolyTime fstCol := polyScan _ _ _

theorem fstCol_paths (nss : List (List (List Bool))) :
    fstCol (pathBlocks nss) = (nss.map fstMarks).flatten := by
  unfold fstCol
  rw [pathBlocks_eq, scan_eq_run, run_frameStep_flatten]
  simp only [List.append_nil, List.map_map]
  congr 1
  apply List.map_congr_left
  intro ns _
  simp [frameOut, run_fstStep_marks]

/- On the payload of one path: remember whether any bit was read. -/
def empStep : Bool → Bool → Bool × List Bool := fun _ _ => (true, [])

theorem run_empStep (b : Bool) (x : List Bool) : run empStep b x = (b || !x.isEmpty, []) := by
  induction x generalizing b with
  | nil => simp [run]
  | cons c x ih => simp [run, empStep, ih]

/- The frame of `1` once for each empty path. -/
def empCol : List Bool → List Bool :=
  scan (frameStep empStep (fun q => if q then [] else delimit [true]) false) (fun _ => [])
    (false, false)

theorem polyEmpCol : IsPolyTime empCol := polyScan _ _ _

theorem empCol_paths (nss : List (List (List Bool))) :
    empCol (pathBlocks nss) =
      (nss.map fun ns => if ns = [] then delimit [true] else []).flatten := by
  unfold empCol
  rw [pathBlocks_eq, scan_eq_run, run_frameStep_flatten]
  simp only [List.append_nil, List.map_map]
  congr 1
  apply List.map_congr_left
  intro ns _
  cases ns with
  | nil => simp [frameOut, run]
  | cons n ns => simp [frameOut, run_empStep, delimit_ne_nil]

/-! ## Testing whether an input decodes -/

theorem isSome_mapM {α : Type} (f : List Bool → Option α) :
    ∀ bs : List (List Bool), (bs.mapM f).isSome ↔ ∀ b ∈ bs, (f b).isSome
  | [] => by simp
  | b :: bs => by
      rw [List.mapM_cons]
      cases hb : f b with
      | none => simp [hb]
      | some a =>
        cases hbs : bs.mapM f with
        | none =>
          have := (isSome_mapM f bs).not.1 (by simp [hbs])
          push Not at this
          obtain ⟨c, hc, hfc⟩ := this
          simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none,
            Option.isSome_none, Bool.false_eq_true, false_iff, not_forall]
          exact ⟨c, List.mem_cons_of_mem _ hc, hfc⟩
        | some as =>
          have := (isSome_mapM f bs).1 (by simp [hbs])
          simp only [hb, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.isSome_some, true_iff, List.mem_cons, forall_eq_or_imp]
          exact ⟨trivial, this⟩

theorem isSome_decode_pair {α β : Type} [MetaMathlibExt.BitstringEncoding α]
    [MetaMathlibExt.BitstringEncoding β] (x : List Bool) :
    (bitDecode (α := α × β) x).isSome ↔ ∃ p r, undelimit x = some (p, r) ∧
      (bitDecode (α := α) p).isSome ∧ (bitDecode (α := β) r).isSome := by
  change (match undelimit x with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none).isSome ↔ _
  cases hu : undelimit x with
  | none => simp
  | some pr =>
    obtain ⟨p, r⟩ := pr
    cases hp : bitDecode (α := α) p <;> cases hr : bitDecode (α := β) r <;> simp [hp, hr]

theorem isSome_decode_list {α : Type} [MetaMathlibExt.BitstringEncoding α] (x : List Bool) :
    (bitDecode (α := List α) x).isSome ↔ ∃ bs, undelimitBlocks x = some bs ∧
      ∀ b ∈ bs, (bitDecode (α := α) b).isSome := by
  change ((undelimitBlocks x).bind (List.mapM bitDecode)).isSome ↔ _
  cases hb : undelimitBlocks x with
  | none => simp
  | some bs => simp

@[simp] theorem isSome_decode_nat (q : List Bool) : (bitDecode (α := ℕ) q).isSome := rfl

theorem run_thenStep_none {σ₁ σ₂ : Type} (step₁ : σ₁ → Bool → σ₁ × List Bool)
    (fin₁ : σ₁ → List Bool) (step₂ : σ₂ → Bool → σ₂ × List Bool) (q₂ : σ₂) :
    ∀ (y : List Bool) (q : σ₁), undelimit y = none →
      ∃ c, (run (thenStep step₁ fin₁ step₂ q₂) (.inl (false, q)) y).1 = .inl c
  | [], q, _ => ⟨_, rfl⟩
  | false :: _, _, h => by simp [undelimit] at h
  | [true], q, _ => ⟨(true, q), rfl⟩
  | true :: b :: y, q, h => by
      have h' : undelimit y = none := by
        simp only [undelimit, Option.map_eq_none_iff] at h
        exact h
      obtain ⟨c, hc⟩ := run_thenStep_none step₁ fin₁ step₂ q₂ y (step₁ q b).1 h'
      exact ⟨c, by simp [run, thenStep, hc]⟩

/- The error marks of an arc payload: one when its first frame or the first frame inside it is
incomplete. -/
def errY := thenStep skipStep (fun _ => []) skipStep ()
/- On an arc payload: mark an incomplete first frame of the first frame. -/
def errX := thenStep errY (fun q => match q with | .inl _ => [true] | .inr _ => []) skipStep ()

/- One mark for each frame that is no arc. -/
def arcErr : List Bool → List Bool :=
  scan (frameStep errX (fun q => match q with | .inl _ => [true] | .inr _ => []) q0XY)
    (fun _ => []) (false, q0XY)

theorem frameOut_errX (b : List Bool) :
    frameOut errX (fun q => match q with | .inl _ => [true] | .inr _ => []) q0XY b = [] ↔
      (bitDecode (α := (ℕ × ℕ) × ℕ) b).isSome := by
  rw [isSome_decode_pair]
  cases hu : undelimit b with
  | none =>
    simp only [reduceCtorEq, false_and, exists_const, iff_false]
    obtain ⟨c, hc⟩ := run_thenStep_none errY
      (fun q => match q with | .inl _ => [true] | .inr _ => []) skipStep () b
      (.inl (false, ())) hu
    simp [frameOut, q0XY, errX, hc]
  | some pr =>
    obtain ⟨y, z⟩ := pr
    obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 hu
    have key : (∃ p r, some (y, z) = some (p, r) ∧ (bitDecode (α := ℕ × ℕ) p).isSome = true ∧
        (bitDecode (α := ℕ) r).isSome = true) ↔ (bitDecode (α := ℕ × ℕ) y).isSome = true := by
      simp
    rw [key, isSome_decode_pair]
    simp only [isSome_decode_nat, and_true]
    unfold frameOut
    rw [q0XY, errX, run_thenStep]
    cases hy : undelimit y with
    | none =>
      obtain ⟨c, hc⟩ := run_thenStep_none skipStep (fun _ => []) skipStep () y (()) hy
      simp [errY, hc]
    | some pr' =>
      obtain ⟨y₁, y₂⟩ := pr'
      obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 hy
      simp [errY, run_thenStep, run_copyStep]

theorem polyArcErr : IsPolyTime arcErr := polyScan _ _ _

/- Whether a bit string decodes as a list of arcs. -/
def arcsValid (a : List Bool) : Bool := (undelimitBlocks a).isSome && (arcErr a).isEmpty

theorem arcsValid_eq (a : List Bool) :
    arcsValid a = (bitDecode (α := List ((ℕ × ℕ) × ℕ)) a).isSome := by
  unfold arcsValid
  rw [Bool.eq_iff_iff, isSome_decode_list, Bool.and_eq_true]
  cases hb : undelimitBlocks a with
  | none => simp
  | some bs =>
    obtain rfl := eq_flatten_of_undelimitBlocksAux _ _ _ hb
    simp only [Option.isSome_some, true_and, Option.some_inj, exists_eq_left']
    unfold arcErr
    rw [scan_eq_run, run_frameStep_flatten]
    simp [List.isEmpty_iff, List.flatten_eq_nil_iff, frameOut_errX]

/- The frame parser: whether a payload bit is due, and whether a frame is open. -/
def fδ : Bool × Bool → Bool → Bool × Bool
  | (false, _), true => (true, true)
  | (false, _), false => (false, false)
  | (true, _), _ => (false, true)

/- The frame parser as a step with no output. -/
def fStep (q : Bool × Bool) (b : Bool) : (Bool × Bool) × List Bool := (fδ q b, [])

theorem run_fStep : ∀ (q : Bool × Bool) (y : List Bool), run fStep q y = (y.foldl fδ q, [])
  | q, [] => rfl
  | q, b :: y => by simp [run, fStep, run_fStep _ y]

theorem foldl_fδ_open (y : List Bool) (hy : y ≠ []) :
    y.foldl fδ (false, true) = y.foldl fδ (false, false) := by
  obtain ⟨b, y, rfl⟩ := List.exists_cons_of_ne_nil hy
  cases b <;> rfl

theorem isFrames_iff_undelimitBlocks (y : List Bool) :
    (∃ bs : List (List Bool), y = (bs.map delimit).flatten) ↔ (undelimitBlocks y).isSome := by
  constructor
  · rintro ⟨bs, rfl⟩
    rw [undelimitBlocks_flatten_delimit]; rfl
  · intro h
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 h
    exact ⟨bs, eq_flatten_of_undelimitBlocksAux _ _ _ hbs⟩

theorem foldl_fδ_iff : ∀ (n : ℕ) (y : List Bool), y.length ≤ n →
    (y.foldl fδ (false, false) = (false, false) ↔
      ∃ bs : List (List Bool), y = (bs.map delimit).flatten)
  | _, [], _ => by simp only [List.foldl_nil, true_iff]; exact ⟨[], rfl⟩
  | n + 1, false :: y, hy => by
      have ih := foldl_fδ_iff n y (by simpa using hy)
      simp only [List.foldl_cons, fδ]
      rw [ih]
      constructor
      · rintro ⟨bs, rfl⟩; exact ⟨[] :: bs, rfl⟩
      · rintro ⟨bs, hbs⟩
        cases bs with
        | nil => simp at hbs
        | cons c bs =>
          cases c with
          | nil => exact ⟨bs, by simpa [delimit] using hbs⟩
          | cons d c => simp [delimit] at hbs
  | _, [true], _ => by
      simp only [List.foldl_cons, List.foldl_nil, fδ, Prod.mk.injEq, Bool.true_eq_false,
        false_and, false_iff, not_exists]
      intro bs hbs
      cases bs with
      | nil => simp at hbs
      | cons c bs =>
        cases c with
        | nil => simp [delimit] at hbs
        | cons d c =>
          have := congrArg List.length hbs
          simp [delimit, length_delimit] at this
  | n + 1, true :: b :: y, hy => by
      have ih := foldl_fδ_iff n y (by simp at hy; omega)
      simp only [List.foldl_cons, fδ]
      by_cases hy0 : y = []
      · subst hy0
        simp only [List.foldl_nil, Prod.mk.injEq, Bool.true_eq_false, and_false, false_iff,
          not_exists]
        intro bs hbs
        cases bs with
        | nil => simp at hbs
        | cons c bs =>
          cases c with
          | nil => simp [delimit] at hbs
          | cons d c =>
            have := congrArg List.length hbs
            simp [delimit, length_delimit] at this
      · rw [foldl_fδ_open y hy0, ih]
        constructor
        · rintro ⟨bs, rfl⟩
          cases bs with
          | nil => simp at hy0
          | cons c bs => exact ⟨(b :: c) :: bs, by simp [delimit]⟩
        · rintro ⟨bs, hbs⟩
          cases bs with
          | nil => simp at hbs
          | cons c bs =>
            cases c with
            | nil => simp [delimit] at hbs
            | cons d c =>
              simp only [List.map_cons, List.flatten_cons, delimit, List.cons_append,
                List.cons.injEq, true_and] at hbs
              exact ⟨c :: bs, by simp [hbs.2]⟩

/- One mark for each path whose payload is not a sequence of complete frames. -/
def pathErr : List Bool → List Bool :=
  scan (frameStep fStep (fun q => if q = (false, false) then [] else [true]) (false, false))
    (fun _ => []) (false, (false, false))

theorem polyPathErr : IsPolyTime pathErr := polyScan _ _ _

/- Whether a bit string decodes as a list of lists of naturals. -/
def pathsValid (r : List Bool) : Bool := (undelimitBlocks r).isSome && (pathErr r).isEmpty

theorem pathsValid_eq (r : List Bool) :
    pathsValid r = (bitDecode (α := List (List ℕ)) r).isSome := by
  unfold pathsValid
  rw [Bool.eq_iff_iff, isSome_decode_list, Bool.and_eq_true]
  cases hb : undelimitBlocks r with
  | none => simp
  | some bs =>
    obtain rfl := eq_flatten_of_undelimitBlocksAux _ _ _ hb
    simp only [Option.isSome_some, true_and, Option.some_inj, exists_eq_left']
    unfold pathErr
    rw [scan_eq_run, run_frameStep_flatten]
    simp only [List.append_nil, List.isEmpty_iff, List.flatten_eq_nil_iff, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun b _ => ?_
    rw [isSome_decode_list]
    simp only [isSome_decode_nat, implies_true, and_true, ← Option.isSome_iff_exists]
    rw [← isFrames_iff_undelimitBlocks, ← foldl_fδ_iff b.length b le_rfl]
    simp [frameOut, run_fStep]

/-! ## Polynomial-time assembly -/

theorem polyConstNil : IsPolyTime (fun _ : List Bool => ([] : List Bool)) := by
  have h := polyScan (Q := Unit) (fun _ _ => ((), [])) (fun _ => []) ()
  have he : ∀ x : List Bool, scan (Q := Unit) (fun _ _ => ((), [])) (fun _ => []) () x = [] := by
    intro x
    induction x with
    | nil => rfl
    | cons b x ih => simpa [scan] using ih
  have hfun : scan (Q := Unit) (fun _ _ => ((), [])) (fun _ => []) () =
      fun _ : List Bool => ([] : List Bool) := funext he
  rwa [hfun] at h

/- The frames of the outputs of a list of maps. -/
def framed (fs : List (List Bool → List Bool)) (x : List Bool) : List Bool :=
  (fs.map fun f => delimit (f x)).flatten

theorem polyFramed : ∀ fs : List (List Bool → List Bool), (∀ f ∈ fs, IsPolyTime f) →
    IsPolyTime (framed fs)
  | [], _ => by
      have : framed [] = fun _ : List Bool => ([] : List Bool) := by funext x; rfl
      rw [this]; exact polyConstNil
  | f :: fs, h => by
      have hf := h f List.mem_cons_self
      have ih := polyFramed fs fun g hg => h g (List.mem_cons_of_mem _ hg)
      exact polyAppend (hf.comp polyDelimit) ih

theorem framed_eq (fs : List (List Bool → List Bool)) (x : List Bool) :
    framed fs x = ((fs.map fun f => f x).map delimit).flatten := by
  simp [framed, Function.comp_def]

/-! ## The instance side -/

/- The raw payload of `s`. -/
def sRaw (x : List Bool) : List Bool := field true false (field true false x)
/- The raw payload of `t`. -/
def tRaw (x : List Bool) : List Bool := field true false (field false true (field true false x))
/- The raw arc list. -/
def aRaw (x : List Bool) : List Bool := field false true (field false true (field true false x))
/- The raw path list. -/
def rRaw (x : List Bool) : List Bool := field false true x

theorem polySRaw : IsPolyTime sRaw := (polyField true false).comp (polyField true false)
theorem polyTRaw : IsPolyTime tRaw :=
  ((polyField true false).comp (polyField false true)).comp (polyField true false)
theorem polyARaw : IsPolyTime aRaw :=
  ((polyField true false).comp (polyField false true)).comp (polyField false true)
theorem polyRRaw : IsPolyTime rRaw := polyField false true

/- Whether a bit string decodes as an instance. -/
def xValid (x : List Bool) : Bool :=
  (undelimit x).isSome && (undelimit (field true false x)).isSome &&
    (undelimit (field false true (field true false x))).isSome && arcsValid (aRaw x) &&
    pathsValid (rRaw x)

theorem field_fst (p r : List Bool) : field true false (delimit p ++ r) = p := by
  simp [field_delimit]

theorem field_snd (p r : List Bool) : field false true (delimit p ++ r) = r := by
  simp [field_delimit]

theorem isSome_decode_pair_delimit {α β : Type} [MetaMathlibExt.BitstringEncoding α]
    [MetaMathlibExt.BitstringEncoding β] (p r : List Bool) :
    (bitDecode (α := α × β) (delimit p ++ r)).isSome ↔
      (bitDecode (α := α) p).isSome ∧ (bitDecode (α := β) r).isSome := by
  rw [isSome_decode_pair, undelimit_delimit]
  simp

theorem xValid_eq (x : List Bool) :
    xValid x = (bitDecode (α := NetworkCode × List (List ℕ)) x).isSome := by
  rw [Bool.eq_iff_iff]
  unfold xValid aRaw rRaw
  simp only [Bool.and_eq_true]
  cases hu : undelimit x with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_and, false_iff]
    rw [isSome_decode_pair, hu]
    simp
  | some pr =>
    obtain ⟨p, r⟩ := pr
    obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 hu
    rw [isSome_decode_pair_delimit, field_fst, field_snd, pathsValid_eq]
    change _ ↔ (bitDecode (α := ℕ × (ℕ × List ((ℕ × ℕ) × ℕ))) p).isSome = true ∧ _
    simp only [Option.isSome_some, true_and]
    cases hp : undelimit p with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_and, false_iff, not_and]
      intro h
      rw [isSome_decode_pair, hp] at h
      simp at h
    | some pr' =>
      obtain ⟨ps, r₂⟩ := pr'
      obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 hp
      rw [isSome_decode_pair_delimit, field_snd]
      simp only [Option.isSome_some, true_and, isSome_decode_nat]
      cases hr : undelimit r₂ with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, false_and, false_iff, not_and]
        intro h
        rw [isSome_decode_pair, hr] at h
        simp at h
      | some pr'' =>
        obtain ⟨pt, pA⟩ := pr''
        obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 hr
        rw [isSome_decode_pair_delimit, field_snd, arcsValid_eq]
        simp

theorem polyXValid : IsPolyTime xValid := by
  have h₁ := polyUndelimitIsSome
  have h₂ := (polyField true false).comp polyUndelimitIsSome
  have h₃ := ((polyField true false).comp (polyField false true)).comp polyUndelimitIsSome
  have h₄ : IsPolyTime (fun x => arcsValid (aRaw x)) :=
    polyARaw.comp (IsPolyTime.combine (· && ·) polyUndelimitBlocksIsSome
      (polyArcErr.comp polyIsEmpty))
  have h₅ : IsPolyTime (fun x => pathsValid (rRaw x)) :=
    polyRRaw.comp (IsPolyTime.combine (· && ·) polyUndelimitBlocksIsSome
      (polyPathErr.comp polyIsEmpty))
  exact IsPolyTime.combine (· && ·) (IsPolyTime.combine (· && ·)
    (IsPolyTime.combine (· && ·) (IsPolyTime.combine (· && ·) h₁ h₂) h₃) h₄) h₅

/- One `1` for each empty path. -/
def empList (P : List (List ℕ)) : List ℕ := (P.filter List.isEmpty).map fun _ => 1

/- The first-entry marks of the entries: `1` for an entry that starts its path, `0` otherwise. -/
def fstList (P : List (List ℕ)) : List ℕ := (flat P).map fun e => if e.2.1 then 1 else 0

/- The columns the verifier machine reads from an instance. -/
def xCols (s t : ℕ) (A : List ((ℕ × ℕ) × ℕ)) (P : List (List ℕ)) : List (List ℕ) :=
  [[s], [t], empList P, fstList P, A.map (·.1.1), P.flatten, [s], [t], A.map (·.1.1),
    A.map (·.1.2), A.map (·.1.1), A.map (·.1.2), A.map (·.1.1), A.map (·.1.2), A.map (·.2),
    P.flatten]

/- The scans that write the columns of `xCols`. -/
def xMaps : List (List Bool → List Bool) :=
  [fun x => delimit (sRaw x), fun x => delimit (tRaw x), fun x => empCol (rRaw x),
    fun x => fstCol (rRaw x), fun x => uCol (aRaw x), fun x => posCol (rRaw x),
    fun x => delimit (sRaw x), fun x => delimit (tRaw x), fun x => uCol (aRaw x),
    fun x => vCol (aRaw x), fun x => uCol (aRaw x), fun x => vCol (aRaw x),
    fun x => uCol (aRaw x), fun x => vCol (aRaw x), fun x => cCol (aRaw x),
    fun x => posCol (rRaw x)]

/- The encoded columns read from an instance. -/
def xEnc : List Bool → List Bool := framed xMaps

theorem polyXEnc : IsPolyTime xEnc := by
  apply polyFramed
  intro f hf
  simp only [xMaps, List.mem_cons, List.mem_nil_iff, or_false] at hf
  have hs := polySRaw.comp polyDelimit
  have ht := polyTRaw.comp polyDelimit
  have he := polyRRaw.comp polyEmpCol
  have hf' := polyRRaw.comp polyFstCol
  have hu := polyARaw.comp polyUCol
  have hv := polyARaw.comp polyVCol
  have hc := polyARaw.comp polyCCol
  have hp := polyRRaw.comp polyPosCol
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> assumption

theorem decode_single (q : List Bool) :
    bitDecode (α := List ℕ) (delimit q) = some [Computability.decodeNat q] := by
  simpa using decode_flatten_nat [q]

/- The payloads of the first-entry marks of one path. -/
def fstPay : List (List Bool) → List (List Bool)
  | [] => []
  | _ :: ns => [true] :: ns.map fun _ => []

theorem fstMarks_eq (ns : List (List Bool)) : fstMarks ns = ((fstPay ns).map delimit).flatten := by
  cases ns with
  | nil => rfl
  | cons n ns => simp [fstMarks, fstPay]

theorem map_marks_false (l : List ℕ) :
    (marks false l).map (fun e => if e.2.1 then 1 else 0) = l.map fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [marks, ih]

theorem fstPay_decode (ns : List (List Bool)) :
    (fstPay ns).map Computability.decodeNat =
      (tag (ns.map Computability.decodeNat)).map fun e => if e.2.1 then 1 else 0 := by
  cases ns with
  | nil => rfl
  | cons n ns =>
    simp only [fstPay, List.map_cons, List.map_map, tag, marks, ite_true]
    rw [map_marks_false]
    simp only [Function.comp_def, List.map_map]
    refine List.cons_eq_cons.2 ⟨rfl, ?_⟩
    simp only [List.map_const']
    rfl

theorem emp_flatten (nss : List (List (List Bool))) :
    (nss.map fun ns => if ns = [] then delimit [true] else []).flatten =
      (((nss.filter List.isEmpty).map fun _ => [true]).map delimit).flatten := by
  induction nss with
  | nil => rfl
  | cons ns nss ih => cases ns <;> simp [ih]

theorem decode_emp (nss : List (List (List Bool))) :
    bitDecode (α := List ℕ) (nss.map fun ns => if ns = [] then delimit [true] else []).flatten =
      some (empList (nss.map fun ns => ns.map Computability.decodeNat)) := by
  rw [emp_flatten, decode_flatten_nat]
  congr 1
  unfold empList
  rw [List.filter_map]
  simp only [List.map_map]
  congr 1
  congr 1
  funext ns
  cases ns <;> rfl

theorem fst_flatten (nss : List (List (List Bool))) :
    (nss.map fstMarks).flatten = ((nss.flatMap fstPay).map delimit).flatten := by
  induction nss with
  | nil => rfl
  | cons ns nss ih => simp [fstMarks_eq, ih, List.flatMap_cons]

theorem decode_fst (nss : List (List (List Bool))) :
    bitDecode (α := List ℕ) (nss.map fstMarks).flatten =
      some (fstList (nss.map fun ns => ns.map Computability.decodeNat)) := by
  rw [fst_flatten, decode_flatten_nat]
  congr 1
  unfold fstList flat
  rw [List.map_flatMap, List.flatMap_map, List.map_flatMap]
  exact List.flatMap_congr fun ns _ => fstPay_decode ns

/- **The instance columns.** An input that decodes to `((s, t, A), P)` has encoded columns
decoding to `xCols s t A P`. -/
theorem xEnc_decode {x : List Bool} {s t : ℕ} {A : List ((ℕ × ℕ) × ℕ)} {P : List (List ℕ)}
    (h : bitDecode (α := NetworkCode × List (List ℕ)) x = some ((s, t, A), P)) :
    bitDecode (α := List (List ℕ)) (xEnc x) = some (xCols s t A P) := by
  open Cslib.Complexity.PolynomialEncoding in
  obtain ⟨p₁, r₁, rfl, h₁, h₂⟩ := decoded_pair_parts h
  obtain ⟨ps, r₂, rfl, hs, h₃⟩ := decoded_pair_parts h₁
  obtain ⟨pt, pA, rfl, ht, h₄⟩ := decoded_pair_parts h₃
  change some (Computability.decodeNat ps) = some s at hs
  change some (Computability.decodeNat pt) = some t at ht
  rw [Option.some_inj] at hs ht
  obtain ⟨bl, hbl, hA⟩ := arcs_raw h₄
  obtain ⟨nss, hnss, hP⟩ := paths_raw h₂
  have hbl' : pA = (bl.map arcBlock).flatten := hbl
  have hnss' : r₁ = pathBlocks nss := hnss
  subst hbl' hnss' hA hP hs ht
  have hsR : sRaw (delimit (delimit ps ++ (delimit pt ++ (bl.map arcBlock).flatten)) ++
      pathBlocks nss) = ps := by simp [sRaw, field_fst]
  have htR : tRaw (delimit (delimit ps ++ (delimit pt ++ (bl.map arcBlock).flatten)) ++
      pathBlocks nss) = pt := by simp [tRaw, field_fst, field_snd]
  have haR : aRaw (delimit (delimit ps ++ (delimit pt ++ (bl.map arcBlock).flatten)) ++
      pathBlocks nss) = (bl.map arcBlock).flatten := by simp [aRaw, field_fst, field_snd]
  have hrR : rRaw (delimit (delimit ps ++ (delimit pt ++ (bl.map arcBlock).flatten)) ++
      pathBlocks nss) = pathBlocks nss := by simp [rRaw, field_snd]
  unfold xEnc
  rw [framed_eq]
  apply decode_flatten_cols
  simp only [xMaps, List.map_cons, List.map_nil, xCols, List.forall₂_cons, hsR, htR, haR, hrR,
    decode_single, uCol_arcs, vCol_arcs, cCol_arcs, posCol_paths, fstCol_paths, empCol_paths,
    decode_emp, decode_fst]
  have du : bitDecode (α := List ℕ) (bl.map fun q => delimit q.1).flatten =
      some ((bl.map fun q => ((Computability.decodeNat q.1, Computability.decodeNat q.2.1),
        Computability.decodeNat q.2.2)).map (·.1.1)) := by
    rw [show (bl.map fun q => delimit q.1).flatten =
      ((bl.map fun q => q.1).map delimit).flatten by simp [Function.comp_def],
      decode_flatten_nat]
    simp [Function.comp_def]
  have dv : bitDecode (α := List ℕ) (bl.map fun q => delimit q.2.1).flatten =
      some ((bl.map fun q => ((Computability.decodeNat q.1, Computability.decodeNat q.2.1),
        Computability.decodeNat q.2.2)).map (·.1.2)) := by
    rw [show (bl.map fun q => delimit q.2.1).flatten =
      ((bl.map fun q => q.2.1).map delimit).flatten by simp [Function.comp_def],
      decode_flatten_nat]
    simp [Function.comp_def]
  have dc : bitDecode (α := List ℕ) (bl.map fun q => delimit q.2.2).flatten =
      some ((bl.map fun q => ((Computability.decodeNat q.1, Computability.decodeNat q.2.1),
        Computability.decodeNat q.2.2)).map (·.2)) := by
    rw [show (bl.map fun q => delimit q.2.2).flatten =
      ((bl.map fun q => q.2.2).map delimit).flatten by simp [Function.comp_def],
      decode_flatten_nat]
    simp [Function.comp_def]
  have dp : bitDecode (α := List ℕ) (nss.flatten.map delimit).flatten =
      some (nss.map fun ns => ns.map Computability.decodeNat).flatten := by
    rw [decode_flatten_nat, List.map_flatten]
  exact ⟨trivial, trivial, trivial, trivial, du, dp, trivial, trivial, du, dv, du, dv, du, dv, dc,
    dp, List.Forall₂.nil⟩

/-! ## The certificate side -/

/- The fields after the first `k` of a nested tuple. -/
def wRest : ℕ → List Bool → List Bool
  | 0, w => w
  | k + 1, w => field false true (wRest k w)

/- The raw tail ranks. -/
def wρ (w : List Bool) : List Bool := field true false w
/- The raw head ranks. -/
def wρh (w : List Bool) : List Bool := field true false (wRest 1 w)
/- The raw weights. -/
def wW (w : List Bool) : List Bool := field true false (wRest 2 w)
/- The raw tails. -/
def wU (w : List Bool) : List Bool := field true false (wRest 3 w)
/- The raw heads. -/
def wV (w : List Bool) : List Bool := wRest 4 w

theorem polyWRest : ∀ k, 0 < k → IsPolyTime (wRest k)
  | 1, _ => polyField false true
  | k + 2, _ => (polyWRest (k + 1) (by omega)).comp (polyField false true)

theorem polyWρ : IsPolyTime wρ := polyField true false
theorem polyWρh : IsPolyTime wρh := (polyWRest 1 (by omega)).comp (polyField true false)
theorem polyWW : IsPolyTime wW := (polyWRest 2 (by omega)).comp (polyField true false)
theorem polyWU : IsPolyTime wU := (polyWRest 3 (by omega)).comp (polyField true false)
theorem polyWV : IsPolyTime wV := polyWRest 4 (by omega)

/- Whether a bit string decodes as a certificate. -/
def wValid (w : List Bool) : Bool :=
  (undelimit w).isSome && (undelimitBlocks (wρ w)).isSome && (undelimit (wRest 1 w)).isSome &&
    (undelimitBlocks (wρh w)).isSome && (undelimit (wRest 2 w)).isSome &&
    (undelimitBlocks (wW w)).isSome && (undelimit (wRest 3 w)).isSome &&
    (undelimitBlocks (wU w)).isSome && (undelimitBlocks (wV w)).isSome

theorem isSome_decode_listNat (q : List Bool) :
    (bitDecode (α := List ℕ) q).isSome = (undelimitBlocks q).isSome := by
  rw [Bool.eq_iff_iff, isSome_decode_list]
  simp only [isSome_decode_nat, implies_true, and_true]
  exact Option.isSome_iff_exists.symm

theorem wValid_eq (w : List Bool) : wValid w = (bitDecode (α := Cert) w).isSome := by
  rw [Bool.eq_iff_iff]
  unfold wValid wρ wρh wW wU wV
  simp only [wRest, Bool.and_eq_true]
  cases h₁ : undelimit w with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_and, false_iff]
    rw [isSome_decode_pair, h₁]; simp
  | some pr =>
    obtain ⟨q₁, r₁⟩ := pr
    obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 h₁
    rw [isSome_decode_pair_delimit, field_fst, field_snd, ← isSome_decode_listNat]
    simp only [Option.isSome_some, true_and]
    cases h₂ : undelimit r₁ with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_and, and_false, false_iff,
        not_and]
      intro _ h; rw [isSome_decode_pair, h₂] at h; simp at h
    | some pr =>
      obtain ⟨q₂, r₂⟩ := pr
      obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 h₂
      rw [isSome_decode_pair_delimit, field_fst, field_snd, ← isSome_decode_listNat]
      simp only [Option.isSome_some]
      cases h₃ : undelimit r₂ with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, false_and, and_false, false_iff,
          not_and]
        intro _ _ h; rw [isSome_decode_pair, h₃] at h; simp at h
      | some pr =>
        obtain ⟨q₃, r₃⟩ := pr
        obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 h₃
        rw [isSome_decode_pair_delimit, field_fst, field_snd, ← isSome_decode_listNat]
        simp only [Option.isSome_some]
        cases h₄ : undelimit r₃ with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, false_and, and_false, false_iff,
            not_and]
          intro _ _ _ h; rw [isSome_decode_pair, h₄] at h; simp at h
        | some pr =>
          obtain ⟨q₄, q₅⟩ := pr
          obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 h₄
          rw [isSome_decode_pair_delimit, field_fst, field_snd, ← isSome_decode_listNat,
            ← isSome_decode_listNat]
          simp [and_assoc]

theorem polyWValid : IsPolyTime wValid := by
  have u₀ := polyUndelimitIsSome
  have b₁ := polyWρ.comp polyUndelimitBlocksIsSome
  have u₁ := (polyWRest 1 (by omega)).comp polyUndelimitIsSome
  have b₂ := polyWρh.comp polyUndelimitBlocksIsSome
  have u₂ := (polyWRest 2 (by omega)).comp polyUndelimitIsSome
  have b₃ := polyWW.comp polyUndelimitBlocksIsSome
  have u₃ := (polyWRest 3 (by omega)).comp polyUndelimitIsSome
  have b₄ := polyWU.comp polyUndelimitBlocksIsSome
  have b₅ := polyWV.comp polyUndelimitBlocksIsSome
  unfold wValid
  exact IsPolyTime.combine (· && ·) (IsPolyTime.combine (· && ·) (IsPolyTime.combine (· && ·)
    (IsPolyTime.combine (· && ·) (IsPolyTime.combine (· && ·) (IsPolyTime.combine (· && ·)
      (IsPolyTime.combine (· && ·) (IsPolyTime.combine (· && ·) u₀ b₁) u₁) b₂) u₂) b₃) u₃) b₄) b₅

/- The columns the verifier machine reads from a certificate. -/
def wCols (c : Cert) : List (List ℕ) :=
  [c.2.2.1, c.2.2.2.1, c.2.2.2.2, c.1, c.2.1, c.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2]

/- The scans that write the columns of `wCols`. -/
def wMaps : List (List Bool → List Bool) := [wW, wU, wV, wρ, wρh, wρ, wW, wU, wV]

/- The encoded columns read from a certificate. -/
def wEnc : List Bool → List Bool := framed wMaps

theorem polyWEnc : IsPolyTime wEnc := by
  apply polyFramed
  intro f hf
  simp only [wMaps, List.mem_cons, List.mem_nil_iff, or_false] at hf
  have := polyWρ; have := polyWρh; have := polyWW; have := polyWU; have := polyWV
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/- **The certificate columns.** A witness that decodes to a certificate `c` has encoded columns
decoding to `wCols c`. -/
theorem wEnc_decode {w : List Bool} {c : Cert} (h : bitDecode (α := Cert) w = some c) :
    bitDecode (α := List (List ℕ)) (wEnc w) = some (wCols c) := by
  open Cslib.Complexity.PolynomialEncoding in
  obtain ⟨ρ, ρh, W, U, V⟩ := c
  obtain ⟨q₁, r₁, rfl, d₁, h₁⟩ := decoded_pair_parts h
  obtain ⟨q₂, r₂, rfl, d₂, h₂⟩ := decoded_pair_parts h₁
  obtain ⟨q₃, r₃, rfl, d₃, h₃⟩ := decoded_pair_parts h₂
  obtain ⟨q₄, q₅, rfl, d₄, d₅⟩ := decoded_pair_parts h₃
  unfold wEnc
  rw [framed_eq]
  apply decode_flatten_cols
  simp only [wMaps, wCols, List.map_cons, List.map_nil, List.forall₂_cons, wρ, wρh, wW, wU, wV,
    wRest, field_fst, field_snd]
  exact ⟨d₃, d₄, d₅, d₁, d₂, d₁, d₃, d₄, d₅, List.Forall₂.nil⟩

end Domains.Biology.ComputationalBiology.KFlowWeightAssignment.Scan
