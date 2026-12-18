/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.Move
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
public import CSLibExt.Computability.CookLevin
public import Mathlib.Tactic.FinCases
public import MathlibExt.Computability.TuringMachine.Program

/-!
# Run the four traces

Keep one copy of the center for each target trace. Compare each resulting row byte-for-byte and
add one token per charged move, never per unit of the input threshold.
-/

@[expose] public section

section

open Turing Function MetaMathlibExt MetaMathlibExt.BitstringEncoding TM2Program TM2Embedding
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding

namespace Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.PathMachine

abbrev Bits := List Bool

def runRecords : Bits → List Bits → Option (Bits × ℕ)
  | row, [] => some (row, 0)
  | row, q :: qs => (MoveRecord.applyMove row q).bind fun after =>
    (runRecords after qs).map fun (last, cost) => (last, cost+1)

def verify (row trace : Bits) : Option (Bits × ℕ) :=
  (undelimitBlocks trace).bind (runRecords row)

lemma verify_nil (row : Bits) : verify row [] = some (row, 0) := rfl

lemma verify_cons (row record tail : Bits) :
    verify row (delimit record ++ tail) = (MoveRecord.applyMove row record).bind
      (fun after => (verify after tail).map fun (last, cost) => (last, cost+1)) := by
  unfold verify
  rw [blocks_delimit]
  cases h : undelimitBlocks tail with
  | none => cases MoveRecord.applyMove row record <;> rfl
  | some fs =>
    cases hh : MoveRecord.applyMove row record <;> simp [runRecords, hh]

lemma verify_bad {row trace : Bits} (hn : trace ≠ []) (hf : undelimit trace = none) :
    verify row trace = none := by
  cases trace with
  | nil => exact (hn rfl).elim
  | cons b t => simp [verify, undelimitBlocks, undelimitBlocksAux, hf]

inductive K | trace | work | count | move (k : MoveRecord.K)
  deriving DecidableEq

instance : Fintype K where
  elems := {K.trace, .work, .count} ∪ Finset.univ.image K.move
  complete k := by cases k <;> simp

inductive Label | loop | bump | split (l : PairSplit.Lab) | move (l : MoveRecord.Label) | yes | no
  deriving DecidableEq

def parseKey : PairSplit.K → K
  | .input => .trace | .scratch => .work | .left => .move .raw

def parseEmb : SEmb (fun _ : PairSplit.K => Bool) (fun _ : K => Bool) where
  e := parseKey
  inj i j h := by cases i <;> cases j <;> cases h <;> rfl
  ι _ := Equiv.refl Bool

def moveEmb : SEmb (fun _ : MoveRecord.K => Bool) (fun _ : K => Bool) where
  e := .move
  inj _ _ h := K.move.inj h
  ι _ := Equiv.refl Bool

def parseLabel : PairSplit.Lab → Label
  | .good => .move MoveRecord.start | .bad => .no | l => .split l

def moveLabel : MoveRecord.Label → Label
  | .yes => .bump | .no => .no | l => .move l

def prog : Label → TM2.Stmt (fun _ : K => Bool) Label Bool
  | .loop => .peek .trace (fun _ x => x.isNone) <| .branch id
      (.goto fun _ => .yes) (.goto fun _ => .split .read)
  | .bump => incr .count true .loop
  | .split l => mapS parseEmb parseLabel (PairSplit.prog l)
  | .move l => mapS moveEmb moveLabel (MoveRecord.prog l)
  | .yes | .no => .halt

private lemma pOK : Embeds parseEmb parseLabel PairSplit.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma mOK : Embeds moveEmb moveLabel MoveRecord.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

def init (row trace : Bits) (count : ℕ) : K → Bits
  | .trace => trace | .work => [] | .count => List.replicate count true
  | .move k => MoveRecord.init row [] k

private lemma loop_nonempty {trace : Bits} (ht : trace ≠ []) (row : Bits) (c : ℕ) (v : Bool) :
    Run prog 1 ⟨some .loop, v, init row trace c⟩ ⟨some (.split .read), false,
      init row trace c⟩ := by
  apply Run.single
  cases trace <;> simp_all [prog, init, TM2.stepAux]

private lemma add_count (row trace : Bits) (c : ℕ) (v : Bool) :
    Run prog 1 ⟨some .bump, v, init row trace c⟩ ⟨some .loop, v, init row trace (c+1)⟩ := by
  have he := incr_run (M := prog) (k := K.count) (u := true) (self := Label.bump)
    (next := Label.loop) rfl v (init row trace c)
  have h : update (init row trace c) K.count (true :: init row trace c K.count) =
      init row trace (c+1) := by
    funext k
    cases k <;> simp [init, update, List.replicate_succ]
  rw [h] at he
  exact he

private lemma split_first {trace : Bits} (ht : trace ≠ []) (row : Bits) (c : ℕ) (v : Bool) :
    ∃ v' S, RunLe prog (trace.length+2) ⟨some .loop, v, init row trace c⟩
      ⟨some (if (undelimit trace).isSome then .move MoveRecord.start else .no), v', S⟩ ∧
      ∀ record tail, undelimit trace = some (record, tail) →
        S .trace = tail ∧ S .work = [] ∧ S .count = List.replicate c true ∧
        ∀ k, S (.move k) = MoveRecord.init row record k := by
  have hin : Agree parseEmb (PairSplit.st trace [] []) (init row trace c) := by
    intro k
    cases k <;> simp [parseEmb, parseKey, PairSplit.st, init, MoveRecord.init]
  obtain ⟨v', S, hr, hf, ho⟩ := PairSplit.run_embedded parseEmb parseLabel pOK trace false
    (init row trace c) hin
  have hfirst := (loop_nonempty ht row c v).le (Nat.le_refl _)
  refine ⟨v', S, ?_, ?_⟩
  · cases he : undelimit trace <;>
      simpa [he, parseLabel, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hfirst.trans hr
  · intro record tail he
    have A := ho record tail he
    have count_frame : S .count = List.replicate c true := by
      apply hf
      intro k; cases k <;> decide
    refine ⟨?_, ?_, count_frame, ?_⟩
    · simpa [parseEmb, parseKey, PairSplit.st] using A .input
    · simpa [parseEmb, parseKey, PairSplit.st] using A .scratch
    intro k
    cases k with
    | raw => simpa [parseEmb, parseKey, PairSplit.st, MoveRecord.init] using A .left
    | parseWork => exact hf _ (fun a => by cases a <;> decide)
    | row => exact hf _ (fun a => by cases a <;> decide)
    | norm j => exact hf _ (fun a h => by cases a <;> cases h)
    | rev j => exact hf _ (fun a h => by cases a <;> cases h)

lemma run {B : ℕ} (row trace : Bits) (c : ℕ) (v : Bool) (hb : row.length + trace.length ≤ B) :
    ∃ v' T, RunLe prog (trace.length * (500*(B+1)) + 1) ⟨some .loop, v, init row trace c⟩
      ⟨some (if (verify row trace).isSome then .yes else .no), v', T⟩ ∧
      ∀ last k, verify row trace = some (last, k) → T = init last [] (c+k) := by
  generalize he : trace.length = n at hb ⊢
  induction n using Nat.strongRecOn generalizing row trace c v with
  | ind n ih =>
    cases hn : trace with
    | nil =>
      subst trace
      have h : Run prog 1 ⟨some .loop, v, init row [] c⟩ ⟨some .yes, true, init row [] c⟩ := by
        apply Run.single
        simp [prog, init, TM2.stepAux]
      refine ⟨true, init row [] c, ?_, ?_⟩
      · simpa [← he, verify_nil] using h.le (Nat.le_refl _)
      · intro last k ht
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ht)
        simp
    | cons b bs =>
      rw [← hn]
      have hne : trace ≠ [] := by rw [hn]; simp
      obtain ⟨v₁, S₁, h1, sp⟩ := split_first hne row c v
      have hp : trace.length + 2 ≤ 500*(B+1) := by omega
      have hnpos : 1 ≤ n := by rw [← he, hn]; simp
      have big : 500*(B+1) ≤ n * (500*(B+1)) + 1 := by
        have hm := Nat.mul_le_mul_right (500*(B+1)) hnpos
        simpa using hm.trans (Nat.le_add_right _ 1)
      cases hd : undelimit trace with
      | none =>
        have hbad := verify_bad (row := row) hne hd
        exact ⟨v₁, S₁, by simpa [hd, hbad] using h1.mono (hp.trans big),
          fun _ _ h => by simp [hbad] at h⟩
      | some p =>
        obtain ⟨record, tail⟩ := p
        obtain ⟨sTrace, sWork, sCount, sMove⟩ := sp record tail hd
        have hstart : Agree moveEmb (MoveRecord.init row record) S₁ := by
          intro k
          simpa [moveEmb] using sMove k
        obtain ⟨v₂, T₂, r2, post⟩ := MoveRecord.run row record v₁
        obtain ⟨S₂, h2, ha, hf⟩ := runLe_embed moveLabel mOK r2 hstart
        have ha' (k : MoveRecord.K) : S₂ (.move k) = T₂ k := by
          simpa [moveEmb] using ha k
        have hframe := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hd
        have hlen := congrArg List.length hframe
        simp only [List.length_append, length_delimit] at hlen
        have h1' : RunLe prog (trace.length+2) ⟨some .loop, v, init row trace c⟩
            ⟨some (moveLabel MoveRecord.start), v₁, S₁⟩ := by
              simpa [hd, moveLabel, MoveRecord.start] using h1
        have hleft : trace.length+2 + (15*row.length+400*record.length+30) + 1 ≤ 500*(B+1) := by
          omega
        have hv := verify_cons row record tail
        rw [← hframe] at hv
        cases hm : MoveRecord.applyMove row record with
        | none =>
          rw [hm] at hv
          have hno : verify row trace = none := hv
          have hh := h1'.trans h2
          exact ⟨v₂, S₂, by simpa [hm, moveLabel, hno] using hh.mono (by omega :
            trace.length+2 + (15*row.length+400*record.length+30) ≤ n*(500*(B+1))+1),
            fun _ _ h => by simp [hno] at h⟩
        | some after =>
          have hsize : after.length = row.length := MoveRecord.applyMove_length hm
          have hpart : S₂ = init after tail c := by
            funext k
            cases k with
            | move k => exact (ha' k).trans (congrFun (post after hm) k)
            | trace => exact (hf .trace (fun j h => by cases h)).trans sTrace
            | work => exact (hf .work (fun j h => by cases h)).trans sWork
            | count => exact (hf .count (fun j h => by cases h)).trans sCount
          have h2' : RunLe prog (15*row.length+400*record.length+30)
              ⟨some (moveLabel MoveRecord.start), v₁, S₁⟩ ⟨some .bump, v₂, init after tail c⟩ := by
            simpa only [hm, Option.isSome_some, ite_true, moveLabel, hpart] using h2
          have h3 := (add_count after tail c v₂).le (Nat.le_refl _)
          have hl' : tail.length < n := by omega
          have hb' : after.length + tail.length ≤ B := by omega
          obtain ⟨v₃, S₃, hrest, hout⟩ := ih tail.length hl' after tail (c+1) v₂ rfl hb'
          have htot : trace.length+2+(15*row.length+400*record.length+30)+1+
              (tail.length*(500*(B+1))+1) ≤ n*(500*(B+1))+1 := by
            have ht := Nat.mul_le_mul_right (500*(B+1)) (show tail.length+1 ≤ n by omega)
            rw [Nat.add_mul] at ht
            omega
          refine ⟨v₃, S₃, ?_, ?_⟩
          · have hh := (((h1'.trans h2').trans h3).trans hrest).mono htot
            rw [hv, hm]
            simpa only [Option.bind_some, Option.isSome_map] using hh
          · intro last k ht
            rw [hv, hm] at ht
            obtain ⟨⟨z, d⟩, hz, heq⟩ := Option.map_eq_some_iff.mp ht
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hout z d hz

end Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.PathMachine

end

section

namespace Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.ByteEquality

open Turing Function MetaMathlibExt.TM2Program

variable {K L : Type} [DecidableEq K]

/- Destructive byte equality, requiring both stacks to end at the same time. -/
def stmt (a b : K) (self yes no : L) : TM2.Stmt (fun _ : K => Bool) L Bool :=
  .peek a (fun _ x => x.isNone) <| .branch id
    (.peek b (fun _ x => x.isNone) <| .branch id (.goto fun _ => yes) (.goto fun _ => no))
    (.pop a (fun _ x => x.getD false) <| .peek b (fun bit x => x == some bit) <| .branch id
      (.pop b (fun _ _ => false) (.goto fun _ => self)) (.goto fun _ => no))

/- At most `xs.length + 1` steps on arbitrary input bytes. Success clears
exactly the compared stacks, and preserves every other stack. -/
theorem run {M : L → TM2.Stmt (fun _ : K => Bool) L Bool}
    {a b : K} {self yes no : L} (hm : M self = stmt a b self yes no) (hne : a ≠ b)
    (xs ys : List Bool) (S : K → List Bool) (v : Bool) (ha : S a = xs) (hb : S b = ys) :
    ∃ w T, RunLe M (xs.length + 1) ⟨some self, v, S⟩
      ⟨some (if xs = ys then yes else no), w, T⟩ ∧
      (xs = ys → T = update (update S a []) b []) := by
  induction xs generalizing ys S v with
  | nil =>
    cases ys with
    | nil =>
      have hA : update S a [] = S := by rw [← ha, update_eq_self]
      have hB : update S b [] = S := by rw [← hb, update_eq_self]
      refine ⟨true, S, ?_, fun _ => by rw [hA, hB]⟩
      exact (Run.single (by simp [hm, stmt, TM2.stepAux, ha, hb])).le le_rfl
    | cons y ys =>
      refine ⟨false, S, ?_, by simp⟩
      exact (Run.single (by simp [hm, stmt, TM2.stepAux, ha, hb])).le le_rfl
  | cons x xs ih =>
    let S₁ := update S a xs
    cases ys with
    | nil =>
      refine ⟨false, S₁, ?_, by simp⟩
      apply Run.le (n := 1)
      · apply Run.single
        simp [hm, stmt, TM2.stepAux, ha, hb, S₁, update_of_ne hne.symm]
      · simp
    | cons y ys =>
      by_cases hxy : x = y
      · subst y
        let S₂ := update S₁ b ys
        have h₁ : Run M 1 ⟨some self, v, S⟩ ⟨some self, false, S₂⟩ := by
          apply Run.single
          simp [hm, stmt, TM2.stepAux, ha, hb, S₁, S₂, update_of_ne hne.symm]
        obtain ⟨w, T, hr, hout⟩ := ih ys S₂ false
          (by simp [S₂, S₁, update_of_ne hne]) (by simp [S₂])
        refine ⟨w, T, ?_, ?_⟩
        · simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using (h₁.le le_rfl).trans hr
        · intro he
          rw [hout (List.cons.inj he).2]
          funext k
          by_cases hkb : k = b
          · subst k; simp
          · by_cases hka : k = a
            · subst k; simp [update_of_ne hne]
            · simp [S₂, S₁, update_of_ne hka, update_of_ne hkb]
      · refine ⟨false, S₁, ?_, by simp [hxy]⟩
        apply Run.le (n := 1)
        · apply Run.single
          simp [hm, stmt, TM2.stepAux, ha, hb, S₁, update_of_ne hne.symm, hxy, Ne.symm hxy]
        · simp

end Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.ByteEquality

end

section

/- Four raw-path jobs. Only the three paths out of the saved center are charged. -/
namespace Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.PathSequence

open Turing Function MetaMathlibExt
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding

abbrev Bits := List Bool

inductive Job | center | target (i : Fin 3)
  deriving DecidableEq

abbrev Traces := Job → Bits
abbrev Targets := Fin 3 → Bits
abbrev Counts := Bool → Nat

def charged : Job → Bool
  | .center => false
  | .target _ => true

inductive K | trace (job : Job) | target (i : Fin 3) | counter (b : Bool)
  | saved | tmp | cell (k : PathMachine.K)
  deriving DecidableEq

abbrev K.count : K := .counter true
abbrev K.freeCount : K := .counter false
abbrev current : K := .cell (.move .row)

inductive CopyJob | save | restore (i : Fin 3)
  deriving DecidableEq

inductive Label | path (j : Job) (l : PathMachine.Label) | copy1 (j : CopyJob)
  | copy2 (j : CopyJob) | clear | equal (i : Fin 3) | yes | no
  deriving DecidableEq

instance : Fintype Job where
  elems := {Job.center} ∪ Finset.univ.image Job.target
  complete j := by cases j <;> simp

instance : Fintype CopyJob where
  elems := {CopyJob.save} ∪ Finset.univ.image CopyJob.restore
  complete j := by cases j <;> simp

@[instance_reducible] def recordLabels : Fintype MoveRecord.Label where
  elems := {MoveRecord.Label.yes, .no} ∪ Finset.univ.image MoveRecord.Label.parse ∪
    Finset.univ.image MoveRecord.Label.norm ∪ Finset.univ.image MoveRecord.Label.move
  complete l := by cases l <;> simp
attribute [local instance] recordLabels

@[instance_reducible] def pathLabels : Fintype PathMachine.Label where
  elems := {PathMachine.Label.loop, .bump, .yes, .no} ∪
    Finset.univ.image PathMachine.Label.split ∪ Finset.univ.image PathMachine.Label.move
  complete l := by cases l <;> simp
attribute [local instance] pathLabels

instance : Fintype K where
  elems := {K.saved, .tmp} ∪ Finset.univ.image K.trace ∪ Finset.univ.image K.target ∪
    Finset.univ.image K.counter ∪ Finset.univ.image K.cell
  complete k := by cases k <;> simp

instance : Fintype Label where
  elems := {Label.clear, .yes, .no} ∪ Finset.univ.image Label.copy1 ∪
    Finset.univ.image Label.copy2 ∪ Finset.univ.image Label.equal ∪
    Finset.univ.image (fun p : Job × PathMachine.Label => Label.path p.1 p.2)
  complete l := by cases l <;> simp

def key (j : Job) : PathMachine.K → K
  | .trace => .trace j
  | .count => .counter (charged j)
  | k => .cell k

def emb (j : Job) : SEmb (fun _ : PathMachine.K => Bool) (fun _ : K => Bool) where
  e := key j
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  ι _ := Equiv.refl _

abbrev start : Label := .path .center .loop
abbrev enter (i : Fin 3) : Label := .copy1 (.restore i)

def nextCharge (i : Fin 3) : Label :=
  if h : i.val + 1 < 3 then enter ⟨i.val + 1, h⟩ else .yes

def nextPath : Job → Label
  | .center => .copy1 .save
  | .target i => .equal i

def pathLabel (j : Job) : PathMachine.Label → Label
  | .yes => nextPath j
  | .no => .no
  | l => .path j l

def src : CopyJob → K
  | .save => current
  | .restore _ => .saved

def dst : CopyJob → K
  | .save => .saved
  | .restore _ => current

def nextCopy : CopyJob → Label
  | .save => .clear
  | .restore i => .path (.target i) .loop

def prog : Label → TM2.Stmt (fun _ : K => Bool) Label Bool
  | .path j l => mapS (emb j) (pathLabel j) (PathMachine.prog l)
  | .copy1 j => moveB (src j) .tmp some id (.copy1 j) (.copy2 j)
  | .copy2 j => splitB .tmp (src j) (dst j) some id id (.copy2 j) (nextCopy j)
  | .clear => cleanS [current] .clear (enter 0)
  | .equal i => ByteEquality.stmt current (.target i) (.equal i) (nextCharge i) .no
  | .yes | .no => .halt

private theorem embeds_path (j : Job) : Embeds (emb j) (pathLabel j) PathMachine.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

noncomputable abbrev component : Host.Comp where
  K := K
  Γ := fun _ => Bool
  L := Label
  prog := prog
  ks := Finset.univ.toList
  ks_nodup := Finset.nodup_toList _
  mem_ks := by simp

def layout (row : Bits) (p : Traces) (d : Targets) (center : Bits) (c : Counts) : K → Bits
  | .trace j => p j
  | .target i => d i
  | .counter b => cnt true (c b)
  | .saved => center
  | .tmp => []
  | .cell k => PathMachine.init row [] 0 k

abbrev init (seed : Bits) (p : Traces) (d : Targets) : K → Bits := layout seed p d [] (fun _ => 0)

private theorem row_update (row out : Bits) (p : Traces) (d : Targets) (s : Bits) (c : Counts) :
    update (layout row p d s c) current out = layout out p d s c := by
  funext k
  cases k with
  | cell k =>
    cases k with
    | move q => cases q <;> simp [current, layout, PathMachine.init, MoveRecord.init]
    | _ => simp [current, layout, PathMachine.init]
  | _ => simp [current, layout]

private theorem saved_update (row out : Bits) (p : Traces) (d : Targets) (s : Bits) (c : Counts) :
    update (layout row p d s c) K.saved out = layout row p d out c := by
  funext k; cases k <;> simp [layout]

private theorem target_update (row : Bits) (p : Traces) (d : Targets) (s : Bits) (c : Counts)
    (i : Fin 3) : update (layout row p d s c) (.target i) []
      = layout row p (update d i []) s c := by
  funext k
  cases k with
  | target j =>
    by_cases h : j = i
    · subst j; simp [layout]
    · have hn : K.target j ≠ K.target i := fun h' => h (K.target.inj h')
      simp only [layout, update_of_ne h, update_of_ne hn]
  | _ => simp [layout]

private theorem equality_run (i : Fin 3) (a b : Bits) (S : K → Bits) (v : Bool)
    (ha : S current = a) (hb : S (.target i) = b) :
    ∃ w T, RunLe prog (a.length + 1) ⟨some (.equal i), v, S⟩
      ⟨some (if a = b then nextCharge i else .no), w, T⟩ ∧
      (a = b → T = update (update S current []) (.target i) []) :=
  ByteEquality.run (M := prog) (self := .equal i) (yes := nextCharge i) (no := .no)
    rfl (by intro h; cases h) a b S v ha hb

/- The pure path result has unchanged row length and uses at most one move
per raw trace bit. Only the existing one-record length law is used. -/
theorem verify_bounds {row trace last : Bits} {k : Nat}
    (h : PathMachine.verify row trace = some (last, k)) :
    last.length = row.length ∧ k ≤ trace.length := by
  generalize hn : trace.length = n at h ⊢
  induction n using Nat.strongRecOn generalizing row trace last k with
  | ind n ih =>
    by_cases hz : trace = []
    · subst trace
      rw [PathMachine.verify_nil] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨rfl, Nat.zero_le _⟩
    · cases hu : undelimit trace with
      | none => rw [PathMachine.verify_bad hz hu] at h; cases h
      | some fields =>
        obtain ⟨record, tail⟩ := fields
        have hf := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
        have hlen := congrArg List.length hf
        simp only [List.length_append, length_delimit] at hlen
        rw [hf, PathMachine.verify_cons] at h
        obtain ⟨after, ha, hrest⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨out, aux⟩, haux, he⟩ := Option.map_eq_some_iff.mp hrest
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        obtain ⟨hr, hc⟩ := ih tail.length (by omega) haux rfl
        exact ⟨hr.trans (MoveRecord.applyMove_length ha), by omega⟩

def pathCost (B : Nat) := B * (500 * (B + 1)) + 1
def chargedCost (B : Nat) := pathCost B + (3 * B + 3)
def budget (B : Nat) := 4 * pathCost B + 12 * B + 12

private theorem path_run (j : Job) (row : Bits) (p : Traces) (d : Targets) (s : Bits) (c : Counts)
    (v : Bool) (B : Nat) (hb : row.length + (p j).length ≤ B) :
    ∃ w T, RunLe prog (pathCost B) ⟨some (.path j .loop), v, layout row p d s c⟩
      ⟨some (if (PathMachine.verify row (p j)).isSome then nextPath j else .no), w, T⟩ ∧
      ∀ last k, PathMachine.verify row (p j) = some (last, k) →
        T = layout last (update p j []) d s (update c (charged j) (c (charged j) + k)) := by
  obtain ⟨w, U, hr, hout⟩ := PathMachine.run (B := B) row (p j) (c (charged j)) v hb
  have hag : Agree (emb j) (PathMachine.init row (p j) (c (charged j))) (layout row p d s c) := by
    intro k; cases k <;> exact (List.map_id _).symm
  obtain ⟨T, h, hA, hF⟩ := runLe_embed (pathLabel j) (embeds_path j) hr hag
  have hcost : (p j).length * (500 * (B + 1)) + 1 ≤ pathCost B :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega : (p j).length ≤ B)) 1
  refine ⟨w, T, ?_, ?_⟩
  · cases hv : PathMachine.verify row (p j) <;> simpa [hv, pathLabel] using h.mono hcost
  · intro last k hk
    have he := hout last k hk
    rw [he] at hA
    funext q
    cases q with
    | trace t =>
      by_cases ht : t = j
      · subst t; simpa [emb, key, PathMachine.init, layout] using hA .trace
      · have hf := hF (.trace t) (by intro r; cases r <;> simp [emb, key, Ne.symm ht])
        simpa [layout, update_of_ne ht] using hf
    | counter b =>
      by_cases ht : b = charged j
      · subst b; simpa [emb, key, PathMachine.init, layout] using hA .count
      · have hf := hF (.counter b) (by intro r; cases r <;> simp [emb, key, Ne.symm ht])
        simpa [layout, update_of_ne ht] using hf
    | cell r =>
      cases r with
      | trace => exact hF _ (by intro q e; cases q <;> cases e)
      | count => exact hF _ (by intro q e; cases q <;> cases e)
      | work => exact hA .work
      | move r => exact (hA (.move r)).trans (List.map_id _)
    | _ => exact hF _ (by intro r e; cases r <;> cases e)

private theorem copy_run (j : CopyJob) (p : Bits) (S : K → Bits) (v : Bool)
    (hs : S (src j) = p) (hd : S (dst j) = []) (ht : S .tmp = []) :
    RunLe prog (2 * p.length + 2) ⟨some (.copy1 j), v, S⟩
      ⟨some (nextCopy j), false, update S (dst j) p⟩ := by
  have hab : src j ≠ dst j := by cases j <;> simp [src, dst, current]
  have hat : src j ≠ .tmp := by cases j <;> simp [src, current]
  have hbt : dst j ≠ .tmp := by cases j <;> simp [dst, current]
  obtain ⟨T, h, ha, hT, hb, hf⟩ := copyB_run (M := prog) (a := src j) (b := dst j) (t := K.tmp)
    (da := some) (dt := some) (ga := id) (gb := id) (gt := id)
    (first := .copy1 j) (second := .copy2 j) (next := nextCopy j)
    rfl rfl hab hat hbt (fun _ => rfl) (fun _ => rfl) p [] v S (by simpa
      using hs) rfl (by rw [ht]; rfl)
  have he : T = update S (dst j) p := by
    funext k
    by_cases hkb : k = dst j
    · subst k; simpa [hd] using hb
    · rw [update_of_ne hkb]
      by_cases hka : k = src j
      · subst k; exact ha
      · by_cases hkt : k = .tmp
        · subst k; exact hT
        · exact hf k hka hkb hkt
  exact he ▸ h.le le_rfl

private theorem save_run (center : Bits) (p : Traces) (d : Targets) (c : Counts) (v : Bool) :
    RunLe prog (3 * center.length + 3) ⟨some (.copy1 .save), v, layout center p d [] c⟩
      ⟨some (enter 0), Flag.tag false, layout [] p d center c⟩ := by
  have h₁ := copy_run .save center (layout center p d [] c) v rfl rfl rfl
  rw [show dst .save = K.saved from rfl, saved_update] at h₁
  have h₂ := clean_run (M := prog) (ks := [current]) (self := Label.clear) (next := enter 0) rfl
    (by simp) center.length false (layout center p d center c)
      (by intro k hk; simp at hk; subst k; rfl)
  have he : (fun k => if k ∈ [current] then [] else layout center p d center c k) =
      layout [] p d center c := by
    rw [← row_update center [] p d center c]
    funext k
    by_cases hk : k = current <;> simp [hk]
  rw [he] at h₂
  exact (h₁.trans h₂).mono (by omega)

/- The raw result of one charged job: exact byte equality with its target. -/
def charge (row trace target : Bits) : Option Nat :=
  (PathMachine.verify row trace).bind fun (last, k) => if last = target then some k else none

private theorem charged_run (i : Fin 3) (s : Bits) (p : Traces) (d : Targets) (c : Counts)
    (v : Bool) (B : Nat) (hb : s.length + (p (.target i)).length ≤ B) :
    ∃ w T, RunLe prog (chargedCost B) ⟨some (enter i), v, layout [] p d s c⟩
      ⟨some (if (charge s (p (.target i)) (d i)).isSome then nextCharge i else .no), w, T⟩ ∧
      ∀ k, charge s (p (.target i)) (d i) = some k →
        T = layout [] (update p (.target i) []) (update d i []) s (update c true (c true + k)) := by
  let p' := update p (Job.target i) []
  have h₀ := copy_run (.restore i) s (layout [] p d s c) v rfl rfl rfl
  rw [show dst (.restore i) = current from rfl, row_update] at h₀
  obtain ⟨v₁, S₁, h₁, hout⟩ := path_run (.target i) s p d s c false B hb
  cases hp : PathMachine.verify s (p (.target i)) with
  | none =>
    have h := (h₀.trans h₁).mono (show 2 * s.length + 2 + pathCost B ≤ chargedCost B by
      unfold chargedCost; omega)
    exact ⟨v₁, S₁, by simpa [charge, hp] using h, fun _ hk => by simp [charge, hp] at hk⟩
  | some r =>
    obtain ⟨last, k⟩ := r
    let c' := update c true (c true + k)
    have he := hout last k hp
    have hl := (verify_bounds hp).1
    have h₁' : RunLe prog (pathCost B) ⟨some (.path (.target i) .loop), false, layout s p d s c⟩
        ⟨some (.equal i), v₁, layout last p' d s c'⟩ := by
      simpa [hp, nextPath, he, charged, p', c'] using h₁
    obtain ⟨v₂, S₂, h₂, hS₂⟩ := equality_run i last (d i) (layout last p' d s c') v₁ rfl rfl
    have h := ((h₀.trans h₁').trans h₂).mono
      (show 2 * s.length + 2 + pathCost B + (last.length + 1) ≤ chargedCost B by
        unfold chargedCost; omega)
    refine ⟨v₂, S₂, ?_, ?_⟩
    · by_cases hEq : last = d i <;> simpa [charge, hp, hEq] using h
    · intro n hn
      by_cases hEq : last = d i
      · have hk : k = n := by simpa [charge, hp, hEq] using hn
        subst n
        rw [hS₂ hEq, row_update, target_update]
      · simp [charge, hp, hEq] at hn

/- Run an ordered list of charged jobs with the same saved center. -/
def charges (s : Bits) (p : Traces) (d : Targets) : List (Fin 3) → Option Nat
  | [] => some 0
  | i :: is => (charge s (p (.target i)) (d i)).bind fun k =>
      (charges s p d is).map (k + ·)

def verify (seed : Bits) (p : Traces) (d : Targets) : Option Nat :=
  (PathMachine.verify seed (p .center)).bind fun (s, _) => charges s p d [0, 1, 2]

private theorem charge_count_le {row trace target : Bits} {k : Nat}
    (h : charge row trace target = some k) : k ≤ trace.length := by
  obtain ⟨⟨last, m⟩, hv, hh⟩ := Option.bind_eq_some_iff.mp h
  by_cases hm : last = target
  · have hk : m = k := by simpa [hm] using hh
    simpa only [hk] using (verify_bounds hv).2
  · simp [hm] at hh

private theorem charges_count_le (s : Bits) (p : Traces) (d : Targets) (is : List (Fin 3))
    {k : Nat} (h : charges s p d is = some k) :
    k ≤ (is.map fun i => (p (.target i)).length).sum := by
  induction is generalizing k with
  | nil => simpa [charges] using h.symm
  | cons i is ih =>
    change ((charge s (p (.target i)) (d i)).bind fun m => (charges s p d is).map (m + ·)) = _ at h
    obtain ⟨m, hm, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, htail, rfl⟩ := Option.map_eq_some_iff.mp ht
    exact Nat.add_le_add (charge_count_le hm) (ih htail)

/- Only the three charged streams contribute physical count tokens. -/
theorem verify_count_le {seed : Bits} {p : Traces} {d : Targets} {k : Nat}
    (h : verify seed p d = some k) :
    k ≤ (p (.target 0)).length + (p (.target 1)).length + (p (.target 2)).length := by
  obtain ⟨⟨s, _⟩, _, ht⟩ := Option.bind_eq_some_iff.mp h
  simpa [Nat.add_assoc] using charges_count_le s p d [0, 1, 2] ht

noncomputable def budgetPoly : Polynomial Nat :=
  let x : Polynomial Nat := Polynomial.X
  Polynomial.C 4 * (x * (Polynomial.C 500 * (x + 1)) + 1) + Polynomial.C 12 * x + Polynomial.C 12

@[simp] theorem budgetPoly_eval (n : Nat) : budgetPoly.eval n = budget n := by
  simp [budgetPoly, budget, pathCost]

def entry : List (Fin 3) → Label
  | [] => .yes
  | i :: _ => enter i

def linked : List (Fin 3) → Prop
  | [] => True
  | i :: is => nextCharge i = entry is ∧ linked is

private theorem charges_update (s : Bits) (p : Traces) (d : Targets) (i : Fin 3)
    (is : List (Fin 3)) (hi : i ∉ is) :
    charges s (update p (.target i) []) (update d i []) is = charges s p d is := by
  induction is with
  | nil => rfl
  | cons j js ih =>
    have hij : j ≠ i := by intro h; subst j; exact hi (by simp)
    have hik : Job.target j ≠ Job.target i := fun h => hij (Job.target.inj h)
    simp only [charges, update_of_ne hij, update_of_ne hik, ih (fun h => hi (by simp [h]))]

private theorem charges_run (s : Bits) (p : Traces) (d : Targets) (c : Counts) (v : Bool) (B : Nat)
    (hsize : ∀ i, s.length + (p (.target i)).length ≤ B)
    (is : List (Fin 3)) (hlink : linked is) (hnd : is.Nodup) :
    ∃ w T, RunLe prog (is.length * chargedCost B) ⟨some (entry is), v, layout [] p d s c⟩
      ⟨some (if (charges s p d is).isSome then .yes else .no), w, T⟩ ∧
      ∀ k, charges s p d is = some k → T K.count = cnt true (c true + k) := by
  induction is generalizing p d c v with
  | nil =>
    refine ⟨v, layout [] p d s c, ?_, ?_⟩
    · simpa [entry, charges] using RunLe.refl 0 (M := prog) ⟨some Label.yes, v, layout [] p d s c⟩
    · intro k hk
      have hk' : 0 = k := by simpa [charges] using hk
      subst k; rfl
  | cons i is ih =>
    obtain ⟨hi, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hn, hl⟩ := hlink
    obtain ⟨v₁, S₁, h₁, hout⟩ := charged_run i s p d c v B (hsize i)
    cases hp : charge s (p (.target i)) (d i) with
    | none =>
      have hcap : chargedCost B ≤ (is.length + 1) * chargedCost B := by
        rw [Nat.succ_mul is.length (chargedCost B)]; omega
      refine ⟨v₁, S₁, ?_, ?_⟩
      · simpa [charges, hp, entry] using h₁.mono hcap
      · intro _ hk; simp [charges, hp] at hk
    | some k =>
      let p' := update p (.target i) []
      let d' := update d i []
      let c' := update c true (c true + k)
      have he := hout k hp
      have hsize' (j : Fin 3) : s.length + (p' (.target j)).length ≤ B := by
        by_cases hh : j = i
        · subst j; have h := hsize i; simp [p']; omega
        · have hne : Job.target j ≠ Job.target i := fun h => hh (Job.target.inj h)
          simpa [p', update_of_ne hne] using hsize j
      obtain ⟨v₂, S₂, h₂, hs₂⟩ := ih p' d' c' v₁ hsize' hl hnd'
      have hc : charges s p' d' is = charges s p d is := charges_update s p d i is hi
      have h₁' : RunLe prog (chargedCost B) ⟨some (enter i), v, layout [] p d s c⟩
          ⟨some (entry is), v₁, layout [] p' d' s c'⟩ := by
        simpa [hp, hn, he, p', d', c'] using h₁
      have h := (h₁'.trans h₂).mono (show chargedCost B + is.length * chargedCost B ≤
          (is.length + 1) * chargedCost B by rw [Nat.succ_mul is.length (chargedCost B)]; omega)
      refine ⟨v₂, S₂, ?_, ?_⟩
      · simpa [charges, hp, hc, entry] using h
      · intro m hm
        have hm' : (charges s p d is).map (k + ·) = some m := by simpa [charges, hp] using hm
        obtain ⟨tail, ht, heq⟩ := Option.map_eq_some_iff.mp hm'
        subst m
        have ht' : charges s p' d' is = some tail := hc.trans ht
        simpa [c', Nat.add_assoc] using hs₂ tail ht'

def inputSize (seed : Bits) (p : Traces) (d : Targets) : Nat :=
  seed.length + (p .center).length + (p (.target 0)).length + (p (.target 1)).length +
    (p (.target 2)).length + (d 0).length + (d 1).length + (d 2).length

/- On arbitrary input bits, run job zero (uncharged), then run jobs 1–3
from independent copies of its output, with exact byte comparisons. A yes
endpoint exposes precisely the charged count on `K.count`. -/
theorem run (seed : Bits) (p : Traces) (d : Targets) (v : Bool) :
    ∃ w T, RunLe prog (budget (inputSize seed p d)) ⟨some start, v, init seed p d⟩
      ⟨some (if (verify seed p d).isSome then .yes else .no), w, T⟩ ∧
      ∀ k, verify seed p d = some k → T K.count = cnt true k := by
  let B := inputSize seed p d
  have hb : seed.length + (p .center).length ≤ B := by unfold B inputSize; omega
  obtain ⟨v₀, S₀, h₀, hS₀⟩ := path_run .center seed p d [] (fun _ => 0) v B hb
  cases hp : PathMachine.verify seed (p .center) with
  | none =>
    have h : pathCost B ≤ budget B := by unfold budget; omega
    exact ⟨v₀, S₀, by simpa [verify, hp] using h₀.mono h, fun _ hk => by simp [verify, hp] at hk⟩
  | some r =>
    obtain ⟨s, free⟩ := r
    let p' := update p Job.center []
    let c : Counts := update (fun _ => 0) false free
    have he := hS₀ s free hp
    have hs := (verify_bounds hp).1
    have h₀' : RunLe prog (pathCost B) ⟨some start, v, init seed p d⟩
        ⟨some (.copy1 .save), v₀, layout s p' d [] c⟩ := by
      simpa [hp, he, nextPath, charged, p', c] using h₀
    have h₁ := save_run s p' d c v₀
    have hsize (i : Fin 3) : s.length + (p' (.target i)).length ≤ B := by
      have hne : Job.target i ≠ Job.center := by intro h; cases h
      rw [hs]
      simp only [p', update_of_ne hne]
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
      rcases hcases with rfl | rfl | rfl <;> unfold B inputSize <;> omega
    have hsame (is : List (Fin 3)) : charges s p' d is = charges s p d is := by
      induction is with
      | nil => rfl
      | cons i is ih =>
        have hne : Job.target i ≠ Job.center := by intro h; cases h
        have hkeep : p' (.target i) = p (.target i) := update_of_ne hne _ _
        simp only [charges, hkeep, ih]
    obtain ⟨w, T, h₂, hn⟩ := charges_run s p' d c (Flag.tag false) B hsize [0, 1, 2]
      ⟨rfl, rfl, rfl, True.intro⟩ (by decide)
    have h := ((h₀'.trans h₁).trans h₂).mono (show
      pathCost B + (3 * s.length + 3) + ([0, 1, 2] : List (Fin 3)).length * chargedCost B
        ≤ budget B by
        simp only [List.length_cons, List.length_nil, chargedCost, budget]
        omega)
    refine ⟨w, T, ?_, ?_⟩
    · simpa [verify, hp, hsame] using h
    · intro k hk
      have hks : charges s p d [0, 1, 2] = some k := by simpa [verify, hp] using hk
      have ht := hn k ((hsame [0, 1, 2]).symm ▸ hks)
      simpa [c] using ht

end Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.PathSequence

end
