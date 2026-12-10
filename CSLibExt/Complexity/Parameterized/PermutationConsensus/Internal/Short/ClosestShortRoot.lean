/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBudgetClock
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortWire
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestValidityTools
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.DepthFirst
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Build the outer short-worklist root from validated canonical input -/

namespace Cslib.Complexity.ClosestShortRoot

open Function Turing Computability MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PermutationConsensus.ClosestSearch
open Cslib.Complexity.PermutationConsensus.ClosestSearch.ShortLocalTrace

inductive K | rows | tail | first | budget | rev | payload | pending | temp
  | clock (k : ClosestBudgetClock.K)
  deriving DecidableEq, Fintype

inductive Lab | clock (l : ClosestBudgetClock.Lab) | copyRows | restoreRows
  | split (l : PairSplit.Lab) | clearTail | copyBudget | restoreBudget
  | emitRows | emitBudget | emitRow | appendClock | reversePayload | emitRoot | installRoot | done
    | bad
  deriving DecidableEq, Fintype

abbrev rawBudget : K := .clock .out
abbrev threshold : K := .clock ClosestBudgetClock.keyStack

def clockEmb : SEmb (fun _ : ClosestBudgetClock.K => Bool) (fun _ : K => Bool) where
  e := .clock
  inj _ _ h := K.clock.inj h
  ι _ := Equiv.refl Bool

def clockLabel : ClosestBudgetClock.Lab → Lab
  | .done => .copyRows
  | l => .clock l

abbrev start : Lab := .clock ClosestBudgetClock.start

def splitKeys : ClosestValidityTools.SplitKeys K :=
  ⟨.tail,.first,.temp,by decide,by decide,by decide⟩

def splitLabel : PairSplit.Lab → Lab
  | .good => .clearTail
  | .bad => .bad
  | l => .split l

def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .clock l => mapS clockEmb clockLabel (ClosestBudgetClock.prog l)
  | .copyRows => moveB .rows .temp some id .copyRows .restoreRows
  | .restoreRows => splitB .temp .rows .tail some id id .restoreRows (.split .read)
  | .split l => mapS splitKeys.emb splitLabel (PairSplit.prog l)
  | .clearTail => cleanS [.tail] .clearTail .copyBudget
  | .copyBudget => moveB rawBudget .temp some id .copyBudget .restoreBudget
  | .restoreBudget => splitB .temp rawBudget .budget some id id .restoreBudget .emitRows
  | .emitRows => emitFrame .rows .rev some id .emitRows .emitBudget
  | .emitBudget => emitFrame .budget .rev some id .emitBudget .emitRow
  | .emitRow => emitFrame .first .rev some id .emitRow .appendClock
  | .appendClock => moveB rawBudget .rev some id .appendClock .reversePayload
  | .reversePayload => moveB .rev .payload some id .reversePayload .emitRoot
  | .emitRoot => emitFrame .payload .rev some id .emitRoot .installRoot
  | .installRoot => moveB .rev .pending some id .installRoot .done
  | .done | .bad => .halt

private lemma embeds_clock : Embeds clockEmb clockLabel ClosestBudgetClock.prog prog := by
  intro l
  cases l <;> first | exact .inl rfl | exact .inr rfl

private lemma embeds_split : Embeds splitKeys.emb splitLabel PairSplit.prog prog := by
  intro l
  cases l <;> first | exact .inl rfl | exact .inr rfl

/- Start with the canonical row family and binary threshold, and no other data. -/
def initial (rows : List (List ℕ)) (d : ℕ) : K → List Bool
  | .rows => bitEncode rows
  | .clock k => ClosestBudgetClock.initial d [] k
  | _ => []

/- The logical search payload, prior to the worklist's outer framing. -/
def rootPayload (rows : List (List ℕ)) (first : List ℕ) (d : ℕ) : List Bool :=
  outerContext rows d ++ delimit (bitEncode first) ++ List.replicate d true

/- The checked endpoint preserves the canonical binary threshold and emits exactly one node. -/
def result (rows : List (List ℕ)) (first : List ℕ) (d : ℕ) : K → List Bool :=
  update (update (fun _ => []) threshold (encodeNat d)) .pending (delimit (rootPayload rows first
    d))

private lemma first_frame (x : List ℕ) (xs : List (List ℕ)) :
    bitEncode (x::xs) = delimit (bitEncode x) ++ bitEncode xs := rfl

private lemma clock_run (rows : List (List ℕ)) (d : ℕ) (v : Bool) :
    RunLe prog (ClosestBudgetClock.time d) ⟨some start,v,initial rows d⟩
      ⟨some .copyRows,false,update (initial rows d) rawBudget (List.replicate d true)⟩ := by
  refine ClosestValidityTools.embed_to embeds_clock (ClosestBudgetClock.run d [] v) ?_ ?_ ?_
  · intro k
    exact (List.map_id _).symm
  · intro k
    cases k with
    | out => simp [clockEmb,rawBudget,ClosestBudgetClock.output,ClosestBudgetClock.layout]
    | order a => simp [clockEmb,rawBudget,initial,ClosestBudgetClock.output,
        ClosestBudgetClock.initial,ClosestBudgetClock.layout]
  · intro k hk
    have hne : k ≠ rawBudget := (hk .out).symm
    simp [hne]

private lemma emit_run {a : K} {l next : Lab} (hab : a ≠ .rev)
    (hs : prog l = emitFrame a .rev some id l next) (S : K → List Bool) (v : Bool) :
    RunLe prog ((S a).length+1) ⟨some l,v,S⟩
      ⟨some next,false,update (update S a []) .rev ((delimit (S a)).reverse++S .rev)⟩ := by
  obtain ⟨T,hr,ha,hrev,hf⟩ := emitFrame_run (M := prog) hs hab id (fun _ => rfl)
    (S a) [] v S (by simp [EndsBitBlock]) (by simp)
  have he : T = update (update S a []) .rev ((delimit (S a)).reverse++S .rev) := by
    funext k
    by_cases hk : k = .rev
    · subst k
      simpa using hrev
    by_cases he : k = a
    · subst k
      simpa [hab] using ha
    simpa [hk,he] using hf k he hk
  exact (he ▸ hr).le le_rfl

def time (L d : ℕ) : ℕ := ClosestBudgetClock.time d + 40*(L+d+1)

/- Prepare the literal ready pending word of the outer DFS. The arbitrary rows and threshold
already passed the decoder; the caller needs only the first row to be present. -/
theorem run (x : List ℕ) (xs : List (List ℕ)) (d : ℕ) (v : Bool) :
    ∃ w T, RunLe prog (time (bitEncode (x::xs)).length d) ⟨some start,v,initial (x::xs) d⟩
      ⟨some .done,w,T⟩ ∧ T .pending = delimit (rootPayload (x::xs) x d) := by
  let R := bitEncode (x::xs)
  let X := bitEncode x
  let U := List.replicate d true
  let P := rootPayload (x::xs) x d
  let S0 := initial (x::xs) d
  let S1 := update S0 rawBudget U
  have h0 : RunLe prog (ClosestBudgetClock.time d) ⟨some start,v,S0⟩ ⟨some .copyRows,false,S1⟩ :=
    clock_run (x::xs) d v
  have hR : S1 .rows = R := rfl
  have hTmp : S1 .temp = [] := rfl
  have hTail : S1 .tail = [] := rfl
  let S2 := update S1 .tail R
  have h1 := ClosestValidityTools.copy_run (M := prog) (a := K.rows) (b := K.tail) (t := K.temp)
    (first := .copyRows) (second := .restoreRows) (next := .split .read)
    rfl rfl (by decide) (by decide) (by decide) S1 false hTmp
  rw [hR,hTail,List.append_nil] at h1
  let S3 := update (update S2 .tail (bitEncode xs)) .first X
  obtain ⟨w2,h2⟩ := ClosestValidityTools.split_run splitKeys splitLabel embeds_split X (bitEncode
    xs)
    S2 false (by change R = delimit X ++ bitEncode xs; exact first_frame x xs) rfl
  have he2 : update (update S2 splitKeys.src (bitEncode xs)) splitKeys.dst (X ++ S2 splitKeys.dst)
    = S3 := by
    change update (update S2 .tail (bitEncode xs)) .first (X++[]) = S3
    simp only [List.append_nil,S3]
  rw [he2] at h2
  let S4 := update S3 .tail []
  have h3 := ClosestValidityTools.clear_run (M := prog) (a := K.tail) (self := .clearTail)
    (next := .copyBudget) rfl S3 w2
  have hTail' : S3 .tail = bitEncode xs := rfl
  rw [hTail'] at h3
  let S5 := update S4 .budget U
  have h4 := ClosestValidityTools.copy_run (M := prog) (a := rawBudget) (b := K.budget) (t :=
    K.temp)
    (first := .copyBudget) (second := .restoreBudget) (next := .emitRows)
    rfl rfl (by decide) (by decide) (by decide) S4 false rfl
  rw [show S4 rawBudget = U from rfl, show S4 .budget = [] from rfl,List.append_nil] at h4
  let revR := (delimit R).reverse
  let S6 := update (update S5 .rows []) .rev revR
  have h5 := emit_run (a := K.rows) (l := .emitRows) (next := .emitBudget) (by decide) rfl S5 false
  rw [show S5 .rows = R from rfl, show S5 .rev = [] from rfl,List.append_nil] at h5
  let revRU := (delimit U).reverse ++ revR
  let S7 := update (update S6 .budget []) .rev revRU
  have h6 := emit_run (a := K.budget) (l := .emitBudget) (next := .emitRow) (by decide) rfl S6 false
  rw [show S6 .budget = U from rfl, show S6 .rev = revR from rfl] at h6
  let revRUX := (delimit X).reverse ++ revRU
  let S8 := update (update S7 .first []) .rev revRUX
  have h7 := emit_run (a := K.first) (l := .emitRow) (next := .appendClock) (by decide) rfl S7 false
  rw [show S7 .first = X from rfl, show S7 .rev = revRU from rfl] at h7
  have hPE : (U.reverse ++ revRUX).reverse = P := by
    simp only [P,rootPayload,outerContext,R,X,U,revRUX,revRU,revR,List.reverse_append,
      List.reverse_reverse,List.append_assoc]
  let S9 := update (update S8 rawBudget []) .rev (U.reverse ++ revRUX)
  obtain ⟨w8,h8⟩ := ClosestValidityTools.move_run (M := prog) (a := rawBudget) (b := K.rev)
    (self := .appendClock) (next := .reversePayload) rfl (by decide) S8 false
  rw [show S8 rawBudget = U from rfl,show S8 .rev = revRUX from rfl] at h8
  let S10 := update (update S9 .rev []) .payload P
  obtain ⟨w9,h9⟩ := ClosestValidityTools.move_run (M := prog) (a := K.rev) (b := K.payload)
    (self := .reversePayload) (next := .emitRoot) rfl (by decide) S9 w8
  have hP' : ((S9 .rev).reverse ++ S9 .payload) = P := by
    change (U.reverse ++ revRUX).reverse ++ [] = P
    rwa [List.append_nil]
  rw [hP'] at h9
  let S11 := update (update S10 .payload []) .rev (delimit P).reverse
  have h10 := emit_run (a := K.payload) (l := .emitRoot) (next := .installRoot) (by decide) rfl
    S10 w9
  rw [show S10 .payload = P from rfl,show S10 .rev = [] from rfl,List.append_nil] at h10
  obtain ⟨w,T⟩ := ClosestValidityTools.move_run (M := prog) (a := K.rev) (b := K.pending)
    (self := .installRoot) (next := .done) rfl (by decide) S11 false
  have hPending : ((S11 .rev).reverse ++ S11 .pending) = delimit P := by
    change (delimit P).reverse.reverse ++ [] = delimit P
    simp
  rw [hPending] at T
  refine ⟨w,update (update S11 .rev []) .pending (delimit P),?_,by rw [update_self]⟩
  have hr := ((((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans
    h7).trans h8).trans h9).trans h10).trans T
  refine hr.mono ?_
  have hLen : R.length = 2*X.length+1+(bitEncode xs).length := by
    dsimp only [R,X]
    rw [first_frame,List.length_append,length_delimit]
  have hRootLen : P.length = 2*R.length+2*X.length+3*d+3 := by
    simp only [P,rootPayload,outerContext,R,X,List.length_append,length_delimit,
      List.length_replicate]
    omega
  have hBudget : U.length = d := List.length_replicate
  change _ ≤ ClosestBudgetClock.time d + 40*(R.length+d+1)
  simp only [length_delimit,List.length_reverse,List.length_append,
    show S9 .rev = U.reverse ++ revRUX from rfl,show S11 .rev = (delimit P).reverse from rfl,
    revRUX,revRU,revR,hRootLen,hBudget]
  omega

/- Relabel the verdict as the caller's DFS entry, sharing its pending stack. -/
theorem run_embedded {J A : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → A) {M : A → TM2.Stmt Γ A Bool}
    (he : Embeds E φ prog M) (x : List ℕ) (xs : List (List ℕ)) (d : ℕ) (v : Bool)
    (S : ∀ j, List (Γ j)) (hS : Agree E (initial (x::xs) d) S) :
    ∃ w T, RunLe M (time (bitEncode (x::xs)).length d) ⟨some (φ start),v,S⟩ ⟨some (φ .done),w,T⟩ ∧
      T (E.e .pending) = (delimit (rootPayload (x::xs) x d)).map (E.ι .pending) ∧ Frame E S T := by
  obtain ⟨w,U,hr,hp⟩ := run x xs d v
  obtain ⟨T,ht,ha,hf⟩ := runLe_embed φ he hr hS
  exact ⟨w,T,ht,by simpa only [hp] using ha .pending,hf⟩

end Cslib.Complexity.ClosestShortRoot
