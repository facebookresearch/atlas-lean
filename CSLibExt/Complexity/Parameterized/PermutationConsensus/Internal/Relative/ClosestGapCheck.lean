/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestOrderedCompletion
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestValidityTools
public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Verifier.KeepOrder
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Bounded increasing-completion test on slot tables

A slot word contains a real symbol below the alphabet size or the alphabet
size itself as a marker for no assignment. A left-to-right scan remembers
only the least allowed next symbol. No loop iterates to the value of a real
symbol. The decision is equivalent to the greedy increasing completion.
-/

namespace Cslib.Complexity.ClosestGapCheck

open Function Turing Computability MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity.DensestKSubgraph.Internal
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.BinaryNatEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PermutationConsensus.ClosestSearch

/- The parameterized search stores an unused slot as the alphabet size. -/
def readSlots (n : ℕ) (xs : List ℕ) : List (Option ℕ) :=
  xs.map fun a => if a = n then none else some a

/- Exact decision used by the increasing completion check. -/
def test (n : ℕ) (xs : List ℕ) (lo : ℕ) : Bool := (fillIncreasing n (readSlots n xs) lo).isSome

lemma test_cons (n lo a : ℕ) (as : List ℕ) :
    test n (a::as) lo =
      if a = n then (if lo < n then test n as (lo+1) else false)
      else (if lo ≤ a ∧ a < n then test n as (a+1) else false) := by
  by_cases h : a = n
  · simp only [test, readSlots, List.map_cons, h, ite_true, fillIncreasing, Option.getD_none,
      le_refl, true_and]
    split <;> simp [Option.isSome_map]
  · simp only [test, readSlots, List.map_cons, h, ite_false, fillIncreasing, Option.getD_some]
    split <;> simp [Option.isSome_map]

inductive K | source | limit | rest | current | lower | work (s : BinaryOrder.K) | tmp
  deriving DecidableEq, Fintype

inductive Probe | range | missing | placed
  deriving DecidableEq

instance : Fintype Probe := Fintype.ofList [.range,.missing,.placed] (by intro a; cases a <;> simp)

inductive Lab | copy | restore | next | split (l : PairSplit.Lab) | cmp (p : Probe) (l :
  KeepOrder.Lab)
  | discardMarker | clearLower | reverseCurrent | installLower | inc | incBack
  | clean (ok : Bool) | done (ok : Bool)
  deriving DecidableEq, Fintype

def wordKey : Probe → BinaryOrder.K → K
  | .range, .a => .current
  | .range, .b => .limit
  | .missing, .a => .lower
  | .missing, .b => .limit
  | .placed, .a => .lower
  | .placed, .b => .current

def keepKey (p : Probe) : KeepOrder.K → K
  | .word s => wordKey p s
  | .work s => .work s
  | .temp => .tmp

def cmpEmb (p : Probe) : SEmb (fun _ : KeepOrder.K => Bool) (fun _ : K => Bool) where
  e := keepKey p
  inj a b := by cases p <;> decide +revert
  ι _ := Equiv.refl Bool

def cmpExit : Probe → Ordering → Lab
  | .range, .eq => .cmp .missing (.copy .a)
  | .range, .lt => .cmp .placed (.copy .a)
  | .missing, .lt => .discardMarker
  | .placed, .lt | .placed, .eq => .clearLower
  | _, _ => .clean false

def cmpLabel (p : Probe) : KeepOrder.Lab → Lab
  | .done o => cmpExit p o
  | l => .cmp p l

def splitKeys : ClosestValidityTools.SplitKeys K :=
  ⟨.rest,.current,.tmp,by decide,by decide,by decide⟩

def splitLabel : PairSplit.Lab → Lab
  | .good => .cmp .range (.copy .a)
  | .bad => .clean false
  | l => .split l

def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .copy => moveB .source .tmp some id .copy .restore
  | .restore => splitB .tmp .source .rest some id id .restore .next
  | .next => .peek .rest (fun _ x => x.isSome) <| .branch id
      (.goto fun _ => .split .read) (.goto fun _ => .clean true)
  | .split l => mapS splitKeys.emb splitLabel (PairSplit.prog l)
  | .cmp p l => mapS (cmpEmb p) (cmpLabel p) (KeepOrder.prog l)
  | .discardMarker => cleanS [.current] .discardMarker .inc
  | .clearLower => cleanS [.lower] .clearLower .reverseCurrent
  | .reverseCurrent => moveB .current .tmp some id .reverseCurrent .installLower
  | .installLower => moveB .tmp .lower some id .installLower .inc
  | .inc => ClosestBinarySucc.carry .lower .tmp .inc .incBack
  | .incBack => moveB .tmp .lower some id .incBack .next
  | .clean ok => cleanS [.rest,.current,.lower] (.clean ok) (.done ok)
  | .done _ => .halt

private lemma embeds_cmp (p : Probe) : Embeds (cmpEmb p) (cmpLabel p) KeepOrder.prog prog := by
  intro l
  cases l with
  | done => exact .inr rfl
  | copy | restore | cmp => exact .inl rfl

private lemma embeds_split : Embeds splitKeys.emb splitLabel PairSplit.prog prog := by
  intro l
  cases l <;> first | exact .inl rfl | exact .inr rfl

/- Layout between calls; scratch keys outside these five words are empty. -/
def layout (src lim rest cur lo : List Bool) : K → List Bool
  | .source => src
  | .limit => lim
  | .rest => rest
  | .current => cur
  | .lower => lo
  | _ => []

def initial (n : ℕ) (xs : List ℕ) : K → List Bool := layout (bitEncode xs) (encodeNat n) [] [] []

def result (n : ℕ) (xs : List ℕ) : K → List Bool := initial n xs

private lemma compare_run (p : Probe) (a b : ℕ) (S : K → List Bool) (v : Bool)
    (ha : S (wordKey p .a) = encodeNat a) (hb : S (wordKey p .b) = encodeNat b)
    (hw : ∀ s, S (.work s) = []) (ht : S .tmp = []) :
    ∃ w, RunLe prog (3*(a.size+b.size)+5) ⟨some (.cmp p (.copy .a)),v,S⟩
      ⟨some (cmpExit p (compare a b)),w,S⟩ := by
  have hS : Agree (cmpEmb p) (KeepOrder.st (encodeNat a) (encodeNat b) [] []) S := by
    intro k
    cases k with
    | word t => cases t <;> simp [cmpEmb,keepKey,KeepOrder.st,ha,hb]
    | work t => cases t <;> simp [cmpEmb,keepKey,KeepOrder.st,hw]
    | temp => simp [cmpEmb,keepKey,KeepOrder.st,ht]
  obtain ⟨w,hr⟩ := KeepOrder.run a b v
  exact ⟨w,ClosestValidityTools.embed_to (embeds_cmp p) hr hS hS (fun _ _ => rfl)⟩

private lemma encode_cons (a : ℕ) (xs : List ℕ) :
    bitEncode (a::xs) = delimit (encodeNat a) ++ bitEncode xs := rfl

private lemma inc_run (src lim rest : List Bool) (c : ℕ) (v : Bool) :
    ∃ w, RunLe prog (2*c.size+2)
      ⟨some .inc,v,layout src lim rest [] (encodeNat c)⟩
      ⟨some .next,w,layout src lim rest [] (encodeNat (c+1))⟩ := by
  let S := layout src lim rest [] (encodeNat c)
  obtain ⟨w,hr⟩ := ClosestBinarySucc.run_encodeNat (M := prog) (a := K.lower) (t := K.tmp)
    (self := .inc) (back := .incBack) (next := .next) rfl rfl (by decide) S v rfl c rfl
  have he : update S K.lower (encodeNat (c+1)) = layout src lim rest [] (encodeNat (c+1)) := by
    funext k
    cases k <;> rfl
  rw [he] at hr
  exact ⟨w,hr⟩

private lemma discard_run (src lim rest : List Bool) (marker c : ℕ) (v : Bool) :
    ∃ w, RunLe prog (marker.size+1+(2*c.size+2))
      ⟨some .discardMarker,v,layout src lim rest (encodeNat marker) (encodeNat c)⟩
      ⟨some .next,w,layout src lim rest [] (encodeNat (c+1))⟩ := by
  let S := layout src lim rest (encodeNat marker) (encodeNat c)
  have h := ClosestValidityTools.clear_run (M := prog) (a := K.current)
    (self := .discardMarker) (next := .inc) rfl S v
  have he : update S K.current [] = layout src lim rest [] (encodeNat c) := by
    funext k
    cases k <;> rfl
  rw [he, show S K.current = encodeNat marker from rfl, length_encodeNat] at h
  obtain ⟨w,hr⟩ := inc_run src lim rest c false
  exact ⟨w,h.trans hr⟩

private lemma install_run (src lim rest : List Bool) (a c : ℕ) (v : Bool) :
    ∃ w, RunLe prog (c.size+1+2*(a.size+1)+(2*a.size+2))
      ⟨some .clearLower,v,layout src lim rest (encodeNat a) (encodeNat c)⟩
      ⟨some .next,w,layout src lim rest [] (encodeNat (a+1))⟩ := by
  let S := layout src lim rest (encodeNat a) (encodeNat c)
  let T := layout src lim rest (encodeNat a) []
  have h := ClosestValidityTools.clear_run (M := prog) (a := K.lower)
    (self := .clearLower) (next := .reverseCurrent) rfl S v
  have hT : update S K.lower [] = T := by funext k; cases k <;> rfl
  rw [hT, show S K.lower = encodeNat c from rfl, length_encodeNat] at h
  obtain ⟨vrev,hrev⟩ := ClosestValidityTools.move_run (M := prog) (a := K.current) (b := K.tmp)
    (self := .reverseCurrent) (next := .installLower) rfl (by decide) T false
  let U := update (layout src lim rest [] []) K.tmp ((encodeNat a).reverse)
  have hU : update (update T K.current []) K.tmp ((T K.current).reverse ++ T K.tmp) = U := by
    funext k
    cases k <;> simp [U,T,layout]
  rw [hU,show T K.current = encodeNat a from rfl,length_encodeNat] at hrev
  obtain ⟨vinstall,hinstall⟩ := ClosestValidityTools.move_run (M := prog) (a := K.tmp) (b :=
    K.lower)
    (self := .installLower) (next := .inc) rfl (by decide) U vrev
  have hI : update (update U K.tmp []) K.lower ((U K.tmp).reverse ++ U K.lower) =
      layout src lim rest [] (encodeNat a) := by
    funext k
    cases k <;> simp [U,layout]
  rw [hI, show U K.tmp = (encodeNat a).reverse from rfl, List.length_reverse,
    length_encodeNat] at hinstall
  obtain ⟨w,hr⟩ := inc_run src lim rest a vinstall
  exact ⟨w,(((h.trans hrev).trans hinstall).trans hr).mono (by omega)⟩

private lemma finish_run (src lim rest cur lo : List Bool) (ok v : Bool) (B : ℕ)
    (hr : rest.length ≤ B) (hc : cur.length ≤ B) (hl : lo.length ≤ B) :
    RunLe prog (B+1) ⟨some (.clean ok),v,layout src lim rest cur lo⟩
      ⟨some (.done ok),false,layout src lim [] [] []⟩ := by
  let S := layout src lim rest cur lo
  let ks := [K.rest,K.current,K.lower]
  have hS : ∀ k ∈ ks, (S k).length ≤ B := by
    intro k hk
    simp only [ks, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact hr
    · exact hc
    · exact hl
  have h := MetaMathlibExt.TM2Program.clean_run (M := prog) (self := .clean ok) (next := .done ok)
    (ks := ks) rfl (by decide) B v S hS
  have he : (fun k => if k ∈ ks then [] else S k) = layout src lim [] [] [] := by
    funext k
    cases k <;> simp [ks,S,layout]
  rwa [he] at h

private lemma read_run (src : List Bool) (lim lo a : ℕ) (xs : List ℕ) (v : Bool) :
    ∃ w, RunLe prog (2*a.size+3)
      ⟨some .next,v,layout src (encodeNat lim) (bitEncode (a::xs)) [] (encodeNat lo)⟩
      ⟨some (.cmp .range (.copy .a)),w,
        layout src (encodeNat lim) (bitEncode xs) (encodeNat a) (encodeNat lo)⟩ := by
  let S := layout src (encodeNat lim) (bitEncode (a::xs)) [] (encodeNat lo)
  have hne : bitEncode (a::xs) ≠ [] := by
    intro h
    have hh := congrArg List.length h
    simp only [encode_cons, List.length_append,length_delimit,List.length_nil] at hh
    omega
  have hpeek : Run prog 1 ⟨some .next,v,S⟩ ⟨some (.split .read),true,S⟩ := by
    apply Run.single
    unfold S
    cases h : bitEncode (a::xs) with
    | nil => exact (hne h).elim
    | cons b bs => simp [prog,TM2.stepAux,layout]
  obtain ⟨w,hr⟩ := ClosestValidityTools.split_run splitKeys splitLabel embeds_split
    (encodeNat a) (bitEncode xs) S true (encode_cons a xs) rfl
  have he : update (update S splitKeys.src (bitEncode xs)) splitKeys.dst
      (encodeNat a ++ S splitKeys.dst) =
      layout src (encodeNat lim) (bitEncode xs) (encodeNat a) (encodeNat lo) := by
    funext k
    cases k <;> simp [splitKeys,S,layout]
  rw [he,length_encodeNat] at hr
  exact ⟨w,((hpeek.le le_rfl).trans hr).mono (by omega)⟩

private lemma scan_run (B lim : ℕ) (src : List Bool) : ∀ (xs : List ℕ) (lo : ℕ) (v : Bool),
    lim.size ≤ B → lo ≤ lim → (bitEncode xs).length ≤ B →
    RunLe prog ((xs.length+1)*(30*B+30))
      ⟨some .next,v,layout src (encodeNat lim) (bitEncode xs) [] (encodeNat lo)⟩
      ⟨some (.done (test lim xs lo)),false,layout src (encodeNat lim) [] [] []⟩ := by
  intro xs
  induction xs with
  | nil =>
    intro lo v hl hlo _
    change RunLe prog ((0+1)*(30*B+30)) ⟨some .next,v,layout src (encodeNat lim) [] [] (encodeNat
      lo)⟩
      ⟨some (.done true),false,layout src (encodeNat lim) [] [] []⟩
    have h₀ : Run prog 1 ⟨some .next,v,layout src (encodeNat lim) [] [] (encodeNat lo)⟩
        ⟨some (.clean true),false,layout src (encodeNat lim) [] [] (encodeNat lo)⟩ := Run.single rfl
    have hs : lo.size ≤ B := (Nat.size_le_size hlo).trans hl
    have hf := finish_run src (encodeNat lim) [] [] (encodeNat lo) true false B
      (by simp) (by simp) (by simpa only [length_encodeNat] using hs)
    exact ((h₀.le le_rfl).trans hf).mono (by omega)
  | cons a xs ih =>
    intro lo v hl hlo hsize
    have hs : lo.size ≤ B := (Nat.size_le_size hlo).trans hl
    have hsz : 2*a.size+1+(bitEncode xs).length ≤ B := by
      simpa only [encode_cons,List.length_append,length_delimit,length_encodeNat] using hsize
    have htail : (bitEncode xs).length ≤ B := by omega
    have has : a.size ≤ B := by omega
    obtain ⟨v₀,hr⟩ := read_run src lim lo a xs v
    let S := layout src (encodeNat lim) (bitEncode xs) (encodeNat a) (encodeNat lo)
    obtain ⟨v₁,h₁⟩ := compare_run .range a lim S v₀ rfl rfl (fun _ => rfl) rfl
    have reject (w : Bool) : RunLe prog (B+1) ⟨some (.clean false),w,S⟩
        ⟨some (.done false),false,layout src (encodeNat lim) [] [] []⟩ :=
      finish_run src (encodeNat lim) (bitEncode xs) (encodeNat a) (encodeNat lo) false w B htail
        (by simpa only [length_encodeNat] using has) (by simpa only [length_encodeNat] using hs)
    rw [test_cons]
    rcases lt_trichotomy a lim with ha | he | ha
    · have hneq := ne_of_lt ha
      rw [show compare a lim = .lt from compare_lt_iff_lt.mpr ha] at h₁
      obtain ⟨v₂,h₂⟩ := compare_run .placed lo a S v₁ rfl rfl (fun _ => rfl) rfl
      by_cases hg : lo ≤ a
      · have hg' : lo ≤ a ∧ a < lim := ⟨hg,ha⟩
        rw [ite_eq_right hneq,ite_eq_left hg']
        have hcmp : cmpExit .placed (compare lo a) = .clearLower := by
          rcases lt_or_eq_of_le hg with hlt | heq
          · rw [compare_lt_iff_lt.mpr hlt]; rfl
          · rw [heq,show compare a a = .eq by simp]; rfl
        rw [hcmp] at h₂
        obtain ⟨v₃,h₃⟩ := install_run src (encodeNat lim) (bitEncode xs) a lo v₂
        have ht := ih (a+1) v₃ hl ha htail
        exact ((((hr.trans h₁).trans h₂).trans h₃).trans ht).mono (by
          simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
          omega)
      · rw [ite_eq_right hneq,ite_eq_right (show ¬ (lo ≤ a ∧ a < lim) from fun hh => hg hh.1)]
        rw [show compare lo a = .gt from compare_gt_iff_gt.mpr (Nat.lt_of_not_ge hg)] at h₂
        exact (((hr.trans h₁).trans h₂).trans (reject v₂)).mono (by
          simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
          omega)
    · subst a
      rw [show compare lim lim = .eq by simp] at h₁
      obtain ⟨v₂,h₂⟩ := compare_run .missing lo lim S v₁ rfl rfl (fun _ => rfl) rfl
      rw [ite_eq_left rfl]
      by_cases hg : lo < lim
      · rw [ite_eq_left hg]
        rw [show compare lo lim = .lt from compare_lt_iff_lt.mpr hg] at h₂
        obtain ⟨v₃,h₃⟩ := discard_run src (encodeNat lim) (bitEncode xs) lim lo v₂
        have ht := ih (lo+1) v₃ hl hg htail
        exact ((((hr.trans h₁).trans h₂).trans h₃).trans ht).mono (by
          simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
          omega)
      · rw [ite_eq_right hg]
        have he : lo = lim := Nat.le_antisymm hlo (Nat.le_of_not_gt hg)
        have hcmp : compare lo lim = .eq := by rw [he]; simp
        rw [hcmp] at h₂
        exact (((hr.trans h₁).trans h₂).trans (reject v₂)).mono (by
          simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
          omega)
    · rw [ite_eq_right (ne_of_gt ha),ite_eq_right (show ¬ (lo ≤ a ∧ a < lim) from fun hh =>
        Nat.not_lt_of_ge ha.le hh.2)]
      rw [show compare a lim = .gt from compare_gt_iff_gt.mpr ha] at h₁
      exact ((hr.trans h₁).trans (reject v₁)).mono (by
        simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
        omega)

/- Polynomial steps in the slot word and binary alphabet-size length. -/
def time (n : ℕ) (xs : List ℕ) : ℕ :=
  2*(bitEncode xs).length+2 + (xs.length+1)*(30*((bitEncode xs).length+n.size)+30)

/- Check the existence of an increasing completion, preserving both source words. -/
theorem run (n : ℕ) (xs : List ℕ) (v : Bool) :
    RunLe prog (time n xs) ⟨some .copy,v,initial n xs⟩
      ⟨some (.done (test n xs 0)),false,result n xs⟩ := by
  let S := initial n xs
  have h := ClosestValidityTools.copy_run (M := prog) (a := K.source) (b := K.rest) (t := K.tmp)
    (first := .copy) (second := .restore) (next := .next) rfl rfl
    (by decide) (by decide) (by decide) S v rfl
  have he : update S K.rest (S K.source ++ S K.rest) =
      layout (bitEncode xs) (encodeNat n) (bitEncode xs) [] (encodeNat 0) := by
    funext k
    cases k <;> simp [S,initial,layout,show encodeNat 0 = [] from rfl]
  rw [he,show S K.source = bitEncode xs from rfl] at h
  exact h.trans (scan_run ((bitEncode xs).length+n.size) n (bitEncode xs) xs 0 false
    (by omega) (Nat.zero_le _) (by omega))

/- The same scan can be embedded with remappable verdict labels. -/
theorem run_embedded {J A : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → A) {M : A → TM2.Stmt Γ A Bool}
    (he : Embeds E φ prog M) (n : ℕ) (xs : List ℕ) (v : Bool) (S : ∀ j, List (Γ j))
    (hS : Agree E (initial n xs) S) :
    ∃ T, RunLe M (time n xs) ⟨some (φ .copy),v,S⟩ ⟨some (φ (.done (test n xs 0))),false,T⟩ ∧
      Agree E (result n xs) T ∧ Frame E S T :=
  runLe_embed φ he (run n xs v) hS

end Cslib.Complexity.ClosestGapCheck
