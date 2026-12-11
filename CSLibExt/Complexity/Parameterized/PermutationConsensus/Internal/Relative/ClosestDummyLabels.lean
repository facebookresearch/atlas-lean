/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestSlotWire
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestValidityTools
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame
public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Verifier.KeepOrder
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Expand empty slot labels on a homogeneous Bool-stack machine -/

namespace Cslib.Complexity.ClosestDummyLabels

open Function Turing Computability MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity.DensestKSubgraph.Internal MetaMathlibExt.BinaryNatEncoding
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PermutationConsensus.ClosestSearch

inductive K | source | rest | counter | selected | rev | output | compare (k : KeepOrder.K)
  deriving DecidableEq, Fintype

inductive Lab | copyRows | restoreRows | copyCounter | restoreCounter | next | split (l :
  PairSplit.Lab)
  | cmp (l : KeepOrder.Lab) | clearMarker | copyMarker | restoreMarker | emit (dummy : Bool)
  | inc | incBack | clearCounter | flush | done | bad
  deriving DecidableEq, Fintype

abbrev marker : K := .compare (.word .b)
abbrev current : K := .compare (.word .a)
abbrev scratch : K := .compare .temp

def cmpEmb : SEmb (fun _ : KeepOrder.K => Bool) (fun _ : K => Bool) where
  e := .compare
  inj _ _ h := K.compare.inj h
  ι _ := Equiv.refl Bool

def cmpLabel : KeepOrder.Lab → Lab
  | .done .eq => .clearMarker
  | .done .lt | .done .gt => .emit false
  | l => .cmp l

def splitKeys : ClosestValidityTools.SplitKeys K :=
  ⟨.rest,current,scratch,by decide,by decide,by decide⟩

def splitLabel : PairSplit.Lab → Lab
  | .good => .cmp (.copy .a)
  | .bad => .bad
  | l => .split l

def emitKey : Bool → K | false => current | true => .selected

def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .copyRows => moveB .source scratch some id .copyRows .restoreRows
  | .restoreRows => splitB scratch .source .rest some id id .restoreRows .copyCounter
  | .copyCounter => moveB marker scratch some id .copyCounter .restoreCounter
  | .restoreCounter => splitB scratch marker .counter some id id .restoreCounter .next
  | .next => .peek .rest (fun _ x => x.isSome) <| .branch id
      (.goto fun _ => .split .read) (.goto fun _ => .clearCounter)
  | .split l => mapS splitKeys.emb splitLabel (PairSplit.prog l)
  | .cmp l => mapS cmpEmb cmpLabel (KeepOrder.prog l)
  | .clearMarker => cleanS [current] .clearMarker .copyMarker
  | .copyMarker => moveB .counter scratch some id .copyMarker .restoreMarker
  | .restoreMarker => splitB scratch .counter .selected some id id .restoreMarker (.emit true)
  | .emit d => emitFrame (emitKey d) .rev some id (.emit d) .inc
  | .inc => ClosestBinarySucc.carry .counter scratch .inc .incBack
  | .incBack => moveB scratch .counter some id .incBack .next
  | .clearCounter => cleanS [.counter] .clearCounter .flush
  | .flush => moveB .rev .output some id .flush .done
  | .done | .bad => .halt

private lemma embeds_cmp : Embeds cmpEmb cmpLabel KeepOrder.prog prog := by
  intro l
  cases l with
  | done => exact .inr rfl
  | copy | restore | cmp => exact .inl rfl

private lemma embeds_split : Embeds splitKeys.emb splitLabel PairSplit.prog prog := by
  intro l
  cases l <;> first | exact .inl rfl | exact .inr rfl

/- Between blocks, all work tapes except the listed raw words are empty. -/
def st (src marks rest cur ctr chosen rev out : List Bool) : K → List Bool
  | .source => src
  | .rest => rest
  | .counter => ctr
  | .selected => chosen
  | .rev => rev
  | .output => out
  | .compare k => KeepOrder.st cur marks [] [] k

def initial (n : ℕ) (p : List ℕ) (out : List Bool) : K → List Bool :=
  st (bitEncode p) (encodeNat n) [] [] [] [] [] out

def result (n : ℕ) (p : List ℕ) (out : List Bool) : K → List Bool :=
  st (bitEncode p) (encodeNat n) [] [] [] [] [] (bitEncode (dummyFill n 0 p) ++ out)

private lemma cmp_run (a n : ℕ) (src rest ctr rev out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (3*(a.size+n.size)+5)
      ⟨some (.cmp (.copy .a)),v,st src (encodeNat n) rest (encodeNat a) ctr [] rev out⟩
      ⟨some (cmpLabel (.done (compare a n))),w,st src (encodeNat n) rest (encodeNat a) ctr [] rev
        out⟩ := by
  obtain ⟨w,hr⟩ := KeepOrder.run a n v
  have h : Agree cmpEmb (KeepOrder.st (encodeNat a) (encodeNat n) [] [])
      (st src (encodeNat n) rest (encodeNat a) ctr [] rev out) := by
    intro k
    exact (List.map_id _).symm
  exact ⟨w,ClosestValidityTools.embed_to embeds_cmp hr h h (fun _ _ => rfl)⟩

private lemma encode_cons (a : ℕ) (as : List ℕ) :
    bitEncode (a::as) = delimit (encodeNat a) ++ bitEncode as := rfl

private lemma read_then_compare (n a c : ℕ) (as : List ℕ) (src rev out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (2*a.size+3+(3*(a.size+n.size)+5))
      ⟨some .next,v,st src (encodeNat n) (bitEncode (a::as)) [] (encodeNat c) [] rev out⟩
      ⟨some (cmpLabel (.done (compare a n))),w,
        st src (encodeNat n) (bitEncode as) (encodeNat a) (encodeNat c) [] rev out⟩ := by
  let S := st src (encodeNat n) (bitEncode (a::as)) [] (encodeNat c) [] rev out
  have hne : bitEncode (a::as) ≠ [] := by
    intro h
    have hh := congrArg List.length h
    simp only [encode_cons, List.length_append,length_delimit,List.length_nil] at hh
    omega
  have hp : Run prog 1 ⟨some .next,v,S⟩ ⟨some (.split .read),true,S⟩ := by
    apply Run.single
    unfold S
    cases h : bitEncode (a::as) with
    | nil => exact (hne h).elim
    | cons b bs => simp [prog,TM2.stepAux,st]
  obtain ⟨z,hr⟩ := ClosestValidityTools.split_run splitKeys splitLabel embeds_split
    (encodeNat a) (bitEncode as) S true (encode_cons a as) rfl
  have he : update (update S splitKeys.src (bitEncode as)) splitKeys.dst (encodeNat a ++
    S splitKeys.dst) =
      st src (encodeNat n) (bitEncode as) (encodeNat a) (encodeNat c) [] rev out := by
    funext k
    cases k with
    | source | rest | counter | selected | rev | output => rfl
    | compare j => cases j with
      | temp => rfl
      | word s => cases s <;> simp [splitKeys,S,st,KeepOrder.st,current]
      | work s => cases s <;> rfl
  rw [he,length_encodeNat] at hr
  obtain ⟨w,hm⟩ := cmp_run a n src (bitEncode as) (encodeNat c) rev out z
  exact ⟨w,(((hp.le le_rfl).trans hr).trans hm).mono (by omega)⟩

private lemma emit_run (source mark rest ctr rev out : List Bool) (dummy : Bool) (a : ℕ) (v :
  Bool) :
    RunLe prog (a.size+1)
      ⟨some (.emit dummy),v,st source mark rest (if dummy then [] else encodeNat a) ctr
        (if dummy then encodeNat a else []) rev out⟩
      ⟨some .inc,false,st source mark rest [] ctr [] ((delimit (encodeNat a)).reverse ++
        rev) out⟩ := by
  let S := st source mark rest (if dummy then [] else encodeNat a) ctr
    (if dummy then encodeNat a else []) rev out
  have hkey : S (emitKey dummy) = encodeNat a := by cases dummy <;> rfl
  obtain ⟨T,hr,ha,hb,hf⟩ := emitFrame_run (M := prog) (a := emitKey dummy) (b := K.rev)
    (self := .emit dummy) (next := .inc) rfl (by cases dummy <;> decide) id (fun _ => rfl)
    (encodeNat a) [] v S (by simp [EndsBitBlock]) (by simpa only [List.map_id,List.append_nil]
      using hkey)
  have he : T = st source mark rest [] ctr [] ((delimit (encodeNat a)).reverse ++ rev) out := by
    funext k
    by_cases h₁ : k = emitKey dummy
    · subst k
      cases dummy <;> exact ha
    by_cases h₂ : k = .rev
    · subst k
      simpa only [List.map_id,S,st] using hb
    rw [hf k h₁ h₂]
    cases dummy <;> cases k with
    | compare j => cases j with
      | word t => cases t <;> simp_all [S,st,KeepOrder.st,emitKey,current]
      | work t => cases t <;> rfl
      | temp => rfl
    | _ => first | rfl | exact (h₁ rfl).elim | exact (h₂ rfl).elim
  rw [he,length_encodeNat] at hr
  exact hr.le le_rfl

private lemma inc_run (source mark rest rev out : List Bool) (c : ℕ) (v : Bool) :
    ∃ w, RunLe prog (2*c.size+2)
      ⟨some .inc,v,st source mark rest [] (encodeNat c) [] rev out⟩
      ⟨some .next,w,st source mark rest [] (encodeNat (c+1)) [] rev out⟩ := by
  let S := st source mark rest [] (encodeNat c) [] rev out
  obtain ⟨w,hr⟩ := ClosestBinarySucc.run_encodeNat (M := prog) (a := K.counter) (t := scratch)
    (self := .inc) (back := .incBack) (next := .next) rfl rfl (by decide) S v rfl c rfl
  have he : update S K.counter (encodeNat (c+1)) = st source mark rest [] (encodeNat (c+1)) [] rev
    out := by
    funext k
    cases k <;> rfl
  rw [he] at hr
  exact ⟨w,hr⟩

private lemma copy_marker_run (source mark rest rev out : List Bool) (a c : ℕ) (v : Bool) :
    RunLe prog (a.size+1+(2*c.size+2))
      ⟨some .clearMarker,v,st source mark rest (encodeNat a) (encodeNat c) [] rev out⟩
      ⟨some (.emit true),false,st source mark rest [] (encodeNat c) (encodeNat c) rev out⟩ := by
  let S := st source mark rest (encodeNat a) (encodeNat c) [] rev out
  let T := st source mark rest [] (encodeNat c) [] rev out
  have h := ClosestValidityTools.clear_run (M := prog) (a := current)
    (self := .clearMarker) (next := .copyMarker) rfl S v
  have ht : update S current [] = T := by
    funext k
    cases k with
    | compare j => cases j with
      | word t => cases t <;> rfl
      | temp => rfl
      | work t => cases t <;> rfl
    | _ => rfl
  rw [ht,show S current = encodeNat a from rfl,length_encodeNat] at h
  have hc := ClosestValidityTools.copy_run (M := prog) (a := K.counter) (b := K.selected) (t :=
    scratch)
    (first := .copyMarker) (second := .restoreMarker) (next := .emit true)
    rfl rfl (by decide) (by decide) (by decide) T false rfl
  have he : update T K.selected (T K.counter ++ T K.selected) =
      st source mark rest [] (encodeNat c) (encodeNat c) rev out := by
    funext k
    cases k <;> simp [T,st]
  rw [he,show T K.counter = encodeNat c from rfl,length_encodeNat] at hc
  exact h.trans hc

private lemma finish_run (src marks rev out : List Bool) (c : ℕ) (v : Bool) :
    ∃ w, RunLe prog (c.size+rev.length+3)
      ⟨some .next,v,st src marks [] [] (encodeNat c) [] rev out⟩
      ⟨some .done,w,st src marks [] [] [] [] [] (rev.reverse++out)⟩ := by
  let S := st src marks [] [] (encodeNat c) [] rev out
  let T := st src marks [] [] [] [] rev out
  have h₀ : Run prog 1 ⟨some .next,v,S⟩ ⟨some .clearCounter,false,S⟩ := Run.single rfl
  have hc := ClosestValidityTools.clear_run (M := prog) (a := K.counter)
    (self := .clearCounter) (next := .flush) rfl S false
  have ht : update S K.counter [] = T := by funext k; cases k <;> rfl
  rw [ht,show S K.counter=encodeNat c from rfl,length_encodeNat] at hc
  obtain ⟨w,hf⟩ := ClosestValidityTools.move_run (M := prog) (a := K.rev) (b := K.output)
    (self := .flush) (next := .done) rfl (by decide) T false
  have he : update (update T K.rev []) K.output ((T K.rev).reverse ++ T K.output) =
      st src marks [] [] [] [] [] (rev.reverse++out) := by funext k; cases k <;> rfl
  rw [he,show T K.rev=rev from rfl] at hf
  exact ⟨w,(((h₀.le le_rfl).trans hc).trans hf).mono (by omega)⟩

private lemma scan_run (B n : ℕ) (src out : List Bool) : ∀ (xs : List ℕ) (i : ℕ) (rev : List Bool)
    (v : Bool), n+i+xs.length ≤ B → (bitEncode xs).length ≤ B →
    ∃ w, RunLe prog ((xs.length+1)*(30*B+30)+rev.length)
      ⟨some .next,v,st src (encodeNat n) (bitEncode xs) [] (encodeNat (n+i)) [] rev out⟩
      ⟨some .done,w,st src (encodeNat n) [] [] [] [] []
        (rev.reverse ++ bitEncode (dummyFill n i xs) ++ out)⟩ := by
  intro xs
  induction xs with
  | nil =>
    intro i rev v hbound _
    obtain ⟨w,hr⟩ := finish_run src (encodeNat n) rev out (n+i) v
    have hsize : (n+i).size ≤ B :=
      Nat.size_le.mpr ((show n+i≤B by simpa only [List.length_nil,Nat.add_zero] using
        hbound).trans_lt
        Nat.lt_two_pow_self)
    refine ⟨w,?_⟩
    change RunLe prog ((0+1)*(30*B+30)+rev.length)
      ⟨some .next,v,st src (encodeNat n) [] [] (encodeNat (n+i)) [] rev out⟩
      ⟨some .done,w,st src (encodeNat n) [] [] [] [] [] ((rev.reverse++[])++out)⟩
    rw [List.append_nil]
    exact hr.mono (by omega)
  | cons a xs ih =>
    intro i rev v hbound hbits
    have hb : n+i+xs.length+1 ≤ B := by simpa only [List.length_cons,Nat.add_assoc] using hbound
    have hL : 2*a.size+1+(bitEncode xs).length ≤ B := by
      simpa only [encode_cons,List.length_append,length_delimit,length_encodeNat] using hbits
    have ha : a.size ≤ B := by omega
    have hn : n.size ≤ B := Nat.size_le.mpr ((show n≤B by omega).trans_lt Nat.lt_two_pow_self)
    have hc : (n+i).size ≤ B := Nat.size_le.mpr ((show n+i≤B by omega).trans_lt Nat.lt_two_pow_self)
    have hrest : (bitEncode xs).length ≤ B := by omega
    obtain ⟨v1,h1⟩ := read_then_compare n a (n+i) xs src rev out v
    by_cases hEq : a=n
    · subst a
      rw [show compare n n = .eq by simp] at h1
      have h2 := copy_marker_run src (encodeNat n) (bitEncode xs) rev out n (n+i) v1
      have h3 := emit_run src (encodeNat n) (bitEncode xs) (encodeNat (n+i)) rev out true (n+i)
        false
      let tailRev := (delimit (encodeNat (n+i))).reverse ++ rev
      obtain ⟨v4,h4⟩ := inc_run src (encodeNat n) (bitEncode xs) tailRev out (n+i) false
      have hci : n+i+1 = n+(i+1) := by omega
      rw [hci] at h4
      obtain ⟨w,ht⟩ := ih (i+1) tailRev v4 (by omega) hrest
      have hvr : tailRev.length = 2*(n+i).size+1+rev.length := by
        simp only [tailRev,List.length_append,List.length_reverse,length_delimit,length_encodeNat]
      rw [hvr] at ht
      have hOut : tailRev.reverse ++ bitEncode (dummyFill n (i+1) xs) ++ out =
          rev.reverse ++ bitEncode (dummyFill n i (n::xs)) ++ out := by
        simp only [tailRev,List.reverse_append,List.reverse_reverse,dummyFill,ite_true,
          encode_cons,List.append_assoc]
      rw [hOut] at ht
      refine ⟨w,?_⟩
      exact ((((h1.trans h2).trans h3).trans h4).trans ht).mono (by
        simp only [List.length_cons,Nat.add_mul,Nat.one_mul]; omega)
    · have hLabel : cmpLabel (.done (compare a n)) = .emit false := by
        rcases lt_or_gt_of_ne hEq with hl | hg
        · rw [compare_lt_iff_lt.mpr hl]; rfl
        · rw [compare_gt_iff_gt.mpr hg]; rfl
      rw [hLabel] at h1
      have h2 := emit_run src (encodeNat n) (bitEncode xs) (encodeNat (n+i)) rev out false a v1
      let tailRev := (delimit (encodeNat a)).reverse ++ rev
      obtain ⟨v3,h3⟩ := inc_run src (encodeNat n) (bitEncode xs) tailRev out (n+i) false
      rw [show n+i+1=n+(i+1) by omega] at h3
      obtain ⟨w,ht⟩ := ih (i+1) tailRev v3 (by omega) hrest
      have hvr : tailRev.length = 2*a.size+1+rev.length := by
        simp only [tailRev,List.length_append,List.length_reverse,length_delimit,length_encodeNat]
      rw [hvr] at ht
      have hOut : tailRev.reverse ++ bitEncode (dummyFill n (i+1) xs) ++ out =
          rev.reverse ++ bitEncode (dummyFill n i (a::xs)) ++ out := by
        simp only [tailRev,List.reverse_append,List.reverse_reverse,dummyFill,hEq,ite_false,
          encode_cons,List.append_assoc]
      rw [hOut] at ht
      refine ⟨w,?_⟩
      exact (((h1.trans h2).trans h3).trans ht).mono (by
        simp only [List.length_cons,Nat.add_mul,Nat.one_mul]; omega)

/- The bound is polynomial in the ambient degree, the slot count and encoded input length. -/
def time (n : ℕ) (xs : List ℕ) : ℕ := 2*(bitEncode xs).length+2 + (2*n.size+2) +
  (xs.length+1)*(30*(n+xs.length+(bitEncode xs).length)+30)

/- Translate a canonical slot list without altering the source, marker, or old output. -/
theorem run (n : ℕ) (xs : List ℕ) (out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (time n xs) ⟨some .copyRows,v,initial n xs out⟩
      ⟨some .done,w,result n xs out⟩ := by
  let S := initial n xs out
  let T := st (bitEncode xs) (encodeNat n) (bitEncode xs) [] [] [] [] out
  have h1 := ClosestValidityTools.copy_run (M := prog) (a := K.source) (b := K.rest) (t := scratch)
    (first := .copyRows) (second := .restoreRows) (next := .copyCounter)
    rfl rfl (by decide) (by decide) (by decide) S v rfl
  have hT : update S K.rest (S K.source ++ S K.rest) = T := by
    funext k
    cases k <;> simp [S,T,initial,st]
  rw [hT,show S K.source=bitEncode xs from rfl] at h1
  have h2 := ClosestValidityTools.copy_run (M := prog) (a := marker) (b := K.counter) (t := scratch)
    (first := .copyCounter) (second := .restoreCounter) (next := .next)
    rfl rfl (by decide) (by decide) (by decide) T false rfl
  have h2' : update T K.counter (T marker ++ T K.counter) =
      st (bitEncode xs) (encodeNat n) (bitEncode xs) [] (encodeNat n) [] [] out := by
    funext k
    cases k <;> simp [T,st,marker,KeepOrder.st]
  rw [h2',show T marker=encodeNat n from rfl,length_encodeNat] at h2
  obtain ⟨w,h⟩ := scan_run (n+xs.length+(bitEncode xs).length) n (bitEncode xs) out xs 0 [] false
    (by omega) (by omega)
  simp only [Nat.add_zero,List.length_nil,List.reverse_nil,List.nil_append] at h
  exact ⟨w,(h1.trans h2).trans h⟩

/- Same translation within any caller, with all unrelated stacks preserved. -/
theorem run_embedded {J A : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → A) {M : A → TM2.Stmt Γ A Bool}
    (he : Embeds E φ prog M) (n : ℕ) (xs : List ℕ) (out : List Bool) (v : Bool) (S : ∀ j,
      List (Γ j))
    (hS : Agree E (initial n xs out) S) :
    ∃ w T, RunLe M (time n xs) ⟨some (φ .copyRows),v,S⟩ ⟨some (φ .done),w,T⟩ ∧
      Agree E (result n xs out) T ∧ Frame E S T := by
  obtain ⟨w,hr⟩ := run n xs out v
  obtain ⟨T,h,ha,hf⟩ := runLe_embed φ he hr hS
  exact ⟨w,T,h,ha,hf⟩

end Cslib.Complexity.ClosestDummyLabels
