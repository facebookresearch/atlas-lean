/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PairSplit
public import CSLibExt.Computability.CookLevin

/-!
# Fixed-arity framing

Split a bounded number of list frames, reject missing frames or a leftover suffix, and relate
the raw payloads to the standard bitstring decoder.
-/

@[expose] public section

section

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

namespace Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.FixedFrames

-- Read exactly the given fixed number of frames. Reject both a short input and a tail.
def decode : ℕ → List Bool → Option (List (List Bool))
  | 0, x => if x = [] then some [] else none
  | k+1, x => (undelimit x).bind fun p => (decode k p.2).map (p.1 :: ·)

inductive K (n : ℕ) | input | work | slot (i : Fin n)
  deriving DecidableEq

instance (n : ℕ) : Fintype (K n) where
  elems := {K.input, .work} ∪ Finset.univ.image K.slot
  complete k := by cases k <;> simp

inductive Lab (n : ℕ) | scan (i : Fin n) (l : PairSplit.Lab) | tail | yes | no
  deriving DecidableEq

instance (n : ℕ) : Fintype (Lab n) where
  elems := {Lab.tail, .yes, .no} ∪ Finset.univ.image (fun v : Fin n × PairSplit.Lab
    => .scan v.1 v.2)
  complete l := by
    cases l with
    | scan i l => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, l), by simp, rfl⟩)
    | _ => simp

def entry (n i : ℕ) : Lab n := if h : i < n then .scan ⟨i, h⟩ .read else .tail

def emb {n : ℕ} (i : Fin n) : SEmb (fun _ : PairSplit.K => Bool) (fun _ : K n => Bool) where
  e
    | .input => .input
    | .left => .slot i
    | .scratch => .work
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  ι _ := Equiv.refl Bool

def jump {n : ℕ} (i : Fin n) : PairSplit.Lab → Lab n
  | .good => entry n (i.val+1)
  | .bad => .no
  | l => .scan i l

def prog {n : ℕ} : Lab n → TM2.Stmt (fun _ : K n => Bool) (Lab n) Bool
  | .scan i l => mapS (emb i) (jump i) (PairSplit.prog l)
  | .tail => .peek .input (fun _ o => o.isNone) <| .branch id
      (.goto fun _ => .yes) (.goto fun _ => .no)
  | .yes | .no => .halt

private lemma embeds_split {n : ℕ} (i : Fin n) :
    Embeds (emb i) (jump i) PairSplit.prog prog := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma slot_frame {n : ℕ} {i j : Fin n} {S T : K n → List Bool}
    (hf : Frame (emb i) S T) (hne : j ≠ i) : T (.slot j) = S (.slot j) := by
  apply hf
  intro k
  cases k <;> simp [emb, Ne.symm hne]

private lemma scan_run {n : ℕ} (k i : ℕ) (hki : i + k = n)
    (buf : List Bool) (S : K n → List Bool) (v : Bool) (hin : S .input = buf)
    (hw : S .work = []) (hz : ∀ j : Fin n, i ≤ j.val → S (.slot j) = []) :
    ∃ v' T, RunLe prog (k * (buf.length+1)+1) ⟨some (entry n i), v, S⟩
      ⟨some (if (decode k buf).isSome then .yes else .no), v', T⟩ ∧
      (∀ j : Fin n, j.val < i → T (.slot j) = S (.slot j)) ∧
      (∀ fields, decode k buf = some fields → T .input = [] ∧ T .work = [] ∧
        ∀ j : Fin n, i ≤ j.val → fields[j.val-i]? = some (T (.slot j))) := by
  induction k generalizing i buf S v with
  | zero =>
    have hi : i = n := by omega
    subst i
    have hlabel : entry n n = (.tail : Lab n) := by simp [entry]
    cases buf with
    | nil =>
      have hs : Run prog 1 ⟨some (entry n n), v, S⟩ ⟨some .yes, true, S⟩ := by
        rw [hlabel]
        apply Run.single
        simp [prog, TM2.stepAux, hin]
      refine ⟨true, S, by simpa [decode] using hs.le (Nat.le_refl _), fun _ _ => rfl, ?_⟩
      intro fields hf
      exact ⟨hin, hw, fun j hj => (Nat.not_le_of_lt j.isLt hj).elim⟩
    | cons b buf =>
      have hs : Run prog 1 ⟨some (entry n n), v, S⟩ ⟨some .no, false, S⟩ := by
        rw [hlabel]
        apply Run.single
        simp [prog, TM2.stepAux, hin]
      exact ⟨false, S, by simpa [decode] using hs.le (Nat.le_refl _), fun _ _ => rfl,
        fun f hf => by simp [decode] at hf⟩
  | succ k ih =>
    have hi : i < n := by omega
    let j : Fin n := ⟨i, hi⟩
    have hinEntry : entry n i = Lab.scan j .read := by simp [entry, hi, j]
    have ha : Agree (emb j) (PairSplit.st buf [] []) S := by
      intro z
      cases z with
      | input => simpa [emb, PairSplit.st] using hin
      | left => simpa [emb, PairSplit.st] using hz j (by rfl)
      | scratch => simpa [emb, PairSplit.st] using hw
    obtain ⟨v₁, T₁, hr, hf, hout⟩ := PairSplit.run_embedded (emb j) (jump j)
      (embeds_split j) buf v S ha
    have hj : j.val = i := rfl
    have hprev (a : Fin n) (ha : a.val < i) : a ≠ j := by
      intro e
      exact ha.ne (congrArg Fin.val e |>.trans hj)
    cases hdec : undelimit buf with
    | none =>
      refine ⟨v₁, T₁, ?_, fun a ha => slot_frame hf (hprev a ha), ?_⟩
      · have hb : buf.length+1 ≤ (k+1)*(buf.length+1)+1 := by rw [Nat.add_mul]; omega
        simpa [decode, hdec, jump, hinEntry] using hr.mono hb
      · intro fields hx
        simp [decode, hdec] at hx
    | some p =>
      obtain ⟨field, rest⟩ := p
      have hout' := hout field rest hdec
      have htin : T₁ .input = rest := by simpa [emb, PairSplit.st] using hout' .input
      have htw : T₁ .work = [] := by simpa [emb, PairSplit.st] using hout' .scratch
      have hslot : T₁ (.slot j) = field := by simpa [emb, PairSplit.st] using hout' .left
      have hpres (a : Fin n) (ha : i+1 ≤ a.val) : T₁ (.slot a) = [] := by
        have hne : a ≠ j := by
          intro e
          have hh := congrArg Fin.val e |>.trans hj
          omega
        rw [slot_frame hf hne]
        exact hz a (by omega)
      obtain ⟨v₂, T₂, hr₂, hpre, hout₂⟩ := ih (i+1) (by omega) rest T₁ v₁ htin htw hpres
      have hr₁ : RunLe prog (buf.length+1) ⟨some (entry n i), v, S⟩
          ⟨some (entry n (i+1)), v₁, T₁⟩ := by
        simpa [hdec, jump, hinEntry, j] using hr
      have hlen : rest.length ≤ buf.length := by
        rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hdec, List.length_append]
        omega
      have hbound : (buf.length+1)+(k*(rest.length+1)+1) ≤ (k+1)*(buf.length+1)+1 := by
        have hmul := Nat.mul_le_mul_left k (Nat.add_le_add_right hlen 1)
        rw [Nat.add_mul]
        omega
      refine ⟨v₂, T₂, ?_, ?_, ?_⟩
      · simpa [decode, hdec, Option.isSome_map] using (hr₁.trans hr₂).mono hbound
      · intro a ha
        exact (hpre a (by omega)).trans (slot_frame hf (hprev a ha))
      · intro fields hfields
        change (undelimit buf).bind (fun p => (decode k p.2).map (p.1 :: ·)) = _ at hfields
        rw [hdec] at hfields
        change ((decode k rest).map (field :: ·)) = _ at hfields
        obtain ⟨tail, htail, rfl⟩ := Option.map_eq_some_iff.mp hfields
        obtain ⟨hf1, hf2, hslots⟩ := hout₂ tail htail
        refine ⟨hf1, hf2, ?_⟩
        intro a ha
        by_cases he : a.val = i
        · have hja : a = j := Fin.ext he
          subst a
          rw [hpre j (by dsimp [j]; omega), hslot]
          simp [j]
        · have ha' : i+1 ≤ a.val := by omega
          have he' : a.val-i = (a.val-(i+1))+1 := by omega
          rw [he']
          exact hslots a ha'

lemma run (n : ℕ) (buf : List Bool) (v : Bool) (S : K n → List Bool)
    (hin : S .input = buf) (hw : S .work = []) (hz : ∀ j : Fin n, S (.slot j) = []) :
    ∃ v' T, RunLe prog (n * (buf.length+1)+1) ⟨some (entry n 0), v, S⟩
      ⟨some (if (decode n buf).isSome then .yes else .no), v', T⟩ ∧
      (∀ fields, decode n buf = some fields → T .input = [] ∧ T .work = [] ∧
        ∀ j : Fin n, fields[j.val]? = some (T (.slot j))) := by
  obtain ⟨v', T, hr, _, hx⟩ := scan_run n 0 (by omega) buf S v hin hw (fun j _ => hz j)
  exact ⟨v', T, hr, fun fields hf => by simpa using hx fields hf⟩

end Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.FixedFrames

end

section

open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

namespace Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.FixedFrames

lemma decode_iff {k : ℕ} {buf : List Bool} {fs : List (List Bool)} :
    decode k buf = some fs ↔ fs.length = k ∧ buf = (fs.map delimit).flatten := by
  induction k generalizing buf fs with
  | zero =>
    by_cases hb : buf = []
    · subst buf
      simp only [decode, ite_true, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · intro h
        exact (List.length_eq_zero_iff.mp h.1).symm
    · rw [decode, ite_eq_right hb]
      constructor
      · intro h
        cases h
      · rintro ⟨hl, hbuf⟩
        have he : fs = [] := List.length_eq_zero_iff.mp hl
        exact (hb (hbuf.trans (by simp [he]))).elim
  | succ k ih =>
    constructor
    · intro h
      change (undelimit buf).bind (fun x => (decode k x.2).map (x.1 :: ·)) = some fs at h
      obtain ⟨⟨f, tail⟩, hu, hm⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.mp hm
      obtain ⟨hl, ht⟩ := ih.mp hq
      change tail = (qs.map delimit).flatten at ht
      exact ⟨by simp [hl], ((Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu).trans
        (congrArg (delimit f ++ ·) ht)⟩
    · rintro ⟨hl, hbuf⟩
      cases fs with
      | nil => simp at hl
      | cons f qs =>
        subst buf
        have hq : decode k ((qs.map delimit).flatten) = some qs := ih.mpr
          ⟨by simpa using hl, rfl⟩
        simp [decode, hq]

lemma bitDecode_of_frames {α : Type} [BitstringEncoding α] {n : ℕ}
    {buf : List Bool} {fs : List (List Bool)} (h : decode n buf = some fs) :
    bitDecode (α := List α) buf = fs.mapM bitDecode := by
  rw [(decode_iff.mp h).2]
  change (undelimitBlocks (fs.map delimit).flatten).bind (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit]
  rfl

private lemma option_mapM_length {α β : Type} (f : α → Option β)
    {xs : List α} {ys : List β} (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    have h' : ([] : List β) = ys := Option.some.inj h
    simp [← h']
  | cons x xs ih =>
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hfx : f x with
    | none => simp [hfx] at h
    | some b =>
      cases hxs : xs.mapM f with
      | none => simp [hfx, hxs] at h
      | some ys' =>
        have hy : b :: ys' = ys := by simpa [hfx, hxs] using h
        subst ys
        simp [ih hxs]

lemma frames_of_bitDecode {α : Type} [BitstringEncoding α] {buf : List Bool} {xs : List α}
    (h : bitDecode buf = some xs) :
    ∃ fs, decode xs.length buf = some fs ∧ fs.mapM bitDecode = some xs := by
  change (undelimitBlocks buf).bind (List.mapM bitDecode) = some xs at h
  obtain ⟨fs, hp, hf⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨fs, decode_iff.mpr ⟨(option_mapM_length _ hf).symm, blocks_decode_sound hp⟩, hf⟩

lemma frame_size_le {n : ℕ} {buf : List Bool} {fs : List (List Bool)}
    (h : decode n buf = some fs) : ∀ p ∈ fs, p.length ≤ buf.length := by
  have he := (decode_iff.mp h).2
  subst buf
  clear h
  induction fs with
  | nil => simp
  | cons q fs ih =>
    intro p hp
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp hp with rfl | hp
    · omega
    · have hh := ih p hp
      omega

end Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.FixedFrames

end
