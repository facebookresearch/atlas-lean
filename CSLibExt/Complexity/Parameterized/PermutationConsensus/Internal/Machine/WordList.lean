/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Machine.Final

/-! # Decoding and membership of word lists

The canonical code of a list of bit lists is recognized by a finite-state scan. -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.Machine

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Computability

theorem undelimit_spec : ∀ (w p r : List Bool), undelimit w = some (p, r) → w = delimit p ++ r := by
  intro w
  induction w using undelimit.induct with
  | case1 rest =>
    intro p r h
    have h' : [] = p ∧ rest = r := by simpa [undelimit] using h
    obtain ⟨rfl, rfl⟩ := h'
    rfl
  | case2 b input ih =>
    intro p r h
    simp only [undelimit, Option.map_eq_some_iff] at h
    obtain ⟨⟨q, r'⟩, hq, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp [delimit, ih q r' hq]
  | case3 l h1 h2 => intro p r h; simp [undelimit] at h

theorem undelimitBlocksAux_spec : ∀ (fuel : ℕ) (w : List Bool) (ps : List (List Bool)),
    undelimitBlocksAux fuel w = some ps → w = (ps.map delimit).flatten := by
  intro fuel
  induction fuel with
  | zero =>
    intro w ps h
    cases w with
    | nil =>
      have h' : [] = ps := by simpa [undelimitBlocksAux] using h
      subst h'; rfl
    | cons b w => simp [undelimitBlocksAux] at h
  | succ fuel ih =>
    intro w ps h
    cases w with
    | nil =>
      have h' : [] = ps := by simpa [undelimitBlocksAux] using h
      subst h'; rfl
    | cons b w =>
      simp only [undelimitBlocksAux, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨⟨p, r⟩, hu, ps', hps', rfl⟩ := h
      have h1 := undelimit_spec _ _ _ hu
      have h2 := ih r ps' hps'
      simp [h1, h2]

theorem undelimitBlocks_spec (w : List Bool) (ps : List (List Bool))
    (h : undelimitBlocks w = some ps) : w = (ps.map delimit).flatten :=
  undelimitBlocksAux_spec _ _ _ h

theorem bitDecode_bool_spec (l : List Bool) (b : Bool) (h : bitDecode (α := Bool) l = some b) :
    l = [b] := by
  cases l with
  | nil =>
    have : bitDecode (α := Bool) [] = none := rfl
    rw [this] at h; cases h
  | cons a l =>
    cases l with
    | nil =>
      have : bitDecode (α := Bool) [a] = some a := rfl
      rw [this] at h; injection h with h; simp [h]
    | cons a' l =>
      have : bitDecode (α := Bool) (a :: a' :: l) = none := rfl
      rw [this] at h; cases h

theorem mapM_bool_spec : ∀ (ps : List (List Bool)) (x : List Bool),
    ps.mapM (bitDecode (α := Bool)) = some x → ps = x.map fun b => [b] := by
  intro ps
  induction ps with
  | nil =>
    intro x h
    have h' : [] = x := by simpa using h
    subst h'; rfl
  | cons p ps ih =>
    intro x h
    cases hp : bitDecode (α := Bool) p with
    | none => simp [List.mapM_cons, hp] at h
    | some b =>
      cases hq : ps.mapM (bitDecode (α := Bool)) with
      | none => simp [List.mapM_cons, hp, hq] at h
      | some x' =>
        have h' : b :: x' = x := by simpa [List.mapM_cons, hp, hq] using h
        subst h'
        simp [bitDecode_bool_spec p b hp, ih x' hq]

theorem bitDecode_listBool_spec (p x : List Bool) (h : bitDecode (α := List Bool) p = some x) :
    bitEncode x = p := by
  change ((undelimitBlocks p).bind (·.mapM bitDecode)) = some x at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨ps, hps, hm⟩ := h
  rw [undelimitBlocks_spec p ps hps, mapM_bool_spec ps x hm]
  rfl

theorem mapM_listBool_spec : ∀ (ps : List (List Bool)) (l : List (List Bool)),
    ps.mapM (bitDecode (α := List Bool)) = some l → ps = l.map bitEncode := by
  intro ps
  induction ps with
  | nil =>
    intro l h
    have h' : [] = l := by simpa using h
    subst h'; rfl
  | cons p ps ih =>
    intro l h
    cases hp : bitDecode (α := List Bool) p with
    | none => simp [List.mapM_cons, hp] at h
    | some x =>
      cases hq : ps.mapM (bitDecode (α := List Bool)) with
      | none => simp [List.mapM_cons, hp, hq] at h
      | some l' =>
        have h' : x :: l' = l := by simpa [List.mapM_cons, hp, hq] using h
        subst h'
        simp [← bitDecode_listBool_spec p x hp, ih l' hq]

theorem bitDecode_words_spec (w : List Bool) (l : List (List Bool))
    (h : bitDecode (α := List (List Bool)) w = some l) : bitEncode l = w := by
  change ((undelimitBlocks w).bind (·.mapM bitDecode)) = some l at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨ps, hps, hm⟩ := h
  rw [undelimitBlocks_spec w ps hps, mapM_listBool_spec ps l hm]
  rfl

/-- The states of the recognizer of the canonical code of a list of bit lists. -/
inductive St | A | D | C1 | C2 | C3 | C4 | C5 | X
  deriving DecidableEq

instance : Fintype St where
  elems := ⟨↑[St.A, .D, .C1, .C2, .C3, .C4, .C5, .X], by decide⟩
  complete := fun x => by cases x <;> decide

/-- The transitions of the recognizer. -/
def stStep : St → Bool → St
  | .A, true => .C1
  | .A, false => .A
  | .D, true => .C1
  | .D, false => .A
  | .C1, true => .C2
  | .C2, true => .C3
  | .C3, _ => .C4
  | .C4, true => .C5
  | .C5, false => .D
  | _, _ => .X

/-- The run of the recognizer. -/
def stRun (q : St) (w : List Bool) : St := w.foldl stStep q

theorem stRun_X (w : List Bool) : stRun .X w = .X := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa [stRun, stStep] using ih

theorem foldl_stStep_X (w : List Bool) : List.foldl stStep .X w = .X := stRun_X w

theorem stRun_frame (x : List Bool) (r : List Bool) :
    stRun .D (delimit (bitEncode x) ++ r) = stRun .A r := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    have : delimit (bitEncode (b :: x)) = [true, true, true, b, true, false] ++
        delimit (bitEncode x) := rfl
    rw [this, List.append_assoc]
    simpa [stRun, stStep] using ih

theorem stRun_AD (a : Bool) (w : List Bool) : stRun .A (a :: w) = stRun .D (a :: w) := by
  cases a <;> rfl

theorem stRun_encode (l : List (List Bool)) : stRun .A (bitEncode l) = .A := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e : bitEncode (x :: l) = delimit (bitEncode x) ++ bitEncode l := rfl
    rw [e]
    obtain ⟨a, w, hw⟩ : ∃ a w, delimit (bitEncode x) = a :: w := by
      cases hx : bitEncode x with
      | nil => exact ⟨false, [], rfl⟩
      | cons b t => exact ⟨true, b :: delimit t, rfl⟩
    rw [hw, List.cons_append, stRun_AD, ← List.cons_append, ← hw, stRun_frame, ih]

theorem stRun_sound_aux : ∀ (n : ℕ) (w : List Bool), w.length ≤ n → stRun .D w = .A →
    ∃ (y : List Bool) (r : List Bool), w = delimit (bitEncode y) ++ r ∧ stRun .A r = .A := by
  intro n
  induction n with
  | zero =>
    intro w hw h
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; cases h
  | succ n ih =>
    intro w hw h
    rcases w with _ | ⟨a, w'⟩
    · cases h
    cases a
    · exact ⟨[], w', rfl, by simpa [stRun, stStep] using h⟩
    · rcases w' with _ | ⟨a2, w2⟩
      · simp [stRun, stStep] at h
      cases a2
      · simp [stRun, stStep, foldl_stStep_X] at h
      rcases w2 with _ | ⟨a3, w3⟩
      · simp [stRun, stStep] at h
      cases a3
      · simp [stRun, stStep, foldl_stStep_X] at h
      rcases w3 with _ | ⟨b, w4⟩
      · simp [stRun, stStep] at h
      rcases w4 with _ | ⟨a5, w5⟩
      · simp [stRun, stStep] at h
      cases a5
      · simp [stRun, stStep, foldl_stStep_X] at h
      rcases w5 with _ | ⟨a6, w6⟩
      · simp [stRun, stStep] at h
      cases a6
      · have h6 : stRun .D w6 = .A := by simpa [stRun, stStep] using h
        obtain ⟨y, r, hy, hr⟩ := ih w6 (by simp at hw; omega) h6
        refine ⟨b :: y, r, ?_, hr⟩
        have e : delimit (bitEncode (b :: y)) = [true, true, true, b, true, false] ++
            delimit (bitEncode y) := rfl
        rw [e, hy]
        simp
      · simp [stRun, stStep, foldl_stStep_X] at h

theorem stRun_sound (n : ℕ) (w : List Bool) (hw : w.length ≤ n) (h : stRun .A w = .A) :
    ∃ l : List (List Bool), bitEncode l = w := by
  induction n using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    rcases w with _ | ⟨a, w'⟩
    · exact ⟨[], rfl⟩
    · rw [stRun_AD] at h
      obtain ⟨y, r, hy, hr⟩ := stRun_sound_aux _ _ le_rfl h
      have hlen : r.length < (a :: w').length := by
        rw [hy]
        simp only [List.length_append, length_delimit]
        omega
      obtain ⟨l, hl⟩ := ih r.length (by omega) r le_rfl hr
      exact ⟨y :: l, by rw [hy, ← hl]; rfl⟩

/-- The recognizer as a scan. -/
def validFlag : List Bool → List Bool :=
  scan (fun (q : St) (b : Bool) => (stStep q b, [])) (fun q => [decide (q = .A)]) .A

theorem polyValidFlag : IsPolyTime validFlag := polyScan _ _ _

theorem validFlag_eq (w : List Bool) : validFlag w = [decide (stRun .A w = .A)] := by
  have : ∀ (q : St) (w : List Bool),
      scan (fun (q : St) (b : Bool) => (stStep q b, ([] : List Bool))) (fun q => [decide (q = .A)])
        q w = [decide (stRun q w = .A)] := by
    intro q w
    induction w generalizing q with
    | nil => rfl
    | cons b w ih =>
      have := ih (stStep q b)
      simp only [scan, stRun, List.foldl_cons, List.nil_append] at this ⊢
      exact this
  exact this .A w

theorem decodeWords_code (w : List Bool) :
    condCopy (validFlag w ++ w) = bitEncode (KernelToAdvice.decodeWordsFn w) := by
  rw [validFlag_eq]
  by_cases h : stRun .A w = .A
  · obtain ⟨l, hl⟩ := stRun_sound w.length w le_rfl h
    subst hl
    simp [KernelToAdvice.decodeWordsFn_encode, condCopy_true, h]
  · have hn : bitDecode (α := List (List Bool)) w = none := by
      cases hd : bitDecode (α := List (List Bool)) w with
      | none => rfl
      | some l =>
        exact absurd (by rw [← bitDecode_words_spec w l hd]; exact stRun_encode l) h
    simp [KernelToAdvice.decodeWordsFn, hn, h, condCopy_false]
    rfl

/-- **Decoding a word list is computable in polynomial time.** -/
theorem isPolyTime_decodeWordsFn : IsPolyTime KernelToAdvice.decodeWordsFn := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have h1 : IsPolyTime fun s => validFlag (unframeBits s) ++ unframeBits s :=
    polyAppend (hu.comp polyValidFlag) hu
  refine polyEncoded (h1.comp polyCondCopy) ?_
  intro w
  simp only [Function.comp_apply, unframeBits_encode]
  exact decodeWords_code w

/-- A flag telling whether some bit is set. -/
def anyTrue : List Bool → List Bool :=
  scan (fun (q : Bool) (b : Bool) => (q || b, [])) (fun q => [q]) false

theorem polyAnyTrue : IsPolyTime anyTrue := polyScan _ _ _

theorem anyTrue_eq (l : List Bool) : anyTrue l = [decide (true ∈ l)] := by
  have : ∀ (q : Bool) (l : List Bool),
      scan (fun (q : Bool) (b : Bool) => (q || b, ([] : List Bool))) (fun q => [q]) q l =
        [q || decide (true ∈ l)] := by
    intro q l
    induction l generalizing q with
    | nil => simp [scan]
    | cons b l ih =>
      simp only [scan, List.nil_append]
      rw [ih]
      cases q <;> cases b <;> simp
  simpa [anyTrue] using this false l

theorem eq_of_flags (a b : List Bool) (h1 : ¬ b.length < a.length) (h2 : ¬ a.length < b.length)
    (h3 : ¬ true ∈ List.zipWith xor a b) : a = b := by
  have hl : a.length = b.length := by omega
  apply List.ext_getElem hl
  intro i hi hi'
  by_contra hne
  apply h3
  rw [List.mem_iff_getElem]
  refine ⟨i, by simp [hi, hi'], ?_⟩
  simp only [List.getElem_zipWith]
  cases ha : a[i] <;> cases hb : b[i] <;> simp_all

/-- Equality of two strings. -/
def gEq (x : List Bool) : List Bool :=
  condCopy (negBits (gtOf (fun y => eIt y) eArg x) ++
    condCopy (negBits (gtOf eArg (fun y => eIt y) x) ++
      condCopy (negBits (anyTrue (List.zipWith xor (eIt x) (eArg x))) ++ [true])))

theorem polyGEq : IsPolyTime gEq := by
  unfold gEq
  have g1 : IsPolyTime (gtOf (fun y => eIt y) eArg) := polyGtOf polyEIt polyEArg
  have g2 : IsPolyTime (gtOf eArg (fun y => eIt y)) := polyGtOf polyEArg polyEIt
  have z : IsPolyTime fun x => List.zipWith xor (eIt x) (eArg x) := polyZipXor polyEIt polyEArg
  have h3 : IsPolyTime fun x => condCopy (negBits (anyTrue (List.zipWith xor (eIt x) (eArg x))) ++
      [true]) :=
    (polyAppend ((z.comp polyAnyTrue).comp polyNegBits) (polyConst [true])).comp polyCondCopy
  have h2 : IsPolyTime fun x => condCopy (negBits (gtOf eArg (fun y => eIt y) x) ++
      condCopy (negBits (anyTrue (List.zipWith xor (eIt x) (eArg x))) ++ [true])) :=
    (polyAppend (g2.comp polyNegBits) h3).comp polyCondCopy
  exact (polyAppend (g1.comp polyNegBits) h2).comp polyCondCopy

theorem gEq_iff (a b rest cu cb : List Bool) :
    gEq (pk a cu cb b rest) = if a = b then [true] else [] := by
  unfold gEq
  simp only [eIt_pk, eArg_pk, gtOf_eq, negBits_single, anyTrue_eq]
  by_cases h : a = b
  · subst h
    simp [condCopy_true]
  · by_cases h1 : b.length < a.length
    · simp [h, h1, condCopy_false]
    · by_cases h2 : a.length < b.length
      · simp [h, h1, h2, condCopy_true, condCopy_false]
      · have h3 : true ∈ List.zipWith xor a b := by
          by_contra h3
          exact h (eq_of_flags a b h1 h2 h3)
        simp [h, h1, h2, h3, condCopy_true, condCopy_false]

/-- The membership flag of the code of a pair. -/
def memCode (s : List Bool) : List Bool := nzFlag (idxLoop gEq (delimit (r1 s) ++ r0 s))

theorem polyMemCode : IsPolyTime memCode := by
  unfold memCode
  have h0 : IsPolyTime fun s => delimit (r1 s) ++ r0 s :=
    polyAppend (polyR1.comp polyDelimit) polyR0
  exact (h0.comp (polyIdxLoop polyGEq)).comp polyNzFlag

theorem memCode_eq (z : List Bool) (ws : List (List Bool)) :
    memCode (bitEncode (z, ws)) = bitEncode (KernelToAdvice.memFn (z, ws)) := by
  have hs : bitEncode (z, ws) = delimit (bitEncode z) ++ bitEncode ws := rfl
  unfold memCode
  rw [hs, r1_delimit, r0_delimit, bitEncode_eq_blocksOf ws, idxLoop_spec, loopSpec, List.length_map]
  have hflat : (List.range ws.length).flatMap (termAt gEq (ws.map bitEncode) (bitEncode z)) =
      ws.flatMap (fun y => if y = z then [true] else []) := by
    rw [← flatMap_range_get ws _ _ (fun j hj => ?_)]
    rw [termAt_blocks _ ws _ _ hj]
    rw [gEq_iff]
    have : (bitEncode ws[j] = bitEncode z) ↔ ws[j] = z :=
      ⟨KernelToAdvice.bitEncode_injective, fun h => h ▸ rfl⟩
    simp [this]
  rw [hflat, nzFlag_eq, KernelToAdvice.memFn, bitEncode_bool]
  by_cases hz : z ∈ ws
  · have hne : ¬ (ws.flatMap (fun y => if y = z then [true] else [])).isEmpty = true := by
      intro hemp
      rw [List.isEmpty_iff, List.flatMap_eq_nil_iff] at hemp
      have := hemp z hz
      simp at this
    simp only [Bool.not_eq_true] at hne
    simp [hz, hne]
  · have hall : ws.flatMap (fun y => if y = z then [true] else []) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro y hy
      have : y ≠ z := fun h => hz (h ▸ hy)
      simp [this]
    simp [hz, hall]

/-- **Membership in a word list is computable in polynomial time.** -/
theorem isPolyTime_memFn : IsPolyTime KernelToAdvice.memFn :=
  polyEncoded polyMemCode (fun p => memCode_eq p.1 p.2)

end Cslib.Complexity.PermutationConsensus.Machine
