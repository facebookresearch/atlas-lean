/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsMarkerReduction
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrames
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackNatNormalize
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackIndexedUnaryCopy
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackBinaryCount
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackBinaryOrder
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts

/-!
# The unit-marker reduction on the stack machine, part 1: reading the exact-cover word

The machine for `markerReduce` first reads its input as the canonical code of an exact-cover
instance `(q, rows)`. A row loop splits each row frame into exactly three entry frames, rejects
a row of another shape or with two equal entries, counts the rows in unary and records the
canonical entries. Only then is the binary `q` compared with the physical row count, by a
conversion to unary whose fuel is that count, so a large `q` never controls a loop. Each entry
is then compared with `3q`. Every rejection of `markerReduceDecoded` and every decoding failure
takes the failure exit; the empty instance and the positive instances return.

The construction and its proof are derived here.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker.Emit

open Function MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding StackWords StackProgram.Code.Partial
open MetaMathlibExt.Complexity.NPComplete Cslib.Complexity.FramedCNF
open MetaMathlibExt.TM2Program (Distinct4)

/-- **Stacks of the marker machine.** Twenty-four Boolean stacks; the names below fix their
roles.

Source: derived here. -/
abbrev K := Fin 24

-- The input word.
abbrev kX : K := 0
-- The output word.
abbrev kO : K := 1
-- The raw universe word `q`.
abbrev kQR : K := 2
-- The canonical universe word `q`.
abbrev kQC : K := 3
-- The current row payload.
abbrev kR : K := 4
-- The raw entries of the current row.
abbrev kE0 : K := 5
-- The raw entries of the current row.
abbrev kE1 : K := 6
-- The raw entries of the current row.
abbrev kE2 : K := 7
-- The canonical entries of the current row.
abbrev kC0 : K := 8
-- The canonical entries of the current row.
abbrev kC1 : K := 9
-- The canonical entries of the current row.
abbrev kC2 : K := 10
-- The unary row count.
abbrev kM : K := 11
-- The entry frames, reversed.
abbrev kTB : K := 12
-- The entry frames in reading order.
abbrev kT : K := 13
-- The unary `q`.
abbrev kU : K := 14
-- The unary `3q`.
abbrev kN3 : K := 15
-- The binary `3q`.
abbrev kNB : K := 16
-- The copy of the entry frames read by the bound check.
abbrev kTC : K := 17
-- Scratch.
abbrev kT0 : K := 18
-- Scratch.
abbrev kT1 : K := 19
-- Scratch.
abbrev kT2 : K := 20
-- Scratch.
abbrev kT3 : K := 21
-- Scratch.
abbrev kT4 : K := 22
-- Scratch.
abbrev kT5 : K := 23

/-! ### One row -/

/-- **The three entries of a row payload.** The raw payloads of a row that is exactly three
frames, and nothing otherwise.

Source: derived here. -/
def rowEntries (row : List Bool) : Option (List Bool × List Bool × List Bool) :=
  (undelimit row).bind fun p => (undelimit p.2).bind fun p' => (undelimit p'.2).bind fun p'' =>
    if p''.2 = [] then some (p.1, p'.1, p''.1) else none

/-- **Whether three raw entries decode to three different numbers.**

Source: derived here. -/
def distinct3 (e : List Bool × List Bool × List Bool) : Bool :=
  decodeNat e.1 != decodeNat e.2.1 && decodeNat e.1 != decodeNat e.2.2 &&
    decodeNat e.2.1 != decodeNat e.2.2

/-- **Reversed frames of the canonical entries of a row**, as the row loop prepends them.

Source: derived here. -/
def rowFrames (e : List Bool × List Bool × List Bool) : List Bool :=
  (delimit (normalizeNat e.2.2)).reverse ++ (delimit (normalizeNat e.2.1)).reverse ++
    (delimit (normalizeNat e.1)).reverse

/-- **Split a row into its three entries.** Read a row frame from `kX` onto `kR`, count it on
`kM`, split three entry frames from `kR` onto `kE0`, `kE1`, `kE2`, and require `kR` to be empty.

Source: derived here. -/
noncomputable def rowSplit : Program K Unit :=
  bind (splitFrame kX kR kT0) fun _ =>
  bind (pushWord kM [true]) fun _ =>
  bind (splitFrame kR kE0 kT0) fun _ =>
  bind (splitFrame kR kE1 kT0) fun _ =>
  bind (splitFrame kR kE2 kT0) fun _ =>
  bind (empty kR) fun e => if e then pure () else fail

/-- **Normalize the three entries** onto `kC0`, `kC1`, `kC2`.

Source: derived here. -/
noncomputable def rowNormalize : Program K Unit :=
  bind (normalizeWord kE0 kC0 kT0 (by decide) (by decide) (by decide)) fun _ =>
  bind (normalizeWord kE1 kC1 kT0 (by decide) (by decide) (by decide)) fun _ =>
  normalizeWord kE2 kC2 kT0 (by decide) (by decide) (by decide)

/-- **Reject two equal canonical entries.**

Source: derived here. -/
noncomputable def rowDistinct : Program K Unit :=
  bind (equalWord kC0 kC1 kT1 kT2) fun b => if b then fail else
  bind (equalWord kC0 kC2 kT1 kT2) fun b => if b then fail else
  bind (equalWord kC1 kC2 kT1 kT2) fun b => if b then fail else pure ()

/-- **Record the three canonical entries**, prepending their frames reversed to `kTB`.

Source: derived here. -/
noncomputable def rowRecord : Program K Unit :=
  bind (frame kC0 kTB) fun _ => bind (frame kC1 kTB) fun _ => frame kC2 kTB

/-- **One row of the input loop.** On an empty row word, stop; otherwise split, normalize,
check and record one row.

Source: derived here. -/
noncomputable def rowStep : Program K Bool :=
  bind (empty kX) fun e => if e then pure false else
  bind rowSplit fun _ => bind rowNormalize fun _ => bind rowDistinct fun _ =>
  bind rowRecord fun _ => pure true

/-- **The row loop's working stacks are empty.**

Source: derived here. -/
def RowScratch (S : Store K) : Prop :=
  S kR = [] ∧ S kE0 = [] ∧ S kE1 = [] ∧ S kE2 = [] ∧ S kC0 = [] ∧ S kC1 = [] ∧ S kC2 = [] ∧
    S kT0 = [] ∧ S kT1 = [] ∧ S kT2 = []

/-- **The store after a row.**

Source: derived here. -/
def afterRow (S : Store K) (rest : List Bool) (e : List Bool × List Bool × List Bool) :
    Store K :=
  update (update (update S kX rest) kM (true :: S kM)) kTB (rowFrames e ++ S kTB)

theorem bind_if_false {β : Type} {p : Program K Bool} {q₁ q₂ : Program K β} {B C : ℕ}
    {S T : Store K} {out : Option (β × Store K)} (h₁ : Works p B S (some (false, T)))
    (h₂ : Works q₂ C T out) : Works (bind p fun b => if b then q₁ else q₂) (B + C) S out :=
  bind_some (q := fun b => if b then q₁ else q₂) h₁ (by simpa using h₂)

theorem bind_if_true {β : Type} {p : Program K Bool} {q₁ q₂ : Program K β} {B C : ℕ}
    {S T : Store K} {out : Option (β × Store K)} (h₁ : Works p B S (some (true, T)))
    (h₂ : Works q₁ C T out) : Works (bind p fun b => if b then q₁ else q₂) (B + C) S out :=
  bind_some (q := fun b => if b then q₁ else q₂) h₁ (by simpa using h₂)

theorem normalizeNat_eq_iff (a b : List Bool) :
    normalizeNat a = normalizeNat b ↔ decodeNat a = decodeNat b := by
  rw [normalizeNat_eq_encode_decode, normalizeNat_eq_encode_decode]
  constructor
  · intro h
    simpa only [decode_encodeNat] using congrArg decodeNat h
  · exact congrArg encodeNat


/-- **The store after splitting a row.**

Source: derived here. -/
def splitStore (S : Store K) (rest : List Bool) (e : List Bool × List Bool × List Bool) :
    Store K :=
  update (update (update (update (update S kX rest) kM (true :: S kM)) kE0 e.1) kE1 e.2.1)
    kE2 e.2.2

/-- **Splitting a row.** From a store whose row-loop scratch is empty, the split reads the first
frame of `kX`; it returns exactly when that frame is a row of three entry frames, with the row
counted and its raw entries on `kE0`, `kE1`, `kE2`.

Source: derived here. -/
theorem rowSplit_run (S : Store K) (hS : RowScratch S) :
    Works rowSplit (4 * (S kX).length + 12) S
      ((undelimit (S kX)).bind fun p =>
        (rowEntries p.1).map fun e => ((), splitStore S p.2 e)) := by
  obtain ⟨hR, hE0, hE1, hE2, -, -, -, hT0, -, -⟩ := hS
  have h₁ := splitFrame_run kX kR kT0 (by decide) (by decide) (by decide) S hT0
  cases hu : undelimit (S kX) with
  | none =>
    rw [hu] at h₁
    refine Works.mono ?_ (le_refl _ |>.trans (by omega : (S kX).length + 2 ≤ _))
    unfold rowSplit
    exact bind_none h₁
  | some pr =>
    obtain ⟨row, rest⟩ := pr
    have hw := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
    have hlen : row.length ≤ (S kX).length := by
      rw [hw, List.length_append, length_delimit]; omega
    rw [hu] at h₁
    simp only [Option.map_some] at h₁
    set S₁ := setTwo S kX kR rest (row ++ S kR) with hS₁
    have h₂ := pushWord_run kM [true] S₁
    set S₂ := update S₁ kM ([true] ++ S₁ kM) with hS₂
    have h2R : S₂ kR = row := by simp +decide [S₂, S₁, setTwo, hR]
    have h2T : S₂ kT0 = [] := by simp +decide [S₂, S₁, setTwo, hT0]
    have h₃ := splitFrame_run kR kE0 kT0 (by decide) (by decide) (by decide) S₂ h2T
    rw [h2R] at h₃
    simp only [Option.bind_some]
    unfold rowEntries
    cases hu1 : undelimit row with
    | none =>
      rw [hu1] at h₃
      refine Works.mono (B := (S kX).length + 2 + (1 + (row.length + 2))) ?_ (by omega)
      unfold rowSplit
      exact bind_some h₁ (bind_some h₂ (bind_none h₃))
    | some pr1 =>
      obtain ⟨a, r1⟩ := pr1
      have hr1 := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu1
      rw [hu1] at h₃
      simp only [Option.map_some] at h₃
      set S₃ := setTwo S₂ kR kE0 r1 (a ++ S₂ kE0) with hS₃
      have h3T : S₃ kT0 = [] := by simp +decide [S₃, setTwo, h2T]
      have h₄ := splitFrame_run kR kE1 kT0 (by decide) (by decide) (by decide) S₃ h3T
      have h3R : S₃ kR = r1 := by simp +decide [S₃, setTwo]
      rw [h3R] at h₄
      have hl1 : r1.length ≤ row.length := by
        rw [hr1, List.length_append, length_delimit]; omega
      simp only [Option.bind_some]
      cases hu2 : undelimit r1 with
      | none =>
        rw [hu2] at h₄
        refine Works.mono (B := (S kX).length + 2 + (1 + (row.length + 2 + (r1.length + 2))))
          ?_ (by omega)
        unfold rowSplit
        exact bind_some h₁ (bind_some h₂ (bind_some h₃ (bind_none h₄)))
      | some pr2 =>
        obtain ⟨b, r2⟩ := pr2
        have hr2 := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu2
        rw [hu2] at h₄
        simp only [Option.map_some] at h₄
        set S₄ := setTwo S₃ kR kE1 r2 (b ++ S₃ kE1) with hS₄
        have h4T : S₄ kT0 = [] := by simp +decide [S₄, setTwo, h3T]
        have h₅ := splitFrame_run kR kE2 kT0 (by decide) (by decide) (by decide) S₄ h4T
        have h4R : S₄ kR = r2 := by simp +decide [S₄, setTwo]
        rw [h4R] at h₅
        have hl2 : r2.length ≤ r1.length := by
          rw [hr2, List.length_append, length_delimit]; omega
        simp only [Option.bind_some]
        cases hu3 : undelimit r2 with
        | none =>
          rw [hu3] at h₅
          refine Works.mono (B := (S kX).length + 2 + (1 + (row.length + 2 + (r1.length + 2 +
            (r2.length + 2))))) ?_ (by omega)
          unfold rowSplit
          exact bind_some h₁ (bind_some h₂ (bind_some h₃ (bind_some h₄ (bind_none h₅))))
        | some pr3 =>
          obtain ⟨c, r3⟩ := pr3
          have hr3 := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu3
          rw [hu3] at h₅
          simp only [Option.map_some] at h₅
          set S₅ := setTwo S₄ kR kE2 r3 (c ++ S₄ kE2) with hS₅
          have h₆ := empty_run kR S₅
          have h5R : S₅ kR = r3 := by simp +decide [S₅, setTwo]
          rw [h5R] at h₆
          have hl3 : r2.length ≥ r3.length := by
            rw [hr3, List.length_append, length_delimit]; omega
          simp only [Option.bind_some]
          by_cases h3 : r3 = []
          · subst h3
            have h₇ := pure_run (Γ := fun _ : K => Bool) () S₅
            have hfin : S₅ = splitStore S rest (a, b, c) := by
              funext k
              fin_cases k <;>
                simp +decide [S₅, S₄, S₃, S₂, S₁, splitStore, setTwo, hR, hE0, hE1, hE2]
            rw [ite_eq_left rfl]
            simp only [Option.map_some]
            rw [← hfin]
            refine Works.mono (B := (S kX).length + 2 + (1 + (row.length + 2 + (r1.length + 2 +
              (r2.length + 2 + (1 + 1)))))) ?_ (by omega)
            unfold rowSplit
            exact bind_some h₁ (bind_some h₂ (bind_some h₃ (bind_some h₄ (bind_some h₅
              (bind_some (q := fun e => if e then pure () else fail) h₆ h₇)))))
          · have h₇ := fail_run (α := Unit) (Γ := fun _ : K => Bool) S₅
            rw [ite_eq_right h3]
            have hne : List.isEmpty r3 = false := by simpa using h3
            rw [hne] at h₆
            simp only [Option.map_none]
            refine Works.mono (B := (S kX).length + 2 + (1 + (row.length + 2 + (r1.length + 2 +
              (r2.length + 2 + (1 + 1)))))) ?_ (by omega)
            unfold rowSplit
            exact bind_some h₁ (bind_some h₂ (bind_some h₃ (bind_some h₄ (bind_some h₅
              (bind_some (q := fun e => if e then pure () else fail) h₆ h₇)))))


/-- **Normalizing the entries.**

Source: derived here. -/
theorem rowNormalize_run (S : Store K) (hC0 : S kC0 = []) (hC1 : S kC1 = []) (hC2 : S kC2 = [])
    (hT0 : S kT0 = []) :
    Works rowNormalize (2 * (S kE0).length + 2 * (S kE1).length + 2 * (S kE2).length + 9) S
      (some ((), update (update (update (update (update (update S kE0 []) kC0
        (normalizeNat (S kE0))) kE1 []) kC1 (normalizeNat (S kE1))) kE2 []) kC2
          (normalizeNat (S kE2)))) := by
  have h₁ := normalizeWord_run kE0 kC0 kT0 (by decide) (by decide) (by decide) S hT0
  set S₁ := setTwo S kE0 kC0 [] (normalizeNat (S kE0) ++ S kC0) with hS₁
  have h₂ := normalizeWord_run kE1 kC1 kT0 (by decide) (by decide) (by decide) S₁
    (by simp +decide [S₁, setTwo, hT0])
  set S₂ := setTwo S₁ kE1 kC1 [] (normalizeNat (S₁ kE1) ++ S₁ kC1) with hS₂
  have h₃ := normalizeWord_run kE2 kC2 kT0 (by decide) (by decide) (by decide) S₂
    (by simp +decide [S₂, S₁, setTwo, hT0])
  have e1 : S₁ kE1 = S kE1 := by simp +decide [S₁, setTwo]
  have e2 : S₂ kE2 = S kE2 := by simp +decide [S₂, S₁, setTwo]
  rw [e1] at h₂
  rw [e2] at h₃
  have hfin : setTwo S₂ kE2 kC2 [] (normalizeNat (S kE2) ++ S₂ kC2) =
      update (update (update (update (update (update S kE0 []) kC0 (normalizeNat (S kE0))) kE1 [])
        kC1 (normalizeNat (S kE1))) kE2 []) kC2 (normalizeNat (S kE2)) := by
    funext k
    fin_cases k <;> simp +decide [S₂, S₁, setTwo, hC0, hC1, hC2]
  rw [hfin] at h₃
  refine Works.mono (B := 2 * (S kE0).length + 3 + (2 * (S kE1).length + 3 +
    (2 * (S kE2).length + 3))) ?_ (by omega)
  unfold rowNormalize
  exact bind_some h₁ (bind_some h₂ h₃)

/-- **Checking that the entries differ.** On canonical entries the check returns exactly when
the three decoded numbers are different, without changing any stack.

Source: derived here. -/
theorem rowDistinct_run (S : Store K) (a b c : List Bool) (hC0 : S kC0 = normalizeNat a)
    (hC1 : S kC1 = normalizeNat b) (hC2 : S kC2 = normalizeNat c) (hT1 : S kT1 = [])
    (hT2 : S kT2 = []) :
    Works rowDistinct (3 * (S kC0).length + 3 * (S kC0).length + 3 * (S kC1).length + 12) S
      (if distinct3 (a, b, c) then some ((), S) else none) := by
  have d01 : Distinct4 kC0 kC1 kT1 kT2 := ⟨by decide, by decide, by decide, by decide, by decide,
    by decide⟩
  have d02 : Distinct4 kC0 kC2 kT1 kT2 := ⟨by decide, by decide, by decide, by decide, by decide,
    by decide⟩
  have d12 : Distinct4 kC1 kC2 kT1 kT2 := ⟨by decide, by decide, by decide, by decide, by decide,
    by decide⟩
  have h₁ := equalWord_run kC0 kC1 kT1 kT2 d01 S hT1 hT2
  have h₂ := equalWord_run kC0 kC2 kT1 kT2 d02 S hT1 hT2
  have h₃ := equalWord_run kC1 kC2 kT1 kT2 d12 S hT1 hT2
  simp only [hC0, hC1, normalizeNat_eq_iff] at h₁
  simp only [hC0, hC2, normalizeNat_eq_iff] at h₂
  simp only [hC1, hC2, normalizeNat_eq_iff] at h₃
  have hp := pure_run (Γ := fun _ : K => Bool) () S
  have hf := fail_run (α := Unit) (Γ := fun _ : K => Bool) S
  unfold distinct3
  simp only [bne_iff_ne, ne_eq, Bool.and_eq_true]
  refine Works.mono (B := 3 * (normalizeNat a).length + 3 + (3 * (normalizeNat a).length + 3 +
    (3 * (normalizeNat b).length + 3 + 3))) ?_ (by rw [hC0, hC1]; omega)
  unfold rowDistinct
  by_cases e01 : decodeNat a = decodeNat b
  · rw [decide_eq_true e01] at h₁
    simp only [e01, not_true_eq_false, false_and, ite_false]
    exact (bind_if_true h₁ hf).mono (by omega)
  by_cases e02 : decodeNat a = decodeNat c
  · rw [decide_eq_false e01] at h₁
    rw [decide_eq_true e02] at h₂
    simp only [e02, not_true_eq_false, and_false, false_and, ite_false]
    exact (bind_if_false h₁ (bind_if_true h₂ hf)).mono (by omega)
  by_cases e12 : decodeNat b = decodeNat c
  · rw [decide_eq_false e01] at h₁
    rw [decide_eq_false e02] at h₂
    rw [decide_eq_true e12] at h₃
    simp only [e02, e12, not_false_eq_true, not_true_eq_false, and_false, ite_false]
    exact (bind_if_false h₁ (bind_if_false h₂ (bind_if_true h₃ hf))).mono (by omega)
  · rw [decide_eq_false e01] at h₁
    rw [decide_eq_false e02] at h₂
    rw [decide_eq_false e12] at h₃
    simp only [e01, e02, e12, not_false_eq_true, and_self, ite_true]
    exact (bind_if_false h₁ (bind_if_false h₂ (bind_if_false h₃ hp))).mono (by omega)

/-- **Recording the entries.**

Source: derived here. -/
theorem rowRecord_run (S : Store K) (a b c : List Bool) (hC0 : S kC0 = normalizeNat a)
    (hC1 : S kC1 = normalizeNat b) (hC2 : S kC2 = normalizeNat c) :
    Works rowRecord ((S kC0).length + (S kC1).length + (S kC2).length + 3) S
      (some ((), update (update (update (update S kC0 []) kC1 []) kC2 [])
        kTB (rowFrames (a, b, c) ++ S kTB))) := by
  have h₁ := frame_run kC0 kTB (by decide) S
  set S₁ := setTwo S kC0 kTB [] ((delimit (S kC0)).reverse ++ S kTB) with hS₁
  have h₂ := frame_run kC1 kTB (by decide) S₁
  set S₂ := setTwo S₁ kC1 kTB [] ((delimit (S₁ kC1)).reverse ++ S₁ kTB) with hS₂
  have h₃ := frame_run kC2 kTB (by decide) S₂
  have e1 : S₁ kC1 = S kC1 := by simp +decide [S₁, setTwo]
  have e2 : S₂ kC2 = S kC2 := by simp +decide [S₂, S₁, setTwo]
  rw [e1] at h₂
  rw [e2] at h₃
  have hfin : setTwo S₂ kC2 kTB [] ((delimit (S kC2)).reverse ++ S₂ kTB) =
      update (update (update (update S kC0 []) kC1 []) kC2 []) kTB
        (rowFrames (a, b, c) ++ S kTB) := by
    funext k
    fin_cases k <;> simp +decide [S₂, S₁, setTwo, rowFrames, hC0, hC1, hC2]
  rw [hfin] at h₃
  refine Works.mono (B := (S kC0).length + 1 + ((S kC1).length + 1 + ((S kC2).length + 1))) ?_
    (by omega)
  unfold rowRecord
  exact bind_some h₁ (bind_some h₂ h₃)


theorem rowEntries_lengths {row : List Bool} {e : List Bool × List Bool × List Bool}
    (h : rowEntries row = some e) : e.1.length + e.2.1.length + e.2.2.length ≤ row.length ∧
      row = delimit e.1 ++ delimit e.2.1 ++ delimit e.2.2 := by
  unfold rowEntries at h
  cases h1 : undelimit row with
  | none => simp [h1] at h
  | some p =>
    obtain ⟨a, r1⟩ := p
    cases h2 : undelimit r1 with
    | none => simp [h1, h2] at h
    | some p' =>
      obtain ⟨b, r2⟩ := p'
      cases h3 : undelimit r2 with
      | none => simp [h1, h2, h3] at h
      | some p'' =>
        obtain ⟨c, r3⟩ := p''
        simp only [h1, h2, h3, Option.bind_some] at h
        by_cases hr : r3 = []
        · rw [ite_eq_left hr] at h
          cases h
          subst hr
          have e1 := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h1
          have e2 := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h2
          have e3 := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h3
          subst e1 e2 e3
          refine ⟨?_, by simp⟩
          simp only [List.append_nil, List.length_append, length_delimit]
          omega
        · rw [ite_eq_right hr] at h
          cases h

/-- **A row step accepts exactly a row of three different entries.** On an empty row word the step
stops; otherwise it returns exactly when the first frame is a row of three different entries, after
counting the row and recording its canonical entries.

Source: derived here. -/
theorem rowStep_run (S : Store K) (hS : RowScratch S) :
    Works rowStep (20 * (S kX).length + 60) S
      (if S kX = [] then some (false, S) else
        (undelimit (S kX)).bind fun p => (rowEntries p.1).bind fun e =>
          if distinct3 e then some (true, afterRow S p.2 e) else none) := by
  have h₀ := empty_run kX S
  obtain ⟨hR, hE0, hE1, hE2, hC0, hC1, hC2, hT0, hT1, hT2⟩ := hS
  by_cases hX : S kX = []
  · rw [ite_eq_left hX]
    rw [hX] at h₀
    refine Works.mono (B := 1 + 1) ?_ (by omega)
    unfold rowStep
    exact bind_if_true h₀ (pure_run (Γ := fun _ : K => Bool) false S)
  rw [ite_eq_right hX]
  have hne : (S kX).isEmpty = false := by simpa using hX
  rw [hne] at h₀
  have hs := rowSplit_run S ⟨hR, hE0, hE1, hE2, hC0, hC1, hC2, hT0, hT1, hT2⟩
  cases hu : undelimit (S kX) with
  | none =>
    rw [hu] at hs
    simp only [Option.bind_none] at hs ⊢
    refine Works.mono (B := 1 + (4 * (S kX).length + 12)) ?_ (by omega)
    unfold rowStep
    exact bind_if_false h₀ (bind_none hs)
  | some p =>
    obtain ⟨row, rest⟩ := p
    have hw := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
    have hrow : row.length ≤ (S kX).length := by
      rw [hw, List.length_append, length_delimit]; omega
    rw [hu] at hs
    simp only [Option.bind_some] at hs ⊢
    cases he : rowEntries row with
    | none =>
      rw [he] at hs
      simp only [Option.map_none, Option.bind_none] at hs ⊢
      refine Works.mono (B := 1 + (4 * (S kX).length + 12)) ?_ (by omega)
      unfold rowStep
      exact bind_if_false h₀ (bind_none hs)
    | some e =>
      obtain ⟨a, b, c⟩ := e
      obtain ⟨hlen, -⟩ := rowEntries_lengths he
      have hlen' : a.length + b.length + c.length ≤ row.length := hlen
      rw [he] at hs
      simp only [Option.map_some, Option.bind_some] at hs ⊢
      set S₁ := splitStore S rest (a, b, c) with hS₁
      have hn := rowNormalize_run S₁ (by simp +decide [S₁, splitStore, hC0])
        (by simp +decide [S₁, splitStore, hC1])
        (by simp +decide [S₁, splitStore, hC2])
        (by simp +decide [S₁, splitStore, hT0])
      have e0 : S₁ kE0 = a := by simp +decide [S₁, splitStore]
      have e1 : S₁ kE1 = b := by simp +decide [S₁, splitStore]
      have e2 : S₁ kE2 = c := by simp +decide [S₁, splitStore]
      rw [e0, e1, e2] at hn
      set S₂ := update (update (update (update (update (update S₁ kE0 []) kC0
        (normalizeNat a)) kE1 []) kC1 (normalizeNat b)) kE2 []) kC2 (normalizeNat c) with hS₂
      have hd := rowDistinct_run S₂ a b c (by simp +decide [S₂])
        (by simp +decide [S₂])
        (by simp +decide [S₂])
        (by simp +decide [S₂, S₁, splitStore, hT1])
        (by simp +decide [S₂, S₁, splitStore, hT2])
      have l0 : (S₂ kC0).length ≤ a.length + 1 := by
        simp +decide only [S₂, Function.update_apply]; exact length_normalizeNat_le a
      have l1 : (S₂ kC1).length ≤ b.length + 1 := by
        simp +decide only [S₂, Function.update_apply]; exact length_normalizeNat_le b
      have l2 : (S₂ kC2).length ≤ c.length + 1 := by
        simp +decide only [S₂, Function.update_apply]; exact length_normalizeNat_le c
      by_cases hdist : distinct3 (a, b, c)
      · rw [ite_eq_left hdist] at hd
        rw [ite_eq_left hdist]
        have hr := rowRecord_run S₂ a b c (by simp +decide [S₂])
          (by simp +decide [S₂])
          (by simp +decide [S₂])
        have hfin : update (update (update (update S₂ kC0 []) kC1 []) kC2 []) kTB
            (rowFrames (a, b, c) ++ S₂ kTB) = afterRow S rest (a, b, c) := by
          funext k
          fin_cases k <;> simp +decide [S₂, S₁, splitStore, afterRow, hE0,
            hE1, hE2, hC0, hC1, hC2]
        rw [hfin] at hr
        refine Works.mono (B := 1 + (4 * (S kX).length + 12 + (2 * a.length + 2 * b.length +
          2 * c.length + 9 + (3 * (S₂ kC0).length + 3 * (S₂ kC0).length + 3 * (S₂ kC1).length +
          12 + ((S₂ kC0).length + (S₂ kC1).length + (S₂ kC2).length + 3 + 1))))) ?_ (by omega)
        unfold rowStep
        exact bind_if_false h₀ (bind_some hs (bind_some hn (bind_some hd (bind_some hr
          (pure_run (Γ := fun _ : K => Bool) true _)))))
      · rw [ite_eq_right hdist] at hd
        rw [ite_eq_right hdist]
        refine Works.mono (B := 1 + (4 * (S kX).length + 12 + (2 * a.length + 2 * b.length +
          2 * c.length + 9 + (3 * (S₂ kC0).length + 3 * (S₂ kC0).length + 3 * (S₂ kC1).length +
          12)))) ?_ (by omega)
        unfold rowStep
        exact bind_if_false h₀ (bind_some hs (bind_some hn (bind_none hd)))


/-! ### All rows -/

/-- **The rows of a rows word.** The raw entry triples of the rows, when every frame of the word
is a row of three different entries, with fuel bounding the number of frames.

Source: derived here. -/
def parseRows : ℕ → List Bool → Option (List (List Bool × List Bool × List Bool))
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, w@(_ :: _) => (undelimit w).bind fun p => (rowEntries p.1).bind fun e =>
      if distinct3 e then (parseRows n p.2).map (e :: ·) else none

/-- **The store after the row loop.**

Source: derived here. -/
def rowsStore (S : Store K) (es : List (List Bool × List Bool × List Bool)) : Store K :=
  update (update (update S kX []) kM (List.replicate es.length true ++ S kM)) kTB
    ((es.reverse.map rowFrames).flatten ++ S kTB)

theorem afterRow_scratch {S : Store K} (hS : RowScratch S) (rest : List Bool)
    (e : List Bool × List Bool × List Bool) : RowScratch (afterRow S rest e) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hS
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp +decide [afterRow, *]

theorem replicate_append_cons (n : ℕ) (l : List Bool) :
    List.replicate n true ++ true :: l = true :: (List.replicate n true ++ l) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

theorem rowsStore_afterRow (S : Store K) (rest : List Bool)
    (e : List Bool × List Bool × List Bool) (es : List (List Bool × List Bool × List Bool)) :
    rowsStore (afterRow S rest e) es = rowsStore S (e :: es) := by
  funext k
  fin_cases k <;> simp +decide [rowsStore, afterRow, List.replicate_succ,
    replicate_append_cons]

/-- **The row loop.** From a store with the rows word `w` on `kX` and empty row-loop scratch, the
loop returns exactly when every frame of `w` is a row of three different entries; it then has
counted the rows on `kM` and prepended their canonical entry frames, reversed, to `kTB`.

Source: derived here. -/
theorem rows_run (N : ℕ) : ∀ (n : ℕ) (S : Store K), (S kX).length ≤ n → n ≤ N →
    RowScratch S →
    Works (iterate rowStep) ((n + 1) * (20 * N + 60)) S
      ((parseRows n (S kX)).map fun es => ((), rowsStore S es)) := by
  intro n
  induction n with
  | zero =>
    intro S hl _ hS
    have hX : S kX = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h := rowStep_run S hS
    rw [ite_eq_left hX] at h
    have hst : rowsStore S [] = S := by
      funext k
      fin_cases k <;> simp +decide [rowsStore, hX]
    rw [hX]
    simp only [parseRows, Option.map_some, hst]
    exact (repeat_stop h).mono (by rw [hX] at *; simp)
  | succ n ih =>
    intro S hl hN hS
    have h := rowStep_run S hS
    have hB : 20 * (S kX).length + 60 ≤ 20 * N + 60 := by omega
    by_cases hX : S kX = []
    · rw [ite_eq_left hX] at h
      have hst : rowsStore S [] = S := by
        funext k
        fin_cases k <;> simp +decide [rowsStore, hX]
      rw [hX]
      simp only [parseRows, Option.map_some, hst]
      exact (repeat_stop h).mono (by rw [hX] at hB; nlinarith)
    rw [ite_eq_right hX] at h
    obtain ⟨b, w, hw⟩ : ∃ b w, S kX = b :: w := List.exists_cons_of_ne_nil hX
    rw [hw]
    rw [hw] at h hl
    simp only [parseRows]
    cases hu : undelimit (b :: w) with
    | none =>
      rw [hu] at h
      simp only [Option.bind_none, Option.map_none] at h ⊢
      exact (repeat_fail h).mono (by nlinarith)
    | some p =>
      obtain ⟨row, rest⟩ := p
      have hrw := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
      have hrest : rest.length ≤ n := by
        have := congrArg List.length hrw
        simp only [List.length_append, length_delimit, List.length_cons] at this hl
        omega
      rw [hu] at h
      simp only [Option.bind_some] at h ⊢
      cases he : rowEntries row with
      | none =>
        rw [he] at h
        simp only [Option.bind_none, Option.map_none] at h ⊢
        exact (repeat_fail h).mono (by nlinarith)
      | some e =>
        rw [he] at h
        simp only [Option.bind_some] at h ⊢
        by_cases hd : distinct3 e
        · rw [ite_eq_left hd] at h
          rw [ite_eq_left hd]
          have hS' := afterRow_scratch hS rest e
          have hX' : (afterRow S rest e) kX = rest := by
            simp +decide [afterRow]
          have ih' := ih (afterRow S rest e) (by rw [hX']; exact hrest) (by omega) hS'
          rw [hX'] at ih'
          have hstep := h.mono (show 20 * (b :: w).length + 60 ≤ 20 * N + 60 by
            simp only [List.length_cons] at hl ⊢; omega)
          have := repeat_more hstep ih'
          cases hp : parseRows n rest with
          | none =>
            rw [hp] at this
            simpa only [Option.map_none] using this.mono (by nlinarith)
          | some es =>
            rw [hp] at this
            simp only [Option.map_some, rowsStore_afterRow] at this ⊢
            exact this.mono (by nlinarith)
        · rw [ite_eq_right hd] at h
          rw [ite_eq_right hd]
          simp only [Option.map_none]
          exact (repeat_fail h).mono (by nlinarith)


/-! ### The rows the loop accepts -/

/-- **The decoded row of three raw entries.**

Source: derived here. -/
def toRow (e : List Bool × List Bool × List Bool) : List ℕ :=
  [decodeNat e.1, decodeNat e.2.1, decodeNat e.2.2]

theorem bitDecode_nat (w : List Bool) : bitDecode (α := ℕ) w = some (decodeNat w) := rfl

theorem decode_listNat_nil : bitDecode (α := List ℕ) [] = some [] := rfl

theorem decode_listNat_ne_nil {w : List Bool} {l : List ℕ} (hw : w ≠ [])
    (h : bitDecode (α := List ℕ) w = some l) : l ≠ [] := by
  cases hu : undelimit w with
  | none => rw [decode_list_none_of_undelimit_none hw hu] at h; cases h
  | some p =>
    obtain ⟨a, r⟩ := p
    rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu, decode_list_delimit,
      bitDecode_nat] at h
    simp only [Option.bind_some] at h
    cases hr : bitDecode (α := List ℕ) r with
    | none => rw [hr] at h; cases h
    | some l' => rw [hr] at h; cases h; simp

/-- **A row the split rejects is not a row of three entries.** If the row payload is not
exactly three frames, it either fails to decode or decodes to a list of another length.

Source: derived here. -/
theorem rowEntries_none {row : List Bool} (h : rowEntries row = none) {r : List ℕ}
    (hr : bitDecode (α := List ℕ) row = some r) : r.length ≠ 3 := by
  unfold rowEntries at h
  cases h1 : undelimit row with
  | none =>
    by_cases h0 : row = []
    · subst h0; rw [decode_listNat_nil] at hr; cases hr; simp
    · rw [decode_list_none_of_undelimit_none h0 h1] at hr; cases hr
  | some p =>
    obtain ⟨a, r1⟩ := p
    rw [h1, Option.bind_some] at h
    rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h1, decode_list_delimit,
      bitDecode_nat, Option.bind_some] at hr
    cases h2 : undelimit r1 with
    | none =>
      by_cases h0 : r1 = []
      · subst h0; rw [decode_listNat_nil] at hr; cases hr; simp
      · rw [decode_list_none_of_undelimit_none h0 h2] at hr; cases hr
    | some p' =>
      obtain ⟨b, r2⟩ := p'
      rw [h2, Option.bind_some] at h
      rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h2, decode_list_delimit,
        bitDecode_nat, Option.bind_some] at hr
      cases h3 : undelimit r2 with
      | none =>
        by_cases h0 : r2 = []
        · subst h0; rw [decode_listNat_nil] at hr; cases hr; simp
        · rw [decode_list_none_of_undelimit_none h0 h3] at hr; cases hr
      | some p'' =>
        obtain ⟨c, r3⟩ := p''
        rw [h3, Option.bind_some] at h
        have hr3 : r3 ≠ [] := by
          intro h0; rw [ite_eq_left h0] at h; cases h
        rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h3, decode_list_delimit,
          bitDecode_nat, Option.bind_some] at hr
        cases h4 : bitDecode (α := List ℕ) r3 with
        | none => rw [h4] at hr; cases hr
        | some l =>
          rw [h4] at hr
          simp only [Option.map_some, Option.some.injEq] at hr
          subst hr
          have := decode_listNat_ne_nil hr3 h4
          cases l with
          | nil => exact absurd rfl this
          | cons _ _ => simp

theorem rowEntries_some {row : List Bool} {e : List Bool × List Bool × List Bool}
    (h : rowEntries row = some e) : bitDecode (α := List ℕ) row = some (toRow e) := by
  obtain ⟨-, hrow⟩ := rowEntries_lengths h
  rw [hrow, List.append_assoc, decode_list_delimit, decode_list_delimit, bitDecode_nat,
    bitDecode_nat, Option.bind_some, Option.bind_some]
  have : bitDecode (α := List ℕ) (delimit e.2.2) = some [decodeNat e.2.2] := by
    have := decode_list_delimit (α := ℕ) e.2.2 []
    simpa [decode_listNat_nil, bitDecode_nat] using this
  rw [this]
  rfl

theorem distinct3_iff (e : List Bool × List Bool × List Bool) :
    distinct3 e = true ↔ (toRow e).Nodup := by
  simp [distinct3, toRow, List.nodup_cons]

/-- **The loop accepts exactly the rows words of three-entry rows.** When the loop returns, the
word decodes to the rows of the returned entries, each of three different numbers; when it
fails, the word either fails to decode or has a row that is not three different numbers.

Source: derived here. -/
theorem parseRows_spec : ∀ (n : ℕ) (w : List Bool), w.length ≤ n →
    (∀ es, parseRows n w = some es → bitDecode (α := List (List ℕ)) w = some (es.map toRow) ∧
      ∀ e ∈ es, distinct3 e = true) ∧
    (parseRows n w = none → ∀ rows, bitDecode (α := List (List ℕ)) w = some rows →
      ∃ r ∈ rows, ¬(r.length = 3 ∧ r.Nodup)) := by
  intro n
  induction n with
  | zero =>
    intro w hw
    have h0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0
    refine ⟨fun es h => ?_, fun h => ?_⟩
    · simp only [parseRows, Option.some.injEq] at h
      subst h
      exact ⟨rfl, by simp⟩
    · simp [parseRows] at h
  | succ n ih =>
    intro w hw
    cases w with
    | nil =>
      refine ⟨fun es h => ?_, fun h => ?_⟩
      · simp only [parseRows, Option.some.injEq] at h
        subst h
        exact ⟨rfl, by simp⟩
      · simp [parseRows] at h
    | cons b w' =>
      simp only [parseRows]
      cases hu : undelimit (b :: w') with
      | none =>
        have hd := decode_list_none_of_undelimit_none (α := List ℕ) (List.cons_ne_nil b w') hu
        refine ⟨fun es h => by simp at h, fun _ rows hr => by rw [hd] at hr; cases hr⟩
      | some p =>
        obtain ⟨row, rest⟩ := p
        have hw' := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
        have hrest : rest.length ≤ n := by
          have := congrArg List.length hw'
          simp only [List.length_append, length_delimit, List.length_cons] at this hw
          omega
        have hdec : bitDecode (α := List (List ℕ)) (b :: w') =
            (bitDecode (α := List ℕ) row).bind fun r =>
              (bitDecode (α := List (List ℕ)) rest).map (r :: ·) := by
          rw [hw', decode_list_delimit]
        simp only [Option.bind_some]
        cases he : rowEntries row with
        | none =>
          refine ⟨fun es h => by simp at h, fun _ rows hr => ?_⟩
          rw [hdec] at hr
          cases hrow : bitDecode (α := List ℕ) row with
          | none => rw [hrow] at hr; cases hr
          | some r =>
            rw [hrow, Option.bind_some] at hr
            cases hrs : bitDecode (α := List (List ℕ)) rest with
            | none => rw [hrs] at hr; cases hr
            | some rows' =>
              rw [hrs] at hr
              simp only [Option.map_some, Option.some.injEq] at hr
              subst hr
              exact ⟨r, by simp, fun h => rowEntries_none he hrow h.1⟩
        | some e =>
          simp only [Option.bind_some]
          have hrow := rowEntries_some he
          rw [hrow, Option.bind_some] at hdec
          by_cases hd : distinct3 e = true
          · rw [ite_eq_left hd]
            obtain ⟨ih1, ih2⟩ := ih rest hrest
            refine ⟨fun es h => ?_, fun h rows hr => ?_⟩
            · cases hp : parseRows n rest with
              | none => rw [hp] at h; cases h
              | some es' =>
                rw [hp] at h
                simp only [Option.map_some, Option.some.injEq] at h
                subst h
                obtain ⟨hr1, hr2⟩ := ih1 es' hp
                refine ⟨by rw [hdec, hr1]; rfl, ?_⟩
                intro e' he'
                rcases List.mem_cons.mp he' with rfl | he'
                · exact hd
                · exact hr2 e' he'
            · cases hp : parseRows n rest with
              | some es' => rw [hp] at h; cases h
              | none =>
                rw [hdec] at hr
                cases hrs : bitDecode (α := List (List ℕ)) rest with
                | none => rw [hrs] at hr; cases hr
                | some rows' =>
                  rw [hrs] at hr
                  simp only [Option.map_some, Option.some.injEq] at hr
                  subst hr
                  obtain ⟨r, hr, hbad⟩ := ih2 hp rows' hrs
                  exact ⟨r, List.mem_cons_of_mem _ hr, hbad⟩
          · rw [ite_eq_right hd]
            refine ⟨fun es h => by simp at h, fun _ rows hr => ?_⟩
            rw [hdec] at hr
            cases hrs : bitDecode (α := List (List ℕ)) rest with
            | none => rw [hrs] at hr; cases hr
            | some rows' =>
              rw [hrs] at hr
              simp only [Option.map_some, Option.some.injEq] at hr
              subst hr
              exact ⟨toRow e, by simp, fun h => hd ((distinct3_iff e).mpr h.2)⟩


/-! ### Checking the entries against `3q` -/

/-- **One step of the bound check.** On an empty table copy, stop; otherwise read the first
canonical entry frame and continue exactly when the entry is below the binary number on `kNB`.

Source: derived here. -/
noncomputable def boundStep : Program K Bool :=
  bind (empty kTC) fun e => if e then pure false else
  bind (splitFrame kTC kE0 kT0) fun _ =>
  bind (copy kNB kT1 kT0) fun _ =>
  bind (orderBits kE0 kT1) fun o => if o = .lt then pure true else fail

/-- **The bound check's working stacks are empty.**

Source: derived here. -/
def BoundScratch (S : Store K) : Prop := S kE0 = [] ∧ S kT0 = [] ∧ S kT1 = []

/-- **Frames of a list of numbers**, the canonical code of the list.

Source: derived here. -/
def natFrames (l : List ℕ) : List Bool := l.flatMap fun e => delimit (encodeNat e)

theorem natFrames_cons (e : ℕ) (l : List ℕ) :
    natFrames (e :: l) = delimit (encodeNat e) ++ natFrames l := by
  simp [natFrames]

theorem boundStep_run (S : Store K) (n3 : ℕ) (hNB : S kNB = encodeNat n3) (hS : BoundScratch S)
    (l : List ℕ) (hTC : S kTC = natFrames l) :
    Works boundStep (3 * (S kTC).length + 3 * (S kNB).length + 10) S
      (match l with
        | [] => some (false, S)
        | e :: l' => if e < n3 then some (true, update S kTC (natFrames l')) else none) := by
  obtain ⟨hE0, hT0, hT1⟩ := hS
  have h₀ := empty_run kTC S
  cases l with
  | nil =>
    have hn : S kTC = [] := by rw [hTC]; rfl
    rw [hn] at h₀
    simp only
    refine Works.mono (B := 1 + 1) ?_ (by omega)
    unfold boundStep
    exact bind_if_true h₀ (pure_run (Γ := fun _ : K => Bool) false S)
  | cons e l' =>
    have hTC' : S kTC = delimit (encodeNat e) ++ natFrames l' := by rw [hTC, natFrames_cons]
    have hne : (S kTC).isEmpty = false := by rw [hTC']; cases encodeNat e <;> rfl
    rw [hne] at h₀
    have h₁ := splitFrame_run kTC kE0 kT0 (by decide) (by decide) (by decide) S hT0
    rw [hTC', undelimit_delimit] at h₁
    simp only [Option.map_some] at h₁
    set S₁ := setTwo S kTC kE0 (natFrames l') (encodeNat e ++ S kE0) with hS₁
    have h₂ := copy_run kNB kT1 kT0 (by decide) (by decide) (by decide) S₁
      (by simp +decide [S₁, setTwo, hT0])
    set S₂ := update S₁ kT1 (S₁ kNB ++ S₁ kT1) with hS₂
    have h₃ := orderBits_run kE0 kT1 (by decide) S₂
    have e0 : S₂ kE0 = encodeNat e := by simp +decide [S₂, S₁, setTwo, hE0]
    have e1 : S₂ kT1 = encodeNat n3 := by
      simp +decide [S₂, S₁, setTwo, hT1, hNB]
    rw [e0, e1, MetaMathlibExt.TM2Recursive.bitsVal_encodeNat,
      MetaMathlibExt.TM2Recursive.bitsVal_encodeNat] at h₃
    have hlen1 : (S₁ kNB).length = (S kNB).length := by
      simp +decide [S₁, setTwo]
    have hfin : setTwo S₂ kE0 kT1 [] [] = update S kTC (natFrames l') := by
      funext k
      fin_cases k <;> simp +decide [S₂, S₁, setTwo, hE0, hT1]
    rw [hfin] at h₃
    simp only
    have hlen : (S kTC).length = 2 * (encodeNat e).length + 1 + (natFrames l').length := by
      rw [hTC', List.length_append, length_delimit]
    by_cases hlt : e < n3
    · rw [ite_eq_left hlt]
      have hc : compare e n3 = .lt := compare_lt_iff_lt.mpr hlt
      rw [hc] at h₃
      refine Works.mono (B := 1 + ((delimit (encodeNat e) ++ natFrames l').length + 2 +
        (2 * (S₁ kNB).length + 2 + ((encodeNat e).length + (encodeNat n3).length + 1 + 1)))) ?_
        (by rw [hlen1, ← hNB, ← hTC']; omega)
      have hp := pure_run (Γ := fun _ : K => Bool) true (update S kTC (natFrames l'))
      have hq : Works (if (Ordering.lt : Ordering) = .lt then (pure true : Program K Bool)
          else fail) 1 (update S kTC (natFrames l'))
            (some (true, update S kTC (natFrames l'))) := by
        simpa using hp
      unfold boundStep
      exact bind_if_false h₀ (bind_some h₁ (bind_some h₂ (bind_some (q := fun o =>
        if o = .lt then (pure true : Program K Bool) else fail) h₃ hq)))
    · rw [ite_eq_right hlt]
      have hc : compare e n3 ≠ .lt := fun h => hlt (compare_lt_iff_lt.mp h)
      refine Works.mono (B := 1 + ((delimit (encodeNat e) ++ natFrames l').length + 2 +
        (2 * (S₁ kNB).length + 2 + ((encodeNat e).length + (encodeNat n3).length + 1 + 1)))) ?_
        (by rw [hlen1, ← hNB, ← hTC']; omega)
      have hf := fail_run (α := Bool) (Γ := fun _ : K => Bool) (update S kTC (natFrames l'))
      have hq : Works (if compare e n3 = .lt then (pure true : Program K Bool) else fail) 1
          (update S kTC (natFrames l')) none := by
        rw [ite_eq_right hc]; exact hf
      unfold boundStep
      exact bind_if_false h₀ (bind_some h₁ (bind_some h₂ (bind_some (q := fun o =>
        if o = .lt then (pure true : Program K Bool) else fail) h₃ hq)))

/-- **The bound check.** On a copy of the canonical entry table, the loop returns exactly when
every entry is below `n3`, emptying the copy.

Source: derived here. -/
theorem bounds_run (n3 B : ℕ) : ∀ (l : List ℕ) (S : Store K), S kNB = encodeNat n3 →
    BoundScratch S → S kTC = natFrames l → 3 * (natFrames l).length + 3 * (S kNB).length + 10 ≤ B →
    Works (iterate boundStep) ((l.length + 1) * B) S
      (if ∀ e ∈ l, e < n3 then some ((), update S kTC []) else none) := by
  intro l
  induction l with
  | nil =>
    intro S hNB hS hTC hB
    have h := boundStep_run S n3 hNB hS [] hTC
    simp only at h
    have hst : update S kTC [] = S := by
      have : S kTC = [] := by rw [hTC]; rfl
      rw [← this]; exact update_eq_self kTC S
    simp only [List.not_mem_nil, false_imp_iff, forall_const, ite_true, hst]
    exact (repeat_stop h).mono (by rw [hTC]; simp only [List.length_nil]; omega)
  | cons e l ih =>
    intro S hNB hS hTC hB
    have h := boundStep_run S n3 hNB hS (e :: l) hTC
    simp only at h
    have hB' : 3 * (S kTC).length + 3 * (S kNB).length + 10 ≤ B := by rw [hTC]; exact hB
    by_cases hlt : e < n3
    · rw [ite_eq_left hlt] at h
      set S' := update S kTC (natFrames l) with hS'
      obtain ⟨hE0, hT0, hT1⟩ := hS
      have hlen : (natFrames l).length ≤ (natFrames (e :: l)).length := by
        rw [natFrames_cons, List.length_append]; omega
      have ih' := ih S' (by simp +decide [S', hNB])
        ⟨by simp +decide [S', hE0],
          by simp +decide [S', hT0],
          by simp +decide [S', hT1]⟩
        (by simp [S']) (by
          have : S' kNB = S kNB := by simp +decide [S']
          rw [this]; omega)
      have hupd : update S' kTC [] = update S kTC [] := by simp [S']
      rw [hupd] at ih'
      have := repeat_more (h.mono hB') ih'
      by_cases hall : ∀ e' ∈ l, e' < n3
      · rw [ite_eq_left hall] at this
        rw [ite_eq_left (by
          intro e' he'
          rcases List.mem_cons.mp he' with rfl | he'
          · exact hlt
          · exact hall e' he')]
        exact this.mono (by simp only [List.length_cons]; nlinarith)
      · rw [ite_eq_right hall] at this
        rw [ite_eq_right (fun h' => hall fun e' he' => h' e' (List.mem_cons_of_mem _ he'))]
        exact this.mono (by simp only [List.length_cons]; nlinarith)
    · rw [ite_eq_right hlt] at h
      rw [ite_eq_right (fun h' => hlt (h' e (List.mem_cons_self ..)))]
      exact (repeat_fail h).mono (by simp only [List.length_cons]; nlinarith)


/-! ### Facts for reading the whole input -/

theorem decode_pair_some {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x p r : List Bool} (h : undelimit x = some (p, r)) :
    bitDecode (α := α × β) x = (bitDecode (α := α) p).bind fun a =>
      (bitDecode (α := β) r).map fun b => (a, b) := by
  change (match undelimit x with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  simp only [h]
  cases hp : bitDecode (α := α) p <;> cases hr : bitDecode (α := β) r <;> simp []

theorem decode_pair_none {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x : List Bool} (h : undelimit x = none) : bitDecode (α := α × β) x = none := by
  change (match undelimit x with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [h]

theorem decode_instance_some {x qb rest : List Bool} (h : undelimit x = some (qb, rest)) :
    bitDecode (α := ExactCoverBy3Sets.ExactCoverBy3SetsInstance) x =
      (bitDecode (α := List (List ℕ)) rest).map fun rows => (decodeNat qb, rows) := by
  rw [decode_pair_some (α := ℕ) (β := List (List ℕ)) h, bitDecode_nat, Option.bind_some]

theorem decode_instance_none {x : List Bool} (h : undelimit x = none) :
    bitDecode (α := ExactCoverBy3Sets.ExactCoverBy3SetsInstance) x = none :=
  decode_pair_none (α := ℕ) (β := List (List ℕ)) h

theorem rowFrames_reverse (e : List Bool × List Bool × List Bool) :
    (rowFrames e).reverse = natFrames (toRow e) := by
  simp [rowFrames, natFrames, toRow, normalizeNat_eq_encode_decode]

theorem table_eq (es : List (List Bool × List Bool × List Bool)) :
    ((es.reverse.map rowFrames).flatten).reverse = natFrames (es.map toRow).flatten := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.reverse_append, ih,
      rowFrames_reverse]
    simp [natFrames]

theorem table_eq' (es : List (List Bool × List Bool × List Bool)) :
    ((es.map rowFrames).reverse.flatten).reverse = natFrames (es.map toRow).flatten := by
  rw [← List.map_reverse]; exact table_eq es

theorem natFrames_toRow_length (e : List Bool × List Bool × List Bool) :
    (natFrames (toRow e)).length ≤
      (delimit e.1).length + (delimit e.2.1).length + (delimit e.2.2).length + 6 := by
  have h1 := length_normalizeNat_le e.1
  have h2 := length_normalizeNat_le e.2.1
  have h3 := length_normalizeNat_le e.2.2
  simp only [natFrames, toRow, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, length_delimit, ← normalizeNat_eq_encode_decode]
  omega

/-- **Sizes after the row loop.** The rows are at most as many as the bits of the rows word, and
the canonical table is at most twice as long as the word.

Source: derived here. -/
theorem parseRows_sizes : ∀ (n : ℕ) (w : List Bool) (es : List (List Bool × List Bool × List Bool)),
    parseRows n w = some es →
    es.length ≤ w.length ∧ (natFrames (es.map toRow).flatten).length ≤ 2 * w.length := by
  intro n
  induction n with
  | zero =>
    intro w es h
    cases w with
    | nil => simp only [parseRows, Option.some.injEq] at h; subst h; simp [natFrames]
    | cons _ _ => simp [parseRows] at h
  | succ n ih =>
    intro w es h
    cases w with
    | nil => simp only [parseRows, Option.some.injEq] at h; subst h; simp [natFrames]
    | cons b w' =>
      simp only [parseRows] at h
      cases hu : undelimit (b :: w') with
      | none => rw [hu] at h; cases h
      | some p =>
        obtain ⟨row, rest⟩ := p
        rw [hu, Option.bind_some] at h
        cases he : rowEntries row with
        | none => rw [he] at h; cases h
        | some e =>
          rw [he, Option.bind_some] at h
          by_cases hd : distinct3 e = true
          · rw [ite_eq_left hd] at h
            cases hp : parseRows n rest with
            | none => rw [hp] at h; cases h
            | some es' =>
              rw [hp] at h
              simp only [Option.map_some, Option.some.injEq] at h
              subst h
              obtain ⟨ih1, ih2⟩ := ih rest es' hp
              have hw := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
              obtain ⟨-, hrow⟩ := rowEntries_lengths he
              have hlw : (b :: w').length = 2 * row.length + 1 + rest.length := by
                rw [hw, List.length_append, length_delimit]
              have hlr : row.length = (delimit e.1).length + (delimit e.2.1).length +
                  (delimit e.2.2).length := by
                rw [hrow, List.length_append, List.length_append]
              have hd1 := length_delimit e.1
              have hd2 := length_delimit e.2.1
              have hd3 := length_delimit e.2.2
              have ht := natFrames_toRow_length e
              have hsplit : natFrames (List.map toRow (e :: es')).flatten =
                  natFrames (toRow e) ++ natFrames (List.map toRow es').flatten := by
                simp [natFrames]
              simp only [List.length_cons] at hlw ⊢
              refine ⟨by omega, ?_⟩
              rw [hsplit, List.length_append]
              omega
          · rw [ite_eq_right hd] at h; cases h

theorem markerRowCheck_rows (q : ℕ) (es : List (List Bool × List Bool × List Bool))
    (hd : ∀ e ∈ es, distinct3 e = true) :
    markerRowCheck (q, es.map toRow) = true ↔ ∀ e ∈ (es.map toRow).flatten, e < 3 * q := by
  simp only [markerRowCheck, List.all_eq_true, List.mem_map, Bool.and_eq_true, decide_eq_true_eq,
    List.mem_flatten, forall_exists_index, and_imp]
  constructor
  · rintro h e r e' he' rfl her
    exact (h _ e' he' rfl).2 e her
  · rintro h r e' he' rfl
    refine ⟨⟨by simp [toRow], (distinct3_iff e').mp (hd e' he')⟩, fun x hx => h x _ e' he' rfl hx⟩


/-! ### Reading the whole input -/

/-- **The stacks of the physical cap**: the canonical `q`, the unary `q` produced, the unary row
count used as fuel, and four scratch stacks.

Source: derived here. -/
def capStacks : Fin 7 ↪ K := ⟨![kQC, kU, kM, kT1, kT2, kT3, kT4], by decide⟩

/-- **Reading the rows.** Split off the frame of `q`, run the row loop, put the entry table in
reading order and normalize `q`.

Source: derived here. -/
noncomputable def readRows : Program K Unit :=
  bind (splitFrame kX kQR kT0) fun _ =>
  bind (iterate rowStep) fun _ =>
  bind (move kTB kT) fun _ =>
  normalizeWord kQR kQC kT0 (by decide) (by decide) (by decide)

/-- **The physical cap.** Convert the canonical `q` to unary with the unary row count as fuel,
failing exactly when `q` exceeds the number of rows; then form `3q` in unary and in binary.

Source: derived here. -/
noncomputable def readCap : Program K Unit :=
  bind (indexedUnaryCopy capStacks) fun _ =>
  bind (copy kU kN3 kT0) fun _ =>
  bind (copy kU kN3 kT0) fun _ =>
  bind (copy kU kN3 kT0) fun _ =>
  bind (copy kN3 kT5 kT0) fun _ =>
  countIntoBinary kT5 kNB kT0

/-- **The entry bound.** Check every entry of the table against `3q` and return whether `q` is
zero.

Source: derived here. -/
noncomputable def readBound : Program K Bool :=
  bind (copy kT kTC kT0) fun _ =>
  bind (iterate boundStep) fun _ =>
  empty kQC

/-- **Reading the exact-cover word.** The rows, the physical cap and the entry bound in turn.

Source: derived here. -/
noncomputable def readInput : Program K Bool :=
  bind readRows fun _ => bind readCap fun _ => readBound

/-- **The initial store**: the input word on `kX`, every other stack empty.

Source: derived here. -/
def inputInit (x : List Bool) : Store K := update (fun _ => []) kX x

/-- **The store after reading an accepted input** `(q, rows)`: the unary row count, the canonical
entry table, the canonical `q`, the unary `q` and `3q`, and the binary `3q`; every other stack
empty.

Source: derived here. -/
def inputStore (q : ℕ) (rows : List (List ℕ)) : Store K :=
  update (update (update (update (update (update (fun _ => []) kM
    (List.replicate rows.length true)) kT (natFrames rows.flatten)) kQC (encodeNat q)) kU
    (List.replicate q true)) kN3 (List.replicate (3 * q) true)) kNB (encodeNat (3 * q))

theorem encodeNat_isEmpty (q : ℕ) : (encodeNat q).isEmpty = decide (q = 0) := by
  cases q with
  | zero => rfl
  | succ q =>
    rw [MetaMathlibExt.TM2Recursive.encodeNat_eq_cons (Nat.succ_ne_zero q)]
    simp

theorem length_encodeNat_le (q : ℕ) : (encodeNat q).length ≤ q := by
  rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
  exact Nat.size_le.2 Nat.lt_two_pow_self


/-- **The store after reading the rows**: the unary row count, the canonical entry table and the
canonical `q`; every other stack empty.

Source: derived here. -/
def rowsDone (q : ℕ) (rows : List (List ℕ)) : Store K :=
  update (update (update (fun _ => []) kM (List.replicate rows.length true)) kT
    (natFrames rows.flatten)) kQC (encodeNat q)

/-- **The row reader returns exactly on a `q` frame followed by accepted rows.** From the initial
store, `readRows` returns exactly when the input splits into a frame `qb` and a rows word that the
row loop accepts.

Source: derived here. -/
theorem readRows_run (x : List Bool) :
    Works readRows ((x.length + 1) * (20 * x.length + 60) + 5 * x.length + 10) (inputInit x)
      (match undelimit x with
        | none => none
        | some (qb, rest) => (parseRows rest.length rest).map fun es =>
            ((), rowsDone (decodeNat qb) (es.map toRow))) := by
  set S₀ := inputInit x with hS₀
  have z : ∀ k, k ≠ kX → S₀ k = [] := fun k hk => by simp [S₀, inputInit, hk]
  have h₁ := splitFrame_run kX kQR kT0 (by decide) (by decide) (by decide) S₀ (z _ (by decide))
  have hx : S₀ kX = x := by simp [S₀, inputInit]
  rw [hx] at h₁
  cases hu : undelimit x with
  | none =>
    rw [hu] at h₁
    refine Works.mono (B := x.length + 2) ?_ (by nlinarith)
    unfold readRows
    exact bind_none h₁
  | some p =>
    obtain ⟨qb, rest⟩ := p
    have hw := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
    have hlx : 2 * qb.length + 1 + rest.length = x.length := by
      rw [hw, List.length_append, length_delimit]
    rw [hu] at h₁
    simp only [Option.map_some] at h₁ ⊢
    set S₁ := setTwo S₀ kX kQR rest (qb ++ S₀ kQR) with hS₁
    have hS1 : RowScratch S₁ := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp +decide [S₁, setTwo, z]
    have h1X : S₁ kX = rest := by simp +decide [S₁, setTwo]
    have h₂ := rows_run x.length rest.length S₁ (by rw [h1X]) (by omega) hS1
    rw [h1X] at h₂
    cases hp : parseRows rest.length rest with
    | none =>
      rw [hp] at h₂
      simp only [Option.map_none] at h₂ ⊢
      refine Works.mono (B := x.length + 2 + (rest.length + 1) * (20 * x.length + 60)) ?_
        (by nlinarith)
      unfold readRows
      exact bind_some h₁ (bind_none h₂)
    | some es =>
      rw [hp] at h₂
      simp only [Option.map_some] at h₂ ⊢
      obtain ⟨hm, htab⟩ := parseRows_sizes _ _ _ hp
      set S₂ := rowsStore S₁ es with hS₂
      have h₃ := move_run kTB kT (by decide) S₂
      set S₃ := setTwo S₂ kTB kT [] ((S₂ kTB).reverse ++ S₂ kT) with hS₃
      have h3T : S₃ kT0 = [] := by
        simp +decide [S₃, S₂, S₁, rowsStore, setTwo, z]
      have h₄ := normalizeWord_run kQR kQC kT0 (by decide) (by decide) (by decide) S₃ h3T
      have hQR : S₃ kQR = qb := by
        simp +decide [S₃, S₂, S₁, rowsStore, setTwo, z]
      have hTB : S₂ kTB = (es.reverse.map rowFrames).flatten := by
        simp +decide [S₂, S₁, rowsStore, setTwo, z]
      rw [hQR] at h₄
      have hfin : setTwo S₃ kQR kQC [] (normalizeNat qb ++ S₃ kQC) =
          rowsDone (decodeNat qb) (es.map toRow) := by
        funext k
        fin_cases k <;> simp +decide [S₃, S₂, S₁, rowsStore, rowsDone, setTwo,
          z, table_eq', normalizeNat_eq_encode_decode]
      rw [hfin] at h₄
      have hlTB : (S₂ kTB).length ≤ 2 * x.length := by
        rw [hTB]
        have := congrArg List.length (table_eq es)
        rw [List.length_reverse] at this
        omega
      refine Works.mono (B := x.length + 2 + ((rest.length + 1) * (20 * x.length + 60) +
        ((S₂ kTB).length + 1 + (2 * qb.length + 3)))) ?_ (by nlinarith)
      unfold readRows
      exact bind_some h₁ (bind_some h₂ (bind_some h₃ h₄))


theorem replicate_three (q : ℕ) :
    List.replicate q true ++ (List.replicate q true ++ List.replicate q true) =
      List.replicate (3 * q) true := by
  simp only [List.replicate_append_replicate]
  congr 1; omega

/-- **The physical cap fails exactly when `q` exceeds the row count.** After the rows are read,
`readCap` returns exactly when `q` is at most the number of rows, with `q` and `3q` in unary and
`3q` in binary. Its bound depends only on the lengths of the row count and of the canonical `q`,
never on the value of `q`.

Source: derived here. -/
theorem readCap_run (q n : ℕ) (rows : List (List ℕ)) (hm : rows.length ≤ n)
    (hq : (encodeNat q).length ≤ n + 1) :
    Works readCap ((n + 1) * (3 * (n + 1) + 2 * n + 8) + 3 * n + (n + 1) + 4 + 3 * (2 * n + 2) +
      (6 * n + 2) + (3 * n + 1) * (6 * n + 4)) (rowsDone q rows)
      (if q ≤ rows.length then some ((), inputStore q rows) else none) := by
  set S₀ := rowsDone q rows with hS₀
  have h₁ := indexedUnaryCopy_run capStacks S₀ q
    (by simp +decide [capStacks, S₀, rowsDone])
    (by simp +decide [capStacks, S₀, rowsDone])
    (by simp +decide [capStacks, S₀, rowsDone])
    (by simp +decide [capStacks, S₀, rowsDone])
    (by simp +decide [capStacks, S₀, rowsDone])
  have hL : (S₀ (capStacks 2)).length = rows.length := by
    simp +decide [capStacks, S₀, rowsDone]
  have hN : (S₀ (capStacks 0)).length = (encodeNat q).length := by
    simp +decide [capStacks, S₀, rowsDone]
  simp only [hL, hN] at h₁
  by_cases hqm : q ≤ rows.length
  · rw [ite_eq_left hqm] at h₁
    rw [ite_eq_left hqm]
    have hk1 : capStacks 1 = kU := rfl
    rw [hk1] at h₁
    set S₁ := update S₀ kU (List.replicate q true ++ S₀ kU) with hS₁
    have h₂ := copy_run kU kN3 kT0 (by decide) (by decide) (by decide) S₁
      (by simp +decide [S₁, S₀, rowsDone])
    set S₂ := update S₁ kN3 (S₁ kU ++ S₁ kN3) with hS₂
    have h₃ := copy_run kU kN3 kT0 (by decide) (by decide) (by decide) S₂
      (by simp +decide [S₂, S₁, S₀, rowsDone])
    set S₃ := update S₂ kN3 (S₂ kU ++ S₂ kN3) with hS₃
    have h₄ := copy_run kU kN3 kT0 (by decide) (by decide) (by decide) S₃
      (by simp +decide [S₃, S₂, S₁, S₀, rowsDone])
    set S₄ := update S₃ kN3 (S₃ kU ++ S₃ kN3) with hS₄
    have h₅ := copy_run kN3 kT5 kT0 (by decide) (by decide) (by decide) S₄
      (by simp +decide [S₄, S₃, S₂, S₁, S₀, rowsDone])
    set S₅ := update S₄ kT5 (S₄ kN3 ++ S₄ kT5) with hS₅
    have h₆ := countIntoBinary_run kT5 kNB kT0 (by decide) (by decide) (by decide) S₅ 0
      (by simp +decide [S₅, S₄, S₃, S₂, S₁, S₀, rowsDone])
      (by simp +decide [S₅, S₄, S₃, S₂, S₁, S₀, rowsDone])
    have hU : S₁ kU = List.replicate q true := by
      simp +decide [S₁, S₀, rowsDone]
    have hU2 : S₂ kU = List.replicate q true := by
      simp +decide [S₂, S₁, S₀, rowsDone]
    have hU3 : S₃ kU = List.replicate q true := by
      simp +decide [S₃, S₂, S₁, S₀, rowsDone]
    have hN3 : S₄ kN3 = List.replicate (3 * q) true := by
      simp +decide [S₄, S₃, S₂, S₁, S₀, rowsDone,
        List.replicate_append_replicate]
      omega
    have hT5 : S₅ kT5 = List.replicate (3 * q) true := by
      simp +decide [S₅, S₄, S₃, S₂, S₁, S₀, rowsDone,
        List.replicate_append_replicate]
      omega
    have hNB : S₅ kNB = [] := by simp +decide [S₅, S₄, S₃, S₂, S₁, S₀, rowsDone,
      ]
    rw [hT5, hNB, List.length_replicate] at h₆
    have hfin : setTwo S₅ kT5 kNB [] (encodeNat (0 + 3 * q)) = inputStore q rows := by
      funext k
      fin_cases k <;> simp +decide [S₅, S₄, S₃, S₂, S₁, S₀, rowsDone, inputStore, setTwo,
        List.replicate_append_replicate]
      omega
    rw [hfin] at h₆
    have hlq : (encodeNat q).length ≤ n + 1 := hq
    refine Works.mono (B := (rows.length + 1) * (3 * (encodeNat q).length + 2 * rows.length + 8) +
      3 * rows.length + (encodeNat q).length + 4 + (2 * (S₁ kU).length + 2 +
      (2 * (S₂ kU).length + 2 + (2 * (S₃ kU).length + 2 + (2 * (S₄ kN3).length + 2 +
      (3 * q + 1) * (2 * (3 * q + 0) + 4)))))) ?_ ?_
    · unfold readCap
      exact bind_some h₁ (bind_some h₂ (bind_some h₃ (bind_some h₄ (bind_some h₅ h₆))))
    · rw [hU, hU2, hU3, hN3]
      simp only [List.length_replicate]
      have hq' : q ≤ n := le_trans hqm hm
      have e1 : (rows.length + 1) * (3 * (encodeNat q).length + 2 * rows.length + 8) ≤
          (n + 1) * (3 * (n + 1) + 2 * n + 8) := Nat.mul_le_mul (by omega) (by omega)
      have e2 : (3 * q + 1) * (2 * (3 * q + 0) + 4) ≤ (3 * n + 1) * (6 * n + 4) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
  · rw [ite_eq_right hqm] at h₁
    rw [ite_eq_right hqm]
    refine Works.mono (B := (rows.length + 1) * (3 * (encodeNat q).length + 2 * rows.length + 8) +
      3 * rows.length + (encodeNat q).length + 4) ?_ ?_
    · unfold readCap
      exact bind_none h₁
    · have e1 : (rows.length + 1) * (3 * (encodeNat q).length + 2 * rows.length + 8) ≤
          (n + 1) * (3 * (n + 1) + 2 * n + 8) := Nat.mul_le_mul (by omega) (by omega)
      omega


/-- **The entry check passes exactly when every entry is below `3q`.** From the store of an accepted
read, `readBound` returns exactly when every entry is below `3q`, with the answer whether `q` is
zero and the store unchanged.

Source: derived here. -/
theorem readBound_run (q n : ℕ) (rows : List (List ℕ)) (hf : rows.flatten.length ≤ 3 * n)
    (ht : (natFrames rows.flatten).length ≤ 2 * n) (hq : q ≤ n) :
    Works readBound (4 * n + 2 + (3 * n + 1) * (15 * n + 10) + 1) (inputStore q rows)
      (if ∀ e ∈ rows.flatten, e < 3 * q then some (decide (q = 0), inputStore q rows)
        else none) := by
  set S₀ := inputStore q rows with hS₀
  have h₁ := copy_run kT kTC kT0 (by decide) (by decide) (by decide) S₀
    (by simp +decide [S₀, inputStore])
  set S₁ := update S₀ kTC (S₀ kT ++ S₀ kTC) with hS₁
  have hT : S₀ kT = natFrames rows.flatten := by
    simp +decide [S₀, inputStore]
  have hNB : S₁ kNB = encodeNat (3 * q) := by
    simp +decide [S₁, S₀, inputStore]
  have hTC : S₁ kTC = natFrames rows.flatten := by
    simp +decide [S₁, S₀, inputStore]
  have hBS : BoundScratch S₁ := by
    refine ⟨?_, ?_, ?_⟩ <;> simp +decide [S₁, S₀, inputStore]
  have hlNB : (encodeNat (3 * q)).length ≤ 3 * n := by
    have := length_encodeNat_le (3 * q); omega
  have h₂ := bounds_run (3 * q) (15 * n + 10) rows.flatten S₁ hNB hBS hTC
    (by rw [hNB]; omega)
  have hback : update S₁ kTC [] = S₀ := by
    funext k
    fin_cases k <;> simp +decide [S₁, S₀, inputStore]
  rw [hback] at h₂
  have h₃ := empty_run kQC S₀
  have hQC : S₀ kQC = encodeNat q := by simp +decide [S₀, inputStore]
  rw [hQC, encodeNat_isEmpty] at h₃
  by_cases hall : ∀ e ∈ rows.flatten, e < 3 * q
  · rw [ite_eq_left hall] at h₂
    rw [ite_eq_left hall]
    refine Works.mono (B := 2 * (S₀ kT).length + 2 + ((rows.flatten.length + 1) * (15 * n + 10) +
      1)) ?_ ?_
    · unfold readBound
      exact bind_some h₁ (bind_some h₂ h₃)
    · rw [hT]
      have : (rows.flatten.length + 1) * (15 * n + 10) ≤ (3 * n + 1) * (15 * n + 10) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  · rw [ite_eq_right hall] at h₂
    rw [ite_eq_right hall]
    refine Works.mono (B := 2 * (S₀ kT).length + 2 + (rows.flatten.length + 1) * (15 * n + 10))
      ?_ ?_
    · unfold readBound
      exact bind_some h₁ (bind_none h₂)
    · rw [hT]
      have : (rows.flatten.length + 1) * (15 * n + 10) ≤ (3 * n + 1) * (15 * n + 10) :=
        Nat.mul_le_mul_right _ (by omega)
      omega


theorem flatten_toRow_length (es : List (List Bool × List Bool × List Bool)) :
    (es.map toRow).flatten.length = 3 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [toRow] at ih ⊢; omega

/-- **The input bound.** A step bound for reading any input of length `n`.

Source: derived here. -/
def inputBound (n : ℕ) : ℕ :=
  (n + 1) * (20 * n + 60) + 5 * n + 10 +
    ((n + 1) * (3 * (n + 1) + 2 * n + 8) + 3 * n + (n + 1) + 4 + 3 * (2 * n + 2) + (6 * n + 2) +
      (3 * n + 1) * (6 * n + 4)) + (4 * n + 2 + (3 * n + 1) * (15 * n + 10) + 1)

/-- **The input reader follows the cases of the marker reduction.** From the initial store,
`readInput` returns exactly when the input decodes to an instance `(q, rows)` whose rows pass
`markerRowCheck` and with `q` at most the number of rows; it then answers whether `q` is zero, with
the accepted store `inputStore q rows`. Every other input, including every one that
`markerReduceDecoded` sends to `markerNo` and every undecodable one, takes the failure exit. The
step bound depends only on the input length.

Source: derived here. -/
theorem readInput_run (x : List Bool) :
    Works readInput (inputBound x.length) (inputInit x)
      (match bitDecode (α := ExactCoverBy3Sets.ExactCoverBy3SetsInstance) x with
        | none => none
        | some i => if markerRowCheck i = true ∧ i.1 ≤ i.2.length then
            some (decide (i.1 = 0), inputStore i.1 i.2) else none) := by
  have h₁ := readRows_run x
  cases hu : undelimit x with
  | none =>
    rw [hu] at h₁
    rw [decode_instance_none hu]
    refine Works.mono (B := (x.length + 1) * (20 * x.length + 60) + 5 * x.length + 10) ?_
      (by unfold inputBound; omega)
    unfold readInput
    exact bind_none h₁
  | some p =>
    obtain ⟨qb, rest⟩ := p
    have hw := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
    have hlx : 2 * qb.length + 1 + rest.length = x.length := by
      rw [hw, List.length_append, length_delimit]
    rw [hu] at h₁
    simp only at h₁
    rw [decode_instance_some hu]
    obtain ⟨spec1, spec2⟩ := parseRows_spec rest.length rest le_rfl
    cases hp : parseRows rest.length rest with
    | none =>
      rw [hp] at h₁
      simp only [Option.map_none] at h₁
      have hrun : Works readInput (inputBound x.length) (inputInit x) none := by
        refine Works.mono (B := (x.length + 1) * (20 * x.length + 60) + 5 * x.length + 10) ?_
          (by unfold inputBound; omega)
        unfold readInput
        exact bind_none h₁
      cases hb : bitDecode (α := List (List ℕ)) rest with
      | none => simpa using hrun
      | some rows =>
        simp only [Option.map_some]
        obtain ⟨r, hr, hbad⟩ := spec2 hp rows hb
        rw [ite_eq_right]
        · exact hrun
        rintro ⟨hc, -⟩
        apply hbad
        have := (markerRowCheck_iff (decodeNat qb, rows)).mp hc r hr
        exact ⟨this.1, this.2.1⟩
    | some es =>
      rw [hp] at h₁
      simp only [Option.map_some] at h₁
      obtain ⟨hdec, hdist⟩ := spec1 es hp
      rw [hdec]
      simp only [Option.map_some]
      obtain ⟨hm, htab⟩ := parseRows_sizes _ _ _ hp
      set q := decodeNat qb with hq
      set rows := es.map toRow with hrows
      have hmr : rows.length = es.length := by simp [rows]
      have hqlen : (encodeNat q).length ≤ x.length + 1 := by
        have := length_normalizeNat_le qb
        rw [normalizeNat_eq_encode_decode, ← hq] at this
        omega
      have h₂ := readCap_run q x.length rows (by omega) hqlen
      by_cases hqm : q ≤ rows.length
      · rw [ite_eq_left hqm] at h₂
        have h₃ := readBound_run q x.length rows (by rw [flatten_toRow_length]; omega)
          (by omega) (by omega)
        have hrc : markerRowCheck (q, rows) = true ↔ ∀ e ∈ rows.flatten, e < 3 * q :=
          markerRowCheck_rows q es hdist
        by_cases hall : ∀ e ∈ rows.flatten, e < 3 * q
        · rw [ite_eq_left hall] at h₃
          rw [ite_eq_left ⟨hrc.mpr hall, hqm⟩]
          refine Works.mono (B := (x.length + 1) * (20 * x.length + 60) + 5 * x.length + 10 +
            ((x.length + 1) * (3 * (x.length + 1) + 2 * x.length + 8) + 3 * x.length +
              (x.length + 1) + 4 + 3 * (2 * x.length + 2) + (6 * x.length + 2) +
              (3 * x.length + 1) * (6 * x.length + 4) + (4 * x.length + 2 +
                (3 * x.length + 1) * (15 * x.length + 10) + 1))) ?_ (by unfold inputBound; omega)
          unfold readInput
          exact bind_some h₁ (bind_some h₂ h₃)
        · rw [ite_eq_right hall] at h₃
          rw [ite_eq_right (fun h => hall (hrc.mp h.1))]
          refine Works.mono (B := (x.length + 1) * (20 * x.length + 60) + 5 * x.length + 10 +
            ((x.length + 1) * (3 * (x.length + 1) + 2 * x.length + 8) + 3 * x.length +
              (x.length + 1) + 4 + 3 * (2 * x.length + 2) + (6 * x.length + 2) +
              (3 * x.length + 1) * (6 * x.length + 4) + (4 * x.length + 2 +
                (3 * x.length + 1) * (15 * x.length + 10) + 1))) ?_ (by unfold inputBound; omega)
          unfold readInput
          exact bind_some h₁ (bind_some h₂ h₃)
      · rw [ite_eq_right hqm] at h₂
        rw [ite_eq_right (fun h => hqm h.2)]
        refine Works.mono (B := (x.length + 1) * (20 * x.length + 60) + 5 * x.length + 10 +
          ((x.length + 1) * (3 * (x.length + 1) + 2 * x.length + 8) + 3 * x.length +
            (x.length + 1) + 4 + 3 * (2 * x.length + 2) + (6 * x.length + 2) +
            (3 * x.length + 1) * (6 * x.length + 4))) ?_ (by unfold inputBound; omega)
        unfold readInput
        exact bind_some h₁ (bind_none h₂)

end WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker.Emit
