/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Instr
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Relation.Table

/-! # Proxygen's QPACK instruction handling against RFC 9204 §2.2.1, §4.3-4.5 -/

set_option autoImplicit false

namespace ProxygenH3

private theorem all_octets (P : UInt8 → Prop) (h : ∀ n : Fin 256, P (UInt8.ofNat n.val)) (b : UInt8) :
    P b := by
  have := h ⟨b.toNat, b.toNat_lt⟩; simpa using this

/-- Proxygen dispatches every encoder-instruction octet as §4.3 lays the instructions out. -/
theorem encKind_eq (b : UInt8) : Model.encKind b = Spec.encKind b :=
  all_octets (fun b => Model.encKind b = Spec.encKind b) (by decide +kernel) b

/-- Proxygen dispatches every decoder-instruction octet as §4.4 lays the instructions out. -/
theorem decKind_eq (b : UInt8) : Model.decKind b = Spec.decKind b :=
  all_octets (fun b => Model.decKind b = Spec.decKind b) (by decide +kernel) b

/-- Proxygen dispatches every field-line octet as §4.5.2-4.5.6 lay the representations out. -/
theorem lineKind_eq (b : UInt8) : Model.lineKind b = Spec.lineKind b :=
  all_octets (fun b => Model.lineKind b = Spec.lineKind b) (by decide +kernel) b

/-- The flag Proxygen tests just above each prefix is the `T` or `H` bit of §4.3-4.5: bit 3
(`H`, literal name), bit 4 (`T`, literal with name reference), bit 5 (`H`, Insert with Literal
Name), bit 6 (`T`, Insert with Name Reference and indexed field line) and bit 7 (`H`, values). -/
theorem flag_eq (b : UInt8) :
    (Model.flag b 3 = decide (b.toNat / 8 % 2 = 1)) ∧ (Model.flag b 4 = decide (b.toNat / 16 % 2 = 1)) ∧
    (Model.flag b 5 = decide (b.toNat / 32 % 2 = 1)) ∧ (Model.flag b 6 = decide (b.toNat / 64 % 2 = 1)) ∧
    (Model.flag b 7 = decide (b.toNat / 128 % 2 = 1)) :=
  all_octets (fun b => (Model.flag b 3 = decide (b.toNat / 8 % 2 = 1)) ∧
    (Model.flag b 4 = decide (b.toNat / 16 % 2 = 1)) ∧ (Model.flag b 5 = decide (b.toNat / 32 % 2 = 1)) ∧
    (Model.flag b 6 = decide (b.toNat / 64 % 2 = 1)) ∧ (Model.flag b 7 = decide (b.toNat / 128 % 2 = 1)))
    (by decide +kernel) b

/-- Proxygen's static table holds the 99 entries of Appendix A in order: external index `i + 1`
is RFC entry `i`, name and value. -/
theorem staticTable_eq :
    Model.staticTable.entries = Spec.staticHeaders ∧ Model.staticTable.size = 99 := by
  decide +kernel

/-- A static reference resolves to the Appendix A entry at its wire index, and to nothing past
index 98. -/
theorem staticRef_eq (w : UInt64) : Model.staticRef w = Spec.staticHeaders[w.toNat]? := by
  obtain ⟨he, hs⟩ := staticTable_eq
  have hlen : Spec.staticHeaders.length = 99 := by decide +kernel
  have hw := w.toNat_lt
  have h1 : (w + 1).toNat = (w.toNat + 1) % 2 ^ 64 := by rw [UInt64.toNat_add]; simp
  unfold Model.staticRef Model.isValid
  rw [he, hs]
  by_cases hb : w + 1 > Model.u32max
  · rw [ite_eq_left (Or.inl hb), List.getElem?_eq_none]
    rw [GT.gt, UInt64.lt_iff_toNat_lt, h1] at hb; simp [Model.u32max] at hb; omega
  · have hb' : (w + 1).toNat ≤ 2 ^ 32 - 1 := by
      rw [GT.gt, UInt64.lt_iff_toNat_lt] at hb; simp [Model.u32max] at hb; omega
    have h2 : (w + 1).toUInt32.toNat = (w + 1).toNat := by rw [UInt64.toNat_toUInt32]; omega
    by_cases hlt : w.toNat < 99
    · have hc : ¬ (w + 1 > Model.u32max ∨
          (decide (0 < (w + 1).toUInt32) && decide ((w + 1).toUInt32 ≤ 99)) = false) := by
        rintro (h | h)
        · exact hb h
        · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt32.lt_iff_toNat_lt,
            UInt32.le_iff_toNat_le, h2, h1] at h
          simp at h; omega
      rw [ite_eq_right hc, h2, h1, Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel]
    · rw [ite_eq_left (Or.inr ?_), List.getElem?_eq_none (by omega)]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt32.lt_iff_toNat_lt,
        UInt32.le_iff_toNat_le, h2, h1]
      simp; omega

private theorem staticHeaders_name_lt : ∀ e ∈ Spec.staticHeaders, e.name.length < 2 ^ 16 := by
  decide +kernel

/-- A decoded instruction as Proxygen holds it and as the RFC reads it. -/
inductive InstrRel : Model.EncInstr → Spec.EncInstr → Prop where
  | setCapacity (c : UInt64) : InstrRel (.setCapacity c) (.setCapacity c.toNat)
  | insertStatic (w : UInt64) (v : List UInt8) : InstrRel (.insertStatic w v) (.insertStatic w.toNat v)
  | insertDynamic (w : UInt64) (v : List UInt8) (hw : w.toNat ≤ 2 ^ 64 - 2) :
      InstrRel (.insertDynamic w v) (.insertDynamic w.toNat v)
  | insertLiteral (n v : List UInt8) : InstrRel (.insertLiteral n v) (.insertLiteral n v)
  | duplicate (w : UInt64) (hw : w.toNat ≤ 2 ^ 64 - 2) : InstrRel (.duplicate w) (.duplicate w.toNat)

/-- The two outcomes agree: both succeed with related tables, or both fail. -/
def StepRel (r : Except QError Model.QTable) (o : Option Spec.QTable) : Prop :=
  match r, o with
  | .ok m', some s' => Rel m' s'
  | .error _, none => True
  | _, _ => False

private theorem size_le_tableSize {e : Header} {es : List Header} (h : e ∈ es) :
    e.size ≤ tableSize es := by
  induction es with
  | nil => cases h
  | cons x xs ih =>
    rw [tableSize_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

private theorem entry_size_lt (m : Model.QTable) (s : Spec.QTable) (hr : Rel m s) (r : Nat)
    (e : Header) (he : Spec.encoderRef s r = some e) : e.size < 2 ^ 31 := by
  unfold Spec.encoderRef Spec.entryAt at he
  split at he
  · split at he
    · rename_i hl
      have hmem := List.mem_of_getElem? he
      have := size_le_tableSize hmem
      have := hr.inv.fits; have := hr.inv.cap; rw [hr.entries] at *; omega
    · cases he
  · cases he

private theorem qadd_step (h : Header) (m : Model.QTable) (s : Spec.QTable) (hr : Rel m s)
    (hs : h.size < 2 ^ 32) (hi : m.insertCount.toNat < 2 ^ 32 - 1) :
    StepRel (if (Model.qadd h m).2 then .ok (Model.qadd h m).1 else .error .insertTooLarge)
      (Spec.qinsert s h) := by
  have := qadd_spec h m s hr hs hi
  revert this
  cases hq : Spec.qinsert s h with
  | none => intro h2; simp only at h2; rw [h2]; trivial
  | some s' => intro ⟨h1, h2⟩; rw [h1]; exact h2

/-- Each encoder instruction changes Proxygen's decoder table as §4.3 changes the RFC's, and
fails exactly when the RFC requires a connection error, for related tables, a maximum
table size below 2^31, an insert count below 2^32 − 1, instruction lengths below 2^31,
and lowercase literal names. A static name reference reads Proxygen's
table and Appendix A, which `staticRef_eq` relates. **Divergence D12:** `hlow` excludes literal
names with uppercase ASCII, which Proxygen stores lowercased. -/
theorem encStep_spec (maxTableSize : UInt32) (hmax : maxTableSize.toNat < 2 ^ 31)
    (m : Model.QTable) (s : Spec.QTable) (hr : Rel m s) (hi : m.insertCount.toNat < 2 ^ 32 - 1)
    (mi : Model.EncInstr) (si : Spec.EncInstr) (hrel : InstrRel mi si)
    (hv : ∀ n v, (mi = .insertLiteral n v → n.length + v.length < 2 ^ 31) ∧
      (∀ w, mi = .insertStatic w v → v.length < 2 ^ 31) ∧
      (∀ w, mi = .insertDynamic w v → v.length < 2 ^ 31))
    (hlow : ∀ n v, mi = .insertLiteral n v → Model.lowerAscii n = n) :
    StepRel (Model.encStep maxTableSize m mi) (Spec.encStep maxTableSize.toNat s si) := by
  cases hrel with
  | setCapacity c =>
    simp only [Model.encStep, Spec.encStep, Spec.qsetCapacity]
    by_cases hc : c > maxTableSize.toUInt64
    · rw [ite_eq_left hc, ite_eq_right (by rw [GT.gt, UInt64.lt_iff_toNat_lt] at hc; simp at hc; omega)]
      trivial
    · have hc' : c.toNat ≤ maxTableSize.toNat := by
        rw [GT.gt, UInt64.lt_iff_toNat_lt] at hc; simp at hc; omega
      rw [ite_eq_right hc, ite_eq_left hc']
      have h32 : c.toUInt32.toNat = c.toNat := by rw [UInt64.toNat_toUInt32]; omega
      have := qsetCapacity_spec c.toUInt32 m s hr (by omega)
      rw [h32] at this; exact this
  | insertStatic w v =>
    have hv' := (hv [] v).2.1 w rfl
    simp only [Model.encStep, Spec.encStep, Spec.staticName]
    rw [staticRef_eq w]
    cases he : Spec.staticHeaders[w.toNat]? with
    | none => trivial
    | some e =>
      have := staticHeaders_name_lt e (List.mem_of_getElem? he)
      exact qadd_step ⟨e.name, v⟩ m s hr (by simp [Header.size]; omega) hi
  | insertDynamic w v hw =>
    have hv' := (hv [] v).2.2 w rfl
    simp only [Model.encStep, Spec.encStep]
    rw [encoderRef_eq m s hr w hw]
    cases he : Spec.encoderRef s w.toNat with
    | none => trivial
    | some e =>
      have := entry_size_lt m s hr _ e he
      exact qadd_step ⟨e.name, v⟩ m s hr (by simp [Header.size] at this ⊢; omega) hi
  | insertLiteral n v =>
    have hv' := (hv n v).1 rfl
    simp only [Model.encStep, Spec.encStep]
    rw [hlow n v rfl]
    by_cases hb : n.length + 32 > m.tbl.capacity.toNat
    · rw [ite_eq_left hb]
      simp only [Spec.qinsert]
      rw [ite_eq_right (by rw [← hr.capacity]; simp [Header.size]; omega)]; trivial
    · rw [ite_eq_right hb]
      exact qadd_step ⟨n, v⟩ m s hr (by simp [Header.size]; omega) hi
  | duplicate w hw =>
    simp only [Model.encStep, Spec.encStep]
    rw [encoderRef_eq m s hr w hw]
    cases he : Spec.encoderRef s w.toNat with
    | none => trivial
    | some e =>
      have := entry_size_lt m s hr _ e he
      exact qadd_step e m s hr (by omega) hi

/-- `insertCountInc` in `Nat`: the increment is the decoded value modulo `2^32`. -/
theorem insertCountInc_nat (insertCount acked : UInt32) (inc : UInt64) :
    Model.insertCountInc insertCount acked inc =
      if inc.toNat % 2 ^ 32 = 0 ∨ insertCount.toNat < acked.toNat + inc.toNat % 2 ^ 32 then
        .error .invalidAck
      else .ok (UInt32.ofNat (acked.toNat + inc.toNat % 2 ^ 32)) := by
  have h32 : inc.toUInt32.toNat = inc.toNat % 2 ^ 32 := UInt64.toNat_toUInt32 inc
  have hn := Nat.mod_lt inc.toNat (show 0 < 2 ^ 32 by decide)
  simp only [Model.insertCountInc]
  by_cases h0 : inc.toUInt32 = 0
  · have : inc.toNat % 2 ^ 32 = 0 := by rw [← h32, h0]; rfl
    rw [ite_eq_left h0, ite_eq_left (Or.inl this)]
  have h0' : inc.toNat % 2 ^ 32 ≠ 0 := fun h => h0 (UInt32.toNat_inj.mp (by rw [h32, h]; rfl))
  rw [ite_eq_right h0]
  have hiff : (inc.toUInt32 > insertCount ∨ acked > insertCount - inc.toUInt32) ↔
      insertCount.toNat < acked.toNat + inc.toNat % 2 ^ 32 := by
    by_cases hle : inc.toUInt32 ≤ insertCount
    · have hs := UInt32.toNat_sub_of_le _ _ hle
      rw [UInt32.le_iff_toNat_le, h32] at hle
      simp only [GT.gt, UInt32.lt_iff_toNat_lt, hs, h32]
      constructor
      · rintro (h | h) <;> omega
      · intro h
        by_cases h' : insertCount.toNat < inc.toNat % 2 ^ 32
        · exact Or.inl h'
        · exact Or.inr (by omega)
    · rw [UInt32.le_iff_toNat_le, h32] at hle
      simp only [GT.gt, UInt32.lt_iff_toNat_lt, h32]
      exact ⟨fun _ => by omega, fun _ => Or.inl (by omega)⟩
  by_cases hc : insertCount.toNat < acked.toNat + inc.toNat % 2 ^ 32
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left (Or.inr hc)]
  · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right (fun h => h.elim h0' hc)]
    congr 1

/-- Insert Count Increment, for an increment below `2^32`, is §4.4.3. -/
theorem insertCountInc_eq (insertCount acked : UInt32) (inc : UInt64) (hinc : inc.toNat < 2 ^ 32) :
    (Model.insertCountInc insertCount acked inc).toOption.map UInt32.toNat =
      Spec.insertCountInc insertCount.toNat acked.toNat inc.toNat := by
  rw [insertCountInc_nat, Nat.mod_eq_of_lt hinc]
  simp only [Spec.insertCountInc]
  by_cases hc : inc.toNat = 0 ∨ insertCount.toNat < acked.toNat + inc.toNat
  · rw [ite_eq_left hc, ite_eq_left hc]; rfl
  · rw [ite_eq_right hc, ite_eq_right hc]
    simp only [Except.toOption, Option.map_some, UInt32.toNat_ofNat']
    congr 1; exact Nat.mod_eq_of_lt (by have := insertCount.toNat_lt; omega)

/-- **Divergence D5.** For positive `k` with `acked + k ≤ insertCount`, an increment of
`2^32 + k` is applied as `k` (the 2^32 ceiling is the model's `UInt32` counter), where
§4.4.3 requires a connection error: no insert count reaches `2^32`. -/
theorem insertCountInc_wrap (insertCount acked : UInt32) (k : Nat) (hk : 0 < k)
    (hfit : acked.toNat + k ≤ insertCount.toNat) :
    Model.insertCountInc insertCount acked (UInt64.ofNat (2 ^ 32 + k)) = .ok (UInt32.ofNat (acked.toNat + k)) ∧
    Spec.insertCountInc insertCount.toNat acked.toNat (2 ^ 32 + k) = none := by
  have hi := insertCount.toNat_lt
  have hv : (UInt64.ofNat (2 ^ 32 + k)).toNat = 2 ^ 32 + k := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hm : (2 ^ 32 + k) % 2 ^ 32 = k := by omega
  constructor
  · rw [insertCountInc_nat, hv, hm, ite_eq_right (by omega)]
  · simp only [Spec.insertCountInc]; rw [ite_eq_left (Or.inr (by omega))]

/-- The blocked-section check is §2.2.1 when each blocked stream has one queued section. -/
theorem admitSection_eq (maxBlocking queued : Nat) (ric insertCount : UInt32) :
    (Model.admitSection maxBlocking queued ric insertCount).toOption =
      Spec.admitSection maxBlocking queued ric.toNat insertCount.toNat := by
  simp only [Model.admitSection, Spec.admitSection]
  by_cases h : ric > insertCount
  · have h' : ¬ ric.toNat ≤ insertCount.toNat := by rw [GT.gt, UInt32.lt_iff_toNat_lt] at h; omega
    rw [ite_eq_left h, ite_eq_right h']
    by_cases hq : queued ≥ maxBlocking
    · rw [ite_eq_left hq, ite_eq_right (by omega)]; rfl
    · rw [ite_eq_right hq, ite_eq_left (by omega)]; rfl
  · have h' : ric.toNat ≤ insertCount.toNat := by rw [GT.gt, UInt32.lt_iff_toNat_lt] at h; omega
    rw [ite_eq_right h, ite_eq_left h']; rfl

end ProxygenH3
