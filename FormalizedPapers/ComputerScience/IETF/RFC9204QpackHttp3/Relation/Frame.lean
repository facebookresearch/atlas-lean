/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Frame
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Relation.Varint

/-! # Proxygen's HTTP/3 frame admission and SETTINGS against RFC 9114 -/

set_option autoImplicit false

namespace ProxygenH3

/-- A model verdict agrees with the RFC's: the same action, or an error code the RFC allows. -/
def agrees (m s : Verdict) : Bool :=
  match m, s with
  | .process, .process => true
  | .ignore, .ignore => true
  | .error [e], .error cs => cs.contains e
  | _, _ => false

/-- Off Proxygen's extension types and the reserved HTTP/2 types, Proxygen admits, ignores and
rejects frames on control and request streams as RFC 9114 §4.4, §6.2.1, §7.2 and §9 require.
`connect` stands for both the RFC's completed CONNECT and the codec's `isConnect_`, which only a
server codec sets (D14). -/
theorem frameVerdict_agrees (role : Role) (kind : StreamKind) (settingsSeen connect : Bool) (t : Nat)
    (hx : Model.extensionType t = false) (hr : Spec.reservedH2 t = false) :
    agrees (Model.frameVerdict role kind settingsSeen connect t)
      (Spec.frameVerdict role kind settingsSeen connect t) = true := by
  simp only [Model.extensionType, Spec.reservedH2, decide_eq_false_iff_not] at hx hr
  have go : ∀ c, t = c → c = 0 ∨ c = 1 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 7 ∨ c = 13 →
      agrees (Model.frameVerdict role kind settingsSeen connect t)
        (Spec.frameVerdict role kind settingsSeen connect t) = true := by
    rintro c rfl (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      cases kind <;> cases role <;> cases settingsSeen <;> cases connect <;> decide
  by_cases h0 : t = 0; · exact go _ h0 (Or.inl rfl)
  by_cases h1 : t = 1; · exact go _ h1 (Or.inr (Or.inl rfl))
  by_cases h3 : t = 3; · exact go _ h3 (by decide)
  by_cases h4 : t = 4; · exact go _ h4 (by decide)
  by_cases h5 : t = 5; · exact go _ h5 (by decide)
  by_cases h7 : t = 7; · exact go _ h7 (by decide)
  by_cases h13 : t = 13; · exact go _ h13 (by decide)
  have h2 : t ≠ 2 := by omega
  have h6 : t ≠ 6 := by omega
  have h8 : t ≠ 8 := by omega
  have h9 : t ≠ 9 := by omega
  have h65 : t ≠ 65 := by omega
  have ha : t ≠ 0xF0700 := by omega
  have hb : t ≠ 0xF0701 := by omega
  have hc : t ≠ 0xF700 := by omega
  have hd : t ≠ 0xF701 := by omega
  cases kind <;> cases role <;> cases settingsSeen <;> cases connect <;>
    simp [Model.frameVerdict, Spec.frameVerdict, Model.controlCheck, Model.streamCheck,
      Model.parsed, Model.isKnownFrameType, Model.extensionType, Spec.defined, Spec.reservedH2,
      agrees, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h13, h65, ha, hb, hc, hd]

theorem settingsPairs_eq (bs : List UInt8) (hb : bs ≠ []) : Spec.settingsPairs bs =
    match Spec.varint bs with
    | none => none
    | some (id, n) => match Spec.varint (bs.drop n) with
      | none => none
      | some (v, k) => (Spec.settingsPairs (bs.drop (n + k))).map ((id, v) :: ·) := by
  rw [Spec.settingsPairs, dite_eq_right hb]
  split <;> rename_i h <;> simp only [h] <;> rfl

theorem parseSettings_eq' (bs : List UInt8) (hb : bs ≠ []) : Model.parseSettings bs =
    match Model.decodeQuicInteger bs bs.length with
    | none => .error .frameError
    | some (id, n) => match Model.decodeQuicInteger (bs.drop n) (bs.length - n) with
      | none => .error .frameError
      | some (v, k) => (Model.parseSettings (bs.drop (n + k))).map
          fun l => if Model.knownSetting id.toNat then (id, v) :: l else l := by
  rw [Model.parseSettings, dite_eq_right hb]
  split <;> rename_i h <;> simp only [h] <;> rfl

/-- `hq::parseSettings` reads exactly the RFC's pairs, keeping the identifiers it knows, and fails
with HTTP_FRAME_ERROR exactly when the payload is not a sequence of pairs. -/
theorem parseSettings_eq (bs : List UInt8) :
    Model.parseSettings bs = match Spec.settingsPairs bs with
      | none => .error .frameError
      | some l => .ok ((l.filter fun p => Model.knownSetting p.1).map
          fun p => (UInt64.ofNat p.1, UInt64.ofNat p.2)) := by
  induction hlen : bs.length using Nat.strongRecOn generalizing bs with
  | ind len ih =>
    by_cases hb : bs = []
    · subst hb; rw [Model.parseSettings, Spec.settingsPairs]; rfl
    rw [parseSettings_eq' bs hb, settingsPairs_eq bs hb, decodeQuicInteger_eq]
    cases hs : Spec.varint bs with
    | none => rfl
    | some p =>
      obtain ⟨v0, n0⟩ := p
      have hl := varint_length hs
      dsimp only
      rw [ite_eq_right (by omega)]
      dsimp only
      rw [decodeQuicInteger_eq]
      cases hs2 : Spec.varint (bs.drop n0) with
      | none => rfl
      | some q =>
        obtain ⟨v1, k1⟩ := q
        have hl2 := varint_length hs2
        simp only [List.length_drop] at hl2
        dsimp only
        rw [ite_eq_right (by omega)]
        dsimp only
        have hrec := ih (bs.drop (n0 + k1)).length (by simp; omega) (bs.drop (n0 + k1)) rfl
        rw [hrec]
        have hv0 := varint_lt hs
        have : (UInt64.ofNat v0).toNat = v0 := by rw [UInt64.toNat_ofNat']; omega
        cases Spec.settingsPairs (bs.drop (n0 + k1)) with
        | none => rfl
        | some l =>
          simp only [Except.map, Option.map_some, this]
          by_cases hk : Model.knownSetting v0 = true
          · simp [hk]
          · simp [hk]

/-- **Divergence D6.** A frame of a type reserved from HTTP/2 is ignored, where §7.2.8 requires
H3_FRAME_UNEXPECTED, on a request stream and on a control stream after SETTINGS. -/
theorem reserved_frame_ignored (role : Role) (connect : Bool) (t : Nat) (hr : Spec.reservedH2 t = true) :
    Model.frameVerdict role .request false connect t = .ignore ∧
    Spec.frameVerdict role .request false connect t = .error [.frameUnexpected] ∧
    Model.frameVerdict role .control true connect t = .ignore ∧
    Spec.frameVerdict role .control true connect t = .error [.frameUnexpected] := by
  simp only [Spec.reservedH2, decide_eq_true_eq] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> cases role <;> cases connect <;> decide

/-- Every pair of a well-formed SETTINGS payload holds integers below `2^62`. -/
theorem settingsPairs_bound (bs : List UInt8) (l : List (Nat × Nat)) (h : Spec.settingsPairs bs = some l) :
    ∀ p ∈ l, p.1 < 2 ^ 62 ∧ p.2 < 2 ^ 62 := by
  induction hlen : bs.length using Nat.strongRecOn generalizing bs l with
  | ind len ih =>
    by_cases hb : bs = []
    · subst hb; rw [Spec.settingsPairs] at h; cases h; simp
    rw [settingsPairs_eq bs hb] at h
    cases hs : Spec.varint bs with
    | none => rw [hs] at h; cases h
    | some p =>
      obtain ⟨v0, n0⟩ := p
      rw [hs] at h; dsimp only at h
      have hl := varint_length hs
      cases hs2 : Spec.varint (bs.drop n0) with
      | none => rw [hs2] at h; cases h
      | some q =>
        obtain ⟨v1, k1⟩ := q
        rw [hs2] at h; dsimp only at h
        have hl2 := varint_length hs2
        simp only [List.length_drop] at hl2
        cases hr : Spec.settingsPairs (bs.drop (n0 + k1)) with
        | none => rw [hr] at h; cases h
        | some l' =>
          rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨varint_lt hs, varint_lt hs2⟩
          · exact ih _ (by simp; omega) _ _ hr rfl p hp

/-- Off Proxygen's extension identifiers, Proxygen's value checks are the RFC's on every
payload whose identifiers are not reserved; the reserved ones are D7. -/
theorem settingsCheck_eq (l : List (Nat × Nat)) (hl : ∀ p ∈ l, p.1 < 2 ^ 62 ∧ p.2 < 2 ^ 62)
    (hx : ∀ p ∈ l, ¬ (p.1 = 0x08 ∨ p.1 = 0x276 ∨ p.1 = 0x2b603742 ∨ p.1 = 0x2c7cf000))
    (hr : ∀ p ∈ l, Spec.reservedSetting p.1 = false) :
    Model.settingsCheck ((l.filter fun p => Model.knownSetting p.1).map
      fun p => (UInt64.ofNat p.1, UInt64.ofNat p.2)) = Spec.settingsCheck l := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨id, v⟩ := p
    have ⟨hid, hv⟩ := hl (id, v) (List.mem_cons_self ..)
    have hx1 := hx (id, v) (List.mem_cons_self ..)
    have hr1 := hr (id, v) (List.mem_cons_self ..)
    have ih' := ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))
      (fun p hp => hx p (List.mem_cons_of_mem _ hp)) (fun p hp => hr p (List.mem_cons_of_mem _ hp))
    have hidn : (UInt64.ofNat id).toNat = id := by rw [UInt64.toNat_ofNat']; omega
    have hvn : (UInt64.ofNat v).toNat = v := by rw [UInt64.toNat_ofNat']; omega
    simp only [Spec.settingsCheck, hr1, Bool.false_or]
    by_cases hk : Model.knownSetting id = true
    · simp only [List.filter_cons, hk, ite_true, List.map_cons, Model.settingsCheck, hidn]
      by_cases h33 : id = 0x33 ∧ v > 1
      · rw [ite_eq_left (by
          refine ⟨by omega, ?_⟩; rw [GT.gt, UInt64.lt_iff_toNat_lt, hvn]; simp; omega)]
        rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h33)]
      · have h33' : id ≠ 0x33 ∨ v ≤ 1 := by
          by_cases hi : id = 0x33
          · exact Or.inr (Nat.le_of_not_lt fun hv => h33 ⟨hi, hv⟩)
          · exact Or.inl hi
        have hspec : ¬ ((decide (id = 0x33) && decide (v > 1)) = true) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h33
        clear h33
        rw [ite_eq_right (by
          rintro ⟨h1, h2⟩; rw [GT.gt, UInt64.lt_iff_toNat_lt, hvn] at h2; simp at h2; omega)]
        rw [ite_eq_right hspec]; exact ih'
    · have : ¬ (id = 0x33) := by intro h; subst h; simp [Model.knownSetting] at hk
      simp only [List.filter_cons, hk, Bool.false_eq_true, ite_false]
      rw [ite_eq_right (fun h => this (by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1))]
      exact ih'

end ProxygenH3
