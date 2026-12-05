/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC3986Uri.Spec.Syntax

/-!
# Facts about valid URIs

Byte-class facts (proved over all 256 octets) and the shape of
`HierUri.render`: which bytes can occur in each component of a valid URI, and
which byte begins the part after the authority. These let a parser's prefix
scans be computed on an arbitrary valid URI.
-/

namespace Rfc3986Uri

/-- Bytes that common URL parsers treat as delimiters: `@ / ? # \`, newline and
the IP-literal brackets. -/
def isDelimLike (b : UInt8) : Bool :=
  b == 64 || b == 47 || b == 63 || b == 35 || b == 92 || b == 10 || b == 91 || b == 93

theorem delim_facts (b : UInt8) (h : isDelimLike b = false) :
    b ≠ 64 ∧ b ≠ 47 ∧ b ≠ 63 ∧ b ≠ 35 ∧ b ≠ 92 ∧ b ≠ 10 ∧ b ≠ 91 ∧ b ≠ 93 := by
  revert b h; apply forall_uint8; decide +kernel

theorem schemeByte_facts (b : UInt8) (h : isSchemeByte b = true) :
    isDelimLike b = false ∧ b ≠ 58 := by
  revert b h; apply forall_uint8; decide +kernel

theorem alpha_facts (b : UInt8) (h : isAlpha b = true) : isDelimLike b = false ∧ b ≠ 58 := by
  revert b h; apply forall_uint8; decide +kernel

theorem userinfoByte_facts (b : UInt8) (h : isUserinfoByte b = true) : isDelimLike b = false := by
  revert b h; apply forall_uint8; decide +kernel

theorem regNameByte_facts (b : UInt8) (h : isRegNameByte b = true) :
    isDelimLike b = false ∧ b ≠ 58 := by
  revert b h; apply forall_uint8; decide +kernel

theorem ipv4Byte_facts (b : UInt8) (h : (isDigit b || b == 46) = true) :
    isDelimLike b = false ∧ b ≠ 58 := by
  revert b h; apply forall_uint8; decide +kernel

theorem ipLitByte_facts (b : UInt8) (h : isIPLitByte b = true) : isDelimLike b = false := by
  revert b h; apply forall_uint8; decide +kernel

theorem digit_facts (b : UInt8) (h : isDigit b = true) : isDelimLike b = false ∧ b ≠ 58 := by
  revert b h; apply forall_uint8; decide +kernel

theorem pathByte_facts (b : UInt8) (h : isPathByte b = true) :
    b ≠ 63 ∧ b ≠ 35 ∧ b ≠ 92 ∧ b ≠ 10 := by
  revert b h; apply forall_uint8; decide +kernel

theorem queryByte_facts (b : UInt8) (h : isQueryByte b = true) : b ≠ 35 ∧ b ≠ 92 ∧ b ≠ 10 := by
  revert b h; apply forall_uint8; decide +kernel

/-- A valid host is an IP literal `[`…`]` whose contents are IP-literal bytes,
or (IPv4 or reg-name) a run of bytes that are neither delimiters nor `:`. -/
theorem validHost_cases (h : Bytes) (hv : validHost h = true) :
    (∃ inner, h = 91 :: (inner ++ [93]) ∧ ∀ b ∈ inner, isIPLitByte b = true) ∨
    (∀ b ∈ h, isDelimLike b = false ∧ b ≠ 58) := by
  unfold validHost at hv
  simp only [Bool.or_eq_true] at hv
  rcases hv with (hl | h4) | hr
  · left
    cases h with
    | nil => simp [validIPLiteral] at hl
    | cons c rest =>
      have hc : c = 91 := by
        rw [validIPLiteral.eq_def] at hl; split at hl <;> simp_all
      subst hc
      simp only [validIPLiteral, Bool.and_eq_true, beq_iff_eq] at hl
      obtain ⟨⟨hlast, hbytes⟩, -⟩ := hl
      obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
      refine ⟨ys, rfl, ?_⟩
      simpa [List.dropLast_concat, List.all_eq_true] using hbytes
  · right
    intro b hb
    unfold validIPv4 at h4
    simp only [Bool.and_eq_true, List.all_eq_true] at h4
    exact ipv4Byte_facts b (h4.1 b hb)
  · right
    intro b hb
    unfold validRegName at hr
    simp only [Bool.and_eq_true, List.all_eq_true] at hr
    exact regNameByte_facts b (hr.1 b hb)

/-- Every byte of a valid host is a non-delimiter apart from the brackets of
an IP literal. -/
theorem validHost_noDelim (h : Bytes) (hv : validHost h = true) :
    ∀ b ∈ h, b ≠ 64 ∧ b ≠ 47 ∧ b ≠ 63 ∧ b ≠ 35 ∧ b ≠ 92 ∧ b ≠ 10 := by
  intro b hb
  rcases validHost_cases h hv with ⟨inner, rfl, hi⟩ | hn
  · simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hb
    rcases hb with rfl | hb | rfl
    · decide
    · have := delim_facts b (ipLitByte_facts b (hi b hb))
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1⟩
    · decide
  · have := delim_facts b (hn b hb).1
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1⟩

/-- The port-and-colon suffix of an authority. -/
def portPart : Option Bytes → Bytes
  | some p => 58 :: p
  | none => []

/-- The userinfo-and-at prefix of an authority. -/
def userinfoPart : Option Bytes → Bytes
  | some u => u ++ [64]
  | none => []

theorem Authority.render_eq (a : Authority) :
    a.render = userinfoPart a.userinfo ++ a.host ++ portPart a.port := by
  cases a with
  | mk ui h p => cases ui <;> cases p <;> rfl

/-- The bytes after the authority. -/
def HierUri.tail (u : HierUri) : Bytes := u.path ++ queryPart u.query ++ fragPart u.fragment

theorem HierUri.render_eq (u : HierUri) :
    u.render = u.scheme ++ 58 :: 47 :: 47 :: (u.auth.render ++ u.tail) := by
  simp [HierUri.render, HierUri.toComponents, recompose, schemePart, authPart, HierUri.tail]

/-- Decomposition of `HierUri.valid` into the facts the relations use. -/
structure ValidFacts (u : HierUri) : Prop where
  scheme_head : ∃ c cs, u.scheme = c :: cs ∧ isAlpha c = true ∧ ∀ b ∈ cs, isSchemeByte b = true
  scheme_bytes : ∀ b ∈ u.scheme, isDelimLike b = false ∧ b ≠ 58
  userinfo : ∀ ui, u.auth.userinfo = some ui → ∀ b ∈ ui, isDelimLike b = false
  host : validHost u.auth.host = true
  port : ∀ p, u.auth.port = some p → ∀ b ∈ p, isDigit b = true
  path_head : u.path = [] ∨ u.path.head? = some 47
  path_bytes : ∀ b ∈ u.path, b ≠ 63 ∧ b ≠ 35 ∧ b ≠ 92 ∧ b ≠ 10
  query : ∀ q, u.query = some q → ∀ b ∈ q, b ≠ 35 ∧ b ≠ 92 ∧ b ≠ 10
  fragment : ∀ f, u.fragment = some f → ∀ b ∈ f, b ≠ 35 ∧ b ≠ 92 ∧ b ≠ 10

theorem validFacts (u : HierUri) (hv : u.valid = true) : ValidFacts u := by
  unfold HierUri.valid at hv
  simp only [Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨hs, ha⟩, hp⟩, hq⟩, hf⟩ := hv
  unfold Authority.valid at ha
  simp only [Bool.and_eq_true] at ha
  obtain ⟨⟨hui, hh⟩, hpt⟩ := ha
  unfold validPathAbempty at hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at hp
  obtain ⟨⟨hph, hpb⟩, -⟩ := hp
  refine ⟨?_, ?_, ?_, hh, ?_, ?_, ?_, ?_, ?_⟩
  · match h : u.scheme, hs with
    | c :: cs, hs =>
      simp only [validScheme, Bool.and_eq_true, List.all_eq_true] at hs
      exact ⟨c, cs, rfl, hs.1, hs.2⟩
  · intro b hb
    match h : u.scheme, hs, hb with
    | c :: cs, hs, hb =>
      simp only [validScheme, Bool.and_eq_true, List.all_eq_true] at hs
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact alpha_facts b hs.1
      · exact schemeByte_facts b (hs.2 b hb)
  · intro ui hu b hb
    rw [hu] at hui
    simp only [Option.all, validUserinfo, Bool.and_eq_true, List.all_eq_true] at hui
    exact userinfoByte_facts b (hui.1 b hb)
  · intro p hpe b hb
    rw [hpe] at hpt
    simp only [Option.all, validPort, List.all_eq_true] at hpt
    exact hpt b hb
  · rcases hph with h | h
    · left; simpa using h
    · right; simpa using h
  · intro b hb; exact pathByte_facts b (hpb b hb)
  · intro q hqe b hb
    rw [hqe] at hq
    simp only [Option.all, validQuery, Bool.and_eq_true, List.all_eq_true] at hq
    exact queryByte_facts b (hq.1 b hb)
  · intro f hfe b hb
    rw [hfe] at hf
    simp only [Option.all, validQuery, Bool.and_eq_true, List.all_eq_true] at hf
    exact queryByte_facts b (hf.1 b hb)

/-- Decimal value of a digit string. -/
def portValue (d : Bytes) : Nat := d.foldl (fun acc c => acc * 10 + (c - 48).toNat) 0

theorem authRender_bytes (u : HierUri) (F : ValidFacts u) :
    ∀ b ∈ u.auth.render, b ≠ 47 ∧ b ≠ 63 ∧ b ≠ 35 ∧ b ≠ 92 ∧ b ≠ 10 := by
  intro b hb
  rw [Authority.render_eq] at hb
  simp only [List.mem_append] at hb
  rcases hb with (hb | hb) | hb
  · cases hu : u.auth.userinfo with
    | none => simp [hu, userinfoPart] at hb
    | some ui =>
      simp only [hu, userinfoPart, List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · have := delim_facts b (F.userinfo ui hu b hb)
        exact ⟨this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1⟩
      · decide
  · have := validHost_noDelim _ F.host b hb
    exact ⟨this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2⟩
  · cases hp : u.auth.port with
    | none => simp [hp, portPart] at hb
    | some d =>
      simp only [hp, portPart, List.mem_cons] at hb
      rcases hb with rfl | hb
      · decide
      · have := delim_facts b (digit_facts b (F.port d hp b hb)).1
        exact ⟨this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1⟩

theorem queryPart_drop1 (q : Option Bytes) : (queryPart q).drop 1 = q.getD [] := by
  cases q <;> rfl

theorem fragPart_drop1 (f : Option Bytes) : (fragPart f).drop 1 = f.getD [] := by
  cases f <;> rfl

theorem queryPart_bytes (u : HierUri) (F : ValidFacts u) :
    ∀ b ∈ queryPart u.query, b ≠ 35 ∧ b ≠ 92 ∧ b ≠ 10 := by
  intro b hb
  cases hq : u.query with
  | none => simp [hq, queryPart] at hb
  | some q =>
    simp only [hq, queryPart, List.mem_cons] at hb
    rcases hb with rfl | hb
    · decide
    · exact F.query q hq b hb

theorem tail_head (u : HierUri) (F : ValidFacts u) :
    ∀ x xs, u.tail = x :: xs → x = 47 ∨ x = 63 ∨ x = 35 := by
  intro x xs h
  unfold HierUri.tail at h
  rcases F.path_head with hp | hp
  · rw [hp] at h
    cases hq : u.query <;> cases hf : u.fragment <;>
      simp_all [queryPart, fragPart]
  · cases hpe : u.path with
    | nil => rw [hpe] at hp; simp at hp
    | cons y ys => rw [hpe] at h hp; simp at h hp; left; rw [← h.1, hp]

/-- RFC 3986 Appendix A: every byte of a URI is unreserved, reserved or `%`. -/
def isUriByte (b : UInt8) : Bool := isUnreserved b || isGenDelim b || isSubDelim b || b == 37

theorem uriByte_of (b : UInt8)
    (h : isSchemeByte b = true ∨ isAlpha b = true ∨ isUserinfoByte b = true ∨
      isRegNameByte b = true ∨ (isDigit b || b == 46) = true ∨ isIPLitByte b = true ∨
      isDigit b = true ∨ isPathByte b = true ∨ isQueryByte b = true ∨
      b = 58 ∨ b = 47 ∨ b = 64 ∨ b = 63 ∨ b = 35 ∨ b = 91 ∨ b = 93) :
    isUriByte b = true := by
  revert b h; apply forall_uint8; decide +kernel

/-- Every byte of a valid URI is a URI byte (in particular ASCII). -/
theorem render_uri_bytes (u : HierUri) (hv : u.valid = true) : ∀ b ∈ u.render, isUriByte b = true := by
  have hvv := hv
  unfold HierUri.valid at hvv
  simp only [Bool.and_eq_true] at hvv
  obtain ⟨⟨⟨⟨hs, ha⟩, hp⟩, hq⟩, hf⟩ := hvv
  unfold Authority.valid at ha
  simp only [Bool.and_eq_true] at ha
  obtain ⟨⟨hui, hh⟩, hpt⟩ := ha
  intro b hb
  rw [HierUri.render_eq] at hb
  simp only [List.mem_append, List.mem_cons] at hb
  apply uriByte_of
  rcases hb with hb | rfl | rfl | rfl | hb | hb
  · -- scheme
    match h : u.scheme, hs, hb with
    | c :: cs, hs, hb =>
      simp only [validScheme, Bool.and_eq_true, List.all_eq_true] at hs
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact Or.inr (Or.inl hs.1)
      · exact Or.inl (hs.2 b hb)
  · simp
  · simp
  · simp
  · -- authority
    rw [Authority.render_eq] at hb
    simp only [List.mem_append] at hb
    rcases hb with (hb | hb) | hb
    · cases hu : u.auth.userinfo with
      | none => simp [hu, userinfoPart] at hb
      | some ui =>
        rw [hu] at hui
        simp only [Option.all, validUserinfo, Bool.and_eq_true, List.all_eq_true] at hui
        simp only [hu, userinfoPart, List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · exact Or.inr (Or.inr (Or.inl (hui.1 b hb)))
        · simp
    · have hh' := hh
      unfold validHost at hh'
      simp only [Bool.or_eq_true] at hh'
      rcases hh' with (hl | h4) | hr
      · rcases validHost_cases u.auth.host hh with ⟨inner, hin, hi⟩ | hn
        · rw [hin] at hb
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
            or_false] at hb
          rcases hb with rfl | hb | rfl
          · simp
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hi b hb))))))
          · simp
        · cases hhost : u.auth.host with
          | nil => rw [hhost] at hb; simp at hb
          | cons c cs =>
            rw [hhost] at hl hn
            have hc : c = 91 := by
              rw [validIPLiteral.eq_def] at hl; split at hl <;> simp_all
            subst hc
            exact absurd (hn 91 (by simp)).1 (by decide)
      · unfold validIPv4 at h4
        simp only [Bool.and_eq_true, List.all_eq_true] at h4
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h4.1 b hb)))))
      · unfold validRegName at hr
        simp only [Bool.and_eq_true, List.all_eq_true] at hr
        exact Or.inr (Or.inr (Or.inr (Or.inl (hr.1 b hb))))
    · cases hpe : u.auth.port with
      | none => simp [hpe, portPart] at hb
      | some d =>
        rw [hpe] at hpt
        simp only [Option.all, validPort, List.all_eq_true] at hpt
        simp only [hpe, portPart, List.mem_cons] at hb
        rcases hb with rfl | hb
        · simp
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpt b hb)))))))
  · -- tail
    unfold HierUri.tail at hb
    simp only [List.mem_append] at hb
    unfold validPathAbempty at hp
    simp only [Bool.and_eq_true, List.all_eq_true] at hp
    rcases hb with (hb | hb) | hb
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hp.1.2 b hb))))))))
    · cases hqe : u.query with
      | none => simp [hqe, queryPart] at hb
      | some q =>
        rw [hqe] at hq
        simp only [Option.all, validQuery, Bool.and_eq_true, List.all_eq_true] at hq
        simp only [hqe, queryPart, List.mem_cons] at hb
        rcases hb with rfl | hb
        · simp
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hq.1 b hb)))))))))
    · cases hfe : u.fragment with
      | none => simp [hfe, fragPart] at hb
      | some f =>
        rw [hfe] at hf
        simp only [Option.all, validQuery, Bool.and_eq_true, List.all_eq_true] at hf
        simp only [hfe, fragPart, List.mem_cons] at hb
        rcases hb with rfl | hb
        · simp
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hf.1 b hb)))))))))

theorem uriByte_ascii (b : UInt8) (h : isUriByte b = true) : b < 0x80 := by
  revert b h; apply forall_uint8; decide +kernel

theorem queryPart_head (q : Option Bytes) : ∀ x xs, queryPart q = x :: xs → x = 63 := by
  intro x xs h; cases q <;> simp_all [queryPart]

theorem fragPart_head (f : Option Bytes) : ∀ x xs, fragPart f = x :: xs → x = 35 := by
  intro x xs h; cases f <;> simp_all [fragPart]

end Rfc3986Uri
