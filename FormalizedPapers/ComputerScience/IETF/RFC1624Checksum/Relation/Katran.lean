/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC1624Checksum.Model.Katran

/-!
# Katran against RFC 792, RFC 4443, RFC 1071, RFC 1624 and RFC 768

Universally quantified relations between `RfcCsum.Katran` and the specification, and the
divergences they characterize.
-/

namespace RfcCsum.Relation

open RfcCsum.Spec RfcCsum.Katran

/-! ## Octet views -/

theorem be16_lt (b : UInt8 × UInt8) : be16 b < 65536 := by
  have h1 := b.1.toNat_lt; have h2 := b.2.toNat_lt
  unfold be16; omega

/-- `swap16` of a word given by its octets. -/
theorem swap16_hl (h l : Nat) (_hh : h < 256) (hl : l < 256) :
    swap16 (h * 256 + l) = l * 256 + h := by
  unfold swap16
  have e1 : (h * 256 + l) % 256 = l := by omega
  have e2 : (h * 256 + l) / 256 = h := by omega
  rw [e1, e2]

theorem loadLE16_toNat (b : UInt8 × UInt8) : (loadLE16 b).toNat = swap16 (be16 b) := by
  have h1 := b.1.toNat_lt; have h2 := b.2.toNat_lt
  simp only [loadLE16, be16, Nat.toUInt16, UInt16.toNat_ofNat']
  rw [swap16_hl _ _ (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem be16_storeLE16 (v : UInt16) : be16 (storeLE16 v) = swap16 v.toNat := by
  have := v.toNat_lt
  simp only [storeLE16, be16, swap16, Nat.toUInt8, UInt8.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (a := v.toNat % 256) (by omega),
    Nat.mod_eq_of_lt (a := v.toNat / 256) (by omega)]

/-! ## Echo replies -/

theorem echoReplyV4Field_be16 (f : UInt8 × UInt8) :
    be16 (echoReplyV4Field f) = swap16 ((swap16 (be16 f) + 8) % 65536) := by
  simp only [echoReplyV4Field, be16_storeLE16, UInt16.toNat_add, loadLE16_toNat]
  rfl

theorem echoReplyV6Field_be16 (f : UInt8 × UInt8) :
    be16 (echoReplyV6Field f) = swap16 ((swap16 (be16 f) + 65535) % 65536) := by
  simp only [echoReplyV6Field, be16_storeLE16, UInt16.toNat_sub, loadLE16_toNat,
    UInt16.toNat_one]
  rw [show 2 ^ 16 - 1 + swap16 (be16 f) = swap16 (be16 f) + 65535 by omega]

/-- Closed form of the IPv4 rewrite on the octets `h l` of the request checksum. -/
theorem echoV4_closed (h l : Nat) (hh : h < 256) (hl : l < 256) :
    swap16 ((swap16 (h * 256 + l) + 8) % 65536) =
      if h + 8 < 256 then (h + 8) * 256 + l
      else if l < 255 then (h + 8 - 256) * 256 + (l + 1)
      else (h + 8 - 256) * 256 := by
  rw [swap16_hl h l hh hl]
  split
  · rw [show (l * 256 + h + 8) % 65536 = l * 256 + (h + 8) by omega,
      swap16_hl _ _ hl (by omega)]
  · split
    · rw [show (l * 256 + h + 8) % 65536 = (l + 1) * 256 + (h + 8 - 256) by omega,
        swap16_hl _ _ (by omega) (by omega)]
    · rw [show (l * 256 + h + 8) % 65536 = 0 * 256 + (h + 8 - 256) by omega,
        swap16_hl _ _ (by omega) (by omega)]
      omega

/-- Closed form of the IPv6 rewrite. -/
theorem echoV6_closed (h l : Nat) (hh : h < 256) (hl : l < 256) :
    swap16 ((swap16 (h * 256 + l) + 65535) % 65536) =
      if 1 ≤ h then (h - 1) * 256 + l
      else if 1 ≤ l then 255 * 256 + (l - 1)
      else 65535 := by
  rw [swap16_hl h l hh hl]
  split
  · rw [show (l * 256 + h + 65535) % 65536 = l * 256 + (h - 1) by omega,
      swap16_hl _ _ hl (by omega)]
  · split
    · rw [show (l * 256 + h + 65535) % 65536 = (l - 1) * 256 + 255 by omega,
        swap16_hl _ _ (by omega) (by omega)]
    · rw [show (l * 256 + h + 65535) % 65536 = 255 * 256 + 255 by omega,
        swap16_hl _ _ (by omega) (by omega)]

/-- The request checksums for which Katran's ICMP echo reply carries a checksum that a
receiver rejects: low octet `0xFF` and high octet at least `0xF8` (8 of 65536 values; a
correctly computed request checksum is never `0xFFFF`, so 7 occur). -/
def echoV4Bad (n : Nat) : Prop := n % 256 = 255 ∧ 248 ≤ n / 256

/-- `echoV4Bad` is decidable; scoped to `RfcCsum.Relation`. -/
scoped instance : DecidablePred echoV4Bad := fun n => by unfold echoV4Bad; exact inferInstance

set_option maxRecDepth 8192 in
/-- **ICMP echo reply (RFC 792).** For every request with a correct checksum, Katran's
reply verifies (RFC 1071) iff the request checksum is not in `echoV4Bad`. The cause is the
missing end-around carry of `checksum += 0x0008` on the little-endian field: when the
carry out of the high octet (network order) also carries out of the low octet, it is
lost. -/
theorem echoReplyV4_verifies_iff (code : Nat) (hc : code < 256) (rest : List Nat)
    (h : Words16 rest) (f : UInt8 × UInt8)
    (hf : be16 f = checksum (echoRequestWord code :: rest)) :
    verifies (be16 (echoReplyV4Field f) :: echoReplyWord code :: rest) = true ↔
      ¬ echoV4Bad (be16 f) := by
  have hr : Words16 (echoReplyWord code :: rest) := by
    intro w hw
    simp only [List.mem_cons] at hw
    rcases hw with hw | hw
    · rw [hw]; unfold echoReplyWord; omega
    · exact h w hw
  have hq : Words16 (echoRequestWord code :: rest) := by
    intro w hw
    simp only [List.mem_cons] at hw
    rcases hw with hw | hw
    · rw [hw]; unfold echoRequestWord; omega
    · exact h w hw
  rw [verifies_field_iff _ hr _ (by rw [echoReplyV4Field_be16]; unfold swap16; omega),
    echoReplyV4Field_be16]
  simp only [checksum] at hf
  rw [onesSum_eq_norm _ hq] at hf
  simp only [List.sum_cons, echoRequestWord, echoReplyWord] at hf ⊢
  obtain ⟨n1, n2, n3⟩ := norm_spec (8 * 256 + code + rest.sum)
  generalize norm (8 * 256 + code + rest.sum) = n at *
  have hb := be16_lt f
  generalize be16 f = N at *
  obtain ⟨hi, lo, hhi, hlo, rfl⟩ : ∃ hi lo, hi < 256 ∧ lo < 256 ∧ N = hi * 256 + lo :=
    ⟨N / 256, N % 256, by omega, by omega, by omega⟩
  have e1 : (hi * 256 + lo) % 256 = lo := by omega
  have e2 : (hi * 256 + lo) / 256 = hi := by omega
  rw [echoV4_closed hi lo hhi hlo]
  unfold echoV4Bad
  rw [e1, e2]
  unfold cpl at hf
  constructor
  · intro hv hb
    split at hv
    · omega
    · split at hv <;> omega
  · intro hn
    have d := not_and_or hn
    clear hn
    repeat' split
    all_goals (rcases d with h1 | h1 <;> exact ⟨by omega, by omega⟩)

set_option maxRecDepth 8192 in
/-- The same divergence in terms of RFC 792's "checksum recomputed": Katran's reply
field equals the recomputed one except on `echoV4Bad` and on request checksum `0xF7FF`,
where Katran writes -0 (`0xFFFF`) for +0. -/
theorem echoReplyV4_eq_recompute_iff (code : Nat) (hc : code < 256) (rest : List Nat)
    (h : Words16 rest) (f : UInt8 × UInt8)
    (hf : be16 f = checksum (echoRequestWord code :: rest)) :
    be16 (echoReplyV4Field f) = echoReplyChecksum code rest ↔
      ¬ echoV4Bad (be16 f) ∧ ¬(be16 f = 0xF7FF ∧ 0 < code + rest.sum) := by
  have hq : Words16 (echoRequestWord code :: rest) := by
    intro w hw
    simp only [List.mem_cons] at hw
    rcases hw with hw | hw
    · rw [hw]; unfold echoRequestWord; omega
    · exact h w hw
  have hr : Words16 (echoReplyWord code :: rest) := by
    intro w hw
    simp only [List.mem_cons] at hw
    rcases hw with hw | hw
    · rw [hw]; unfold echoReplyWord; omega
    · exact h w hw
  rw [echoReplyV4Field_be16]
  simp only [echoReplyChecksum, checksum] at hf ⊢
  rw [onesSum_eq_norm _ hq] at hf
  rw [onesSum_eq_norm _ hr]
  simp only [List.sum_cons, echoRequestWord, echoReplyWord] at hf ⊢
  obtain ⟨n1, n2, n3⟩ := norm_spec (8 * 256 + code + rest.sum)
  obtain ⟨k1, k2, k3⟩ := norm_spec (code + rest.sum)
  generalize norm (8 * 256 + code + rest.sum) = n at *
  generalize norm (code + rest.sum) = k at *
  have hb := be16_lt f
  generalize be16 f = N at *
  obtain ⟨hi, lo, hhi, hlo, rfl⟩ : ∃ hi lo, hi < 256 ∧ lo < 256 ∧ N = hi * 256 + lo :=
    ⟨N / 256, N % 256, by omega, by omega, by omega⟩
  have e1 : (hi * 256 + lo) % 256 = lo := by omega
  have e2 : (hi * 256 + lo) / 256 = hi := by omega
  rw [echoV4_closed hi lo hhi hlo]
  unfold echoV4Bad
  rw [e1, e2]
  unfold cpl at hf ⊢
  constructor
  · intro hv
    constructor
    · intro hb
      split at hv
      · omega
      · split at hv <;> omega
    · intro hb
      split at hv
      · omega
      · split at hv <;> omega
  · intro hn
    obtain ⟨hn1, hn2⟩ := hn
    have d1 : lo ≠ 255 ∨ hi < 248 := by
      by_cases hc : lo = 255
      · exact Or.inr (Nat.lt_of_not_le fun hle => hn1 ⟨hc, hle⟩)
      · exact Or.inl hc
    have d2 : hi * 256 + lo ≠ 0xF7FF ∨ code + rest.sum = 0 := by
      by_cases hc : hi * 256 + lo = 0xF7FF
      · exact Or.inr (Nat.eq_zero_of_not_pos fun hpos => hn2 ⟨hc, hpos⟩)
      · exact Or.inl hc
    clear hn1 hn2
    split
    · omega
    · split <;> omega

set_option maxRecDepth 8192 in
/-- `echoReplyV6_verifies_iff` for any request and reply pseudo-header word lists with
equal sums. -/
theorem echoReplyV6_verifies_iff_of_sum (pseudo pseudo' : List Nat) (hp : Words16 pseudo)
    (hp' : Words16 pseudo') (hsum : pseudo'.sum = pseudo.sum)
    (code : Nat) (hc : code < 256) (rest : List Nat) (h : Words16 rest)
    (f : UInt8 × UInt8)
    (hf : be16 f = checksum (pseudo ++ echo6RequestWord code :: rest)) :
    verifies (be16 (echoReplyV6Field f) :: (pseudo' ++ echo6ReplyWord code :: rest)) = true ↔
      be16 f ≠ 0 := by
  have hq : Words16 (pseudo ++ echo6RequestWord code :: rest) := by
    intro w hw
    simp only [List.mem_append, List.mem_cons] at hw
    rcases hw with hw | hw | hw
    · exact hp w hw
    · rw [hw]; unfold echo6RequestWord; omega
    · exact h w hw
  have hr : Words16 (pseudo' ++ echo6ReplyWord code :: rest) := by
    intro w hw
    simp only [List.mem_append, List.mem_cons] at hw
    rcases hw with hw | hw | hw
    · exact hp' w hw
    · rw [hw]; unfold echo6ReplyWord; omega
    · exact h w hw
  rw [verifies_field_iff _ hr _ (by rw [echoReplyV6Field_be16]; unfold swap16; omega),
    echoReplyV6Field_be16]
  simp only [checksum] at hf
  rw [onesSum_eq_norm _ hq] at hf
  simp only [List.sum_append, List.sum_cons, echo6RequestWord, echo6ReplyWord] at hf ⊢
  rw [hsum]
  obtain ⟨n1, n2, n3⟩ := norm_spec (pseudo.sum + (128 * 256 + code + rest.sum))
  generalize norm (pseudo.sum + (128 * 256 + code + rest.sum)) = n at *
  have hb := be16_lt f
  generalize be16 f = N at *
  obtain ⟨hi, lo, hhi, hlo, rfl⟩ : ∃ hi lo, hi < 256 ∧ lo < 256 ∧ N = hi * 256 + lo :=
    ⟨N / 256, N % 256, by omega, by omega, by omega⟩
  rw [echoV6_closed hi lo hhi hlo]
  unfold cpl at hf
  constructor
  · intro hv
    split at hv
    · omega
    · split at hv <;> omega
  · intro hn
    repeat' split
    all_goals exact ⟨by omega, by omega⟩

/-- **ICMPv6 echo reply (RFC 4443).** For every request with a correct checksum, Katran's
reply, whose pseudo-header has the addresses swapped, verifies iff the request checksum is
not `0x0000`: `icmp6_cksum -= 1` on the little-endian field borrows out of the network low
octet without the end-around borrow. `len` is the ICMPv6 length, unchanged by the reply. -/
theorem echoReplyV6_verifies_iff (src dst : Ipv6Addr) (len : UInt32)
    (code : Nat) (hc : code < 256) (rest : List Nat) (h : Words16 rest)
    (f : UInt8 × UInt8)
    (hf : be16 f = checksum (ipv6Pseudo src dst len 58 ++ echo6RequestWord code :: rest)) :
    verifies (be16 (echoReplyV6Field f) ::
        (ipv6Pseudo dst src len 58 ++ echo6ReplyWord code :: rest)) = true ↔
      be16 f ≠ 0 :=
  echoReplyV6_verifies_iff_of_sum _ _ (ipv6Pseudo_words16 _ _ _ _) (ipv6Pseudo_words16 _ _ _ _)
    (ipv6Pseudo_swap_sum src dst len 58) code hc rest h f hf

/-! ## Folding and the IPv4 header checksum -/

/-- `csum_fold_helper`'s loop body on naturals. -/
def foldN (x : Nat) : Nat := if x / 65536 = 0 then x else x % 65536 + x / 65536

theorem foldStep_toNat (c : UInt64) : (foldStep c).toNat = foldN c.toNat := by
  have := c.toNat_lt
  have hsh : (c >>> (16 : UInt64)).toNat = c.toNat / 65536 := by
    rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  unfold foldStep foldN
  by_cases h : c.toNat / 65536 = 0
  · have h' : c >>> (16 : UInt64) = 0 := by
      apply UInt64.toNat_inj.mp; rw [hsh, h]; rfl
    rw [ite_eq_left h', ite_eq_left h]
  · have h' : ¬ (c >>> (16 : UInt64) = 0) := by
      intro h'; apply h; rw [← hsh, h']; rfl
    rw [ite_eq_right h', ite_eq_right h, UInt64.toNat_add, UInt64.toNat_and, hsh]
    have e : c.toNat &&& (0xffff : UInt64).toNat = c.toNat % 65536 := by
      have := Nat.and_two_pow_sub_one_eq_mod c.toNat 16; simpa using this
    rw [e]
    omega

theorem foldN_lt (x : Nat) (h : x < 2 ^ 64) : foldN x < 2 ^ 64 := by unfold foldN; split <;> omega

theorem norm_foldN (x : Nat) : norm (foldN x) = norm x := by
  unfold foldN; split
  · rfl
  · rename_i hx
    rw [norm_eq_norm_iff]
    refine ⟨Or.inr ⟨by omega, by omega⟩, by omega⟩

theorem foldN4_lt (x : Nat) (h : x < 2 ^ 64) : foldN (foldN (foldN (foldN x))) < 65536 := by
  unfold foldN; repeat' split
  all_goals omega

/-- `csum_fold_helper` returns the complement of the canonical one's complement value of
any `__u64` accumulator: four folds always suffice. -/
theorem csumFoldHelper_spec (c : UInt64) :
    (csumFoldHelper c).toNat = cpl (norm c.toNat) := by
  have hc := c.toNat_lt
  have h4 := foldN4_lt c.toNat hc
  have e : (foldStep (foldStep (foldStep (foldStep c)))).toNat =
      foldN (foldN (foldN (foldN c.toNat))) := by
    simp only [foldStep_toNat]
  have hn : norm (foldN (foldN (foldN (foldN c.toNat)))) = norm c.toNat := by
    simp only [norm_foldN]
  rw [norm_of_le _ (by omega)] at hn
  simp only [csumFoldHelper, UInt64.toNat_toUInt16, u64_not_toNat, e]
  rw [← hn]
  unfold cpl
  omega

theorem swap16_cpl (x : Nat) (h : x < 65536) : swap16 (cpl x) = cpl (swap16 x) := by
  unfold swap16 cpl; omega

theorem foldl_loadLE16 (hdr : List (UInt8 × UInt8)) (c : UInt64)
    (h : c.toNat + 65535 * hdr.length < 2 ^ 64) :
    (hdr.foldl (fun c w => c + (loadLE16 w).toUInt64) c).toNat =
      c.toNat + (hdr.map (fun w => swap16 (be16 w))).sum := by
  induction hdr generalizing c with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons] at h ⊢
    have hl := (loadLE16 w).toNat_lt
    have hw : (c + (loadLE16 w).toUInt64).toNat = c.toNat + swap16 (be16 w) := by
      rw [UInt64.toNat_add, UInt16.toNat_toUInt64, loadLE16_toNat]
      rw [loadLE16_toNat] at hl
      omega
    rw [ih _ (by rw [hw]; rw [loadLE16_toNat] at hl; omega), hw]
    omega

/-- **IPv4 header checksum (RFC 1071).** For a 20-octet header (ten words), summing the
little-endian loads, folding and storing back gives the network-order RFC 1071 checksum
of the header words. -/
theorem ipv4CsumInline_spec (hdr : List (UInt8 × UInt8)) (h10 : hdr.length = 10) :
    be16 (storeLE16 (ipv4CsumInline hdr 0)) = checksum (hdr.map be16) := by
  have h : hdr.length ≤ 65536 := by omega
  have ht : hdr.take 10 = hdr := List.take_of_length_le (by omega)
  have hw : Words16 (hdr.map be16) := by
    intro w hw
    simp only [List.mem_map] at hw
    obtain ⟨b, _, rfl⟩ := hw
    exact be16_lt b
  rw [be16_storeLE16, ipv4CsumInline, ht, csumFoldHelper_spec,
    foldl_loadLE16 _ _ (by simp; omega)]
  simp only [UInt64.toNat_zero, Nat.zero_add]
  have e : (hdr.map fun w => swap16 (be16 w)) = (hdr.map be16).map swap16 := by
    simp [List.map_map]
  have hsw : Words16 ((hdr.map be16).map swap16) := by
    intro w hw'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw'
    exact swap16_lt _ (hw x hx)
  rw [e, ← onesSum_eq_norm _ hsw,
    onesSum_swap16 _ hw, checksum,
    swap16_cpl _ (swap16_lt _ (onesSum_lt _ hw)), swap16_swap16 _ (onesSum_lt _ hw)]

/-! ## TTL decrement -/

theorem decrementTtlCheck_be16 (check : UInt8 × UInt8) :
    be16 (decrementTtlCheck check) = add1c (be16 check) 256 := by
  have hb := be16_lt check
  have hl : swap16 (be16 check) < 65536 := swap16_lt _ hb
  have e : ∀ x : Nat, x &&& 65535 = x % 65536 := by
    intro x; have := Nat.and_two_pow_sub_one_eq_mod x 16; simpa using this
  have hsw := add1c_swap16 (swap16 (be16 check)) 1 hl (by omega)
  rw [swap16_swap16 _ hb, show swap16 1 = 256 by decide] at hsw
  simp only [decrementTtlCheck, be16_storeLE16]
  rw [← hsw]
  congr 1
  simp only [UInt32.toNat_toUInt16, UInt32.toNat_add, UInt32.toNat_and,
    UInt32.toNat_shiftRight, UInt16.toNat_toUInt32, loadLE16_toNat]
  simp only [Nat.shiftRight_eq_div_pow]
  generalize swap16 (be16 check) = V at *
  have h1 : (V + (1 : UInt32).toNat) % 2 ^ 32 = V + 1 := by
    simp; omega
  rw [h1]
  have h2 : ((16 : UInt32).toNat % 32) = 16 := by decide
  have h3 : (65535 : UInt32).toNat = 65535 := by decide
  rw [h2, h3, e]
  unfold add1c
  split
  · rw [Nat.mod_eq_of_lt (a := V + 1) (by omega)]
    rw [show (V + 1) / 2 ^ 16 = 0 from Nat.div_eq_of_lt (by omega)]
    omega
  · have : V = 65535 := by omega
    subst this
    decide

/-- **TTL decrement (RFC 1624 §1 use case).** For TTL at least 1 the updated header
verifies (the source forwards it when the new TTL is not 0, and drops it otherwise).
`pre ++ (ttl * 256 + proto) :: post` are the header words other than the checksum. -/
theorem decrementTtl_verifies (pre post : List Nat) (hpre : Words16 pre) (hpost : Words16 post)
    (ttl proto : Nat) (ht : 1 ≤ ttl) (ht' : ttl < 256) (hp : proto < 256)
    (check : UInt8 × UInt8) (hv : be16 check = checksum (pre ++ (ttl * 256 + proto) :: post)) :
    verifies (be16 (decrementTtlCheck check) :: (pre ++ ((ttl - 1) * 256 + proto) :: post)) = true := by
  have hq : Words16 (pre ++ (ttl * 256 + proto) :: post) := by
    intro w hw
    simp only [List.mem_append, List.mem_cons] at hw
    rcases hw with hw | hw | hw
    · exact hpre w hw
    · omega
    · exact hpost w hw
  have hq' := words16_append hq ((ttl - 1) * 256 + proto) (by omega)
  have hb := be16_lt check
  rw [verifies_field_iff _ hq' _ (by rw [decrementTtlCheck_be16]; unfold add1c; split <;> omega),
    decrementTtlCheck_be16]
  simp only [checksum, onesSum_eq_norm _ hq, List.sum_append, List.sum_cons] at hv ⊢
  obtain ⟨n1, n2, n3⟩ := norm_spec (pre.sum + (ttl * 256 + proto + post.sum))
  generalize norm (pre.sum + (ttl * 256 + proto + post.sum)) = n at *
  generalize be16 check = N at *
  unfold add1c cpl at *
  split <;> exact ⟨by omega, by omega⟩

/-! ## GUE outer checksum -/

theorem sum_map_cpl (l : List Nat) (h : Words16 l) :
    (l.map cpl).sum + l.sum = 65535 * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : x < 65536 := h x (by simp)
    have := ih (fun w hw => h w (by simp [hw]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, cpl]
    omega

/-- **GUE outer checksum, exactly.** For any encapsulated packet, Katran's outer UDP
field passes the RFC 1071 check iff the inner pseudo-header words and the inner segment
words together sum to 0 modulo `0xFFFF`. `hu` holds for every real UDP header, whose
length field is at least 8. The congruence is the inner segment's own checksum check up
to the all-zero case, which `gueCsum_verifies_iff_inner` rules out. -/
theorem gueCsum_verifies_iff (outerPseudo udpHdr innerHdr innerPseudo innerSeg : List Nat)
    (h1 : Words16 outerPseudo) (h2 : Words16 udpHdr) (h3 : Words16 innerHdr)
    (h4 : Words16 innerPseudo) (h5 : Words16 innerSeg) (hu : udpHdr.sum ≠ 0) :
    verifies (gueCsum outerPseudo udpHdr innerHdr innerPseudo ::
        (outerPseudo ++ udpHdr ++ innerHdr ++ innerSeg)) = true ↔
      (innerPseudo.sum + innerSeg.sum) % 65535 = 0 := by
  have hall : Words16 (outerPseudo ++ udpHdr ++ innerHdr ++ innerSeg) := by
    intro w hw; simp only [List.mem_append] at hw
    rcases hw with ((hw | hw) | hw) | hw
    · exact h1 w hw
    · exact h2 w hw
    · exact h3 w hw
    · exact h5 w hw
  have hk : gueCsum outerPseudo udpHdr innerHdr innerPseudo < 65536 := by
    unfold gueCsum cpl; omega
  rw [verifies_field_iff _ hall _ hk]
  have hc := sum_map_cpl innerPseudo h4
  simp only [gueCsum, List.sum_append]
  obtain ⟨n1, n2, n3⟩ := norm_spec (65535 + (innerPseudo.map cpl).sum + innerHdr.sum +
    udpHdr.sum + outerPseudo.sum)
  generalize norm (65535 + (innerPseudo.map cpl).sum + innerHdr.sum + udpHdr.sum +
    outerPseudo.sum) = n at *
  unfold cpl
  constructor
  · intro hv; omega
  · intro hv; exact ⟨by omega, by omega⟩

/-- **GUE outer checksum against the inner one.** For an inner segment that is not
all-zero under its pseudo-header (every real segment: the pseudo-header carries a nonzero
protocol), Katran's outer field passes the RFC 1071 check iff the inner segment itself
does. The outer field is therefore right exactly when the inner segment carries a checksum
covering its own pseudo-header, and wrong otherwise: an ICMPv4 error, whose checksum
covers no pseudo-header (K4); an inner UDP/IPv4 datagram sent with checksum 0 ("no
checksum", RFC 768, K6); or an inner segment whose checksum is already wrong. -/
theorem gueCsum_verifies_iff_inner (outerPseudo udpHdr innerHdr innerPseudo innerSeg : List Nat)
    (h1 : Words16 outerPseudo) (h2 : Words16 udpHdr) (h3 : Words16 innerHdr)
    (h4 : Words16 innerPseudo) (h5 : Words16 innerSeg) (hu : udpHdr.sum ≠ 0)
    (hnz : innerPseudo.sum + innerSeg.sum ≠ 0) :
    verifies (gueCsum outerPseudo udpHdr innerHdr innerPseudo ::
        (outerPseudo ++ udpHdr ++ innerHdr ++ innerSeg)) = true ↔
      verifies (innerPseudo ++ innerSeg) = true := by
  have h45 : Words16 (innerPseudo ++ innerSeg) := by
    intro w hw; rcases List.mem_append.mp hw with hw | hw
    · exact h4 w hw
    · exact h5 w hw
  rw [gueCsum_verifies_iff _ _ _ _ _ h1 h2 h3 h4 h5 hu, verifies_iff _ h45, List.sum_append]
  constructor
  · intro hv; exact ⟨by omega, by omega⟩
  · intro hv; omega

/-- **GUE (RFC 1071) when the inner checksum covers the inner pseudo-header.** If the
inner segment verifies under its own pseudo-header (a TCP or UDP segment with a correct
checksum, or an ICMPv6 message), Katran's outer field is the RFC 1071 checksum of the outer
pseudo-header, UDP header, inner IP header and inner segment. `hu` holds for every real
UDP header, whose length field is at least 8; `omega` uses it to rule out an all-zero
outer packet, where the two sides would differ in zeroness. RFC 768's zero-to-`0xFFFF`
mapping is not applied (`gue_zero_witness`). -/
theorem gueCsum_eq_checksum (outerPseudo udpHdr innerHdr innerPseudo innerSeg : List Nat)
    (h1 : Words16 outerPseudo) (h2 : Words16 udpHdr) (h3 : Words16 innerHdr)
    (h4 : Words16 innerPseudo) (h5 : Words16 innerSeg) (hu : udpHdr.sum ≠ 0)
    (hvalid : verifies (innerPseudo ++ innerSeg) = true) :
    gueCsum outerPseudo udpHdr innerHdr innerPseudo =
      checksum (outerPseudo ++ udpHdr ++ innerHdr ++ innerSeg) := by
  have h45 : Words16 (innerPseudo ++ innerSeg) := by
    intro w hw; simp only [List.mem_append] at hw; rcases hw with hw | hw
    · exact h4 w hw
    · exact h5 w hw
  have hall : Words16 (outerPseudo ++ udpHdr ++ innerHdr ++ innerSeg) := by
    intro w hw; simp only [List.mem_append] at hw
    rcases hw with ((hw | hw) | hw) | hw
    · exact h1 w hw
    · exact h2 w hw
    · exact h3 w hw
    · exact h5 w hw
  rw [verifies_iff _ h45] at hvalid
  have hc := sum_map_cpl innerPseudo h4
  simp only [gueCsum, checksum, onesSum_eq_norm _ hall, List.sum_append] at hvalid ⊢
  congr 1
  rw [norm_eq_norm_iff]
  refine ⟨Or.inr ⟨by omega, by omega⟩, ?_⟩
  have he : (innerPseudo.map cpl).sum = 65535 * innerPseudo.length - innerPseudo.sum := by omega
  rw [he]
  have hle : innerPseudo.sum ≤ 65535 * innerPseudo.length := by omega
  omega

/-- **GUE outer checksum of an ICMPv4 error (divergence K4).** An ICMPv4 message's
checksum covers only the message, so a valid one's words sum to 0 modulo `0xFFFF` on their
own. Katran still removes an inner pseudo-header, so the outer field verifies iff that
pseudo-header's words also sum to 0 modulo `0xFFFF`. -/
theorem gueCsum_icmp_verifies_iff (outerPseudo udpHdr innerHdr innerPseudo innerSeg : List Nat)
    (h1 : Words16 outerPseudo) (h2 : Words16 udpHdr) (h3 : Words16 innerHdr)
    (h4 : Words16 innerPseudo) (h5 : Words16 innerSeg) (hu : udpHdr.sum ≠ 0)
    (hicmp : verifies innerSeg = true) :
    verifies (gueCsum outerPseudo udpHdr innerHdr innerPseudo ::
        (outerPseudo ++ udpHdr ++ innerHdr ++ innerSeg)) = true ↔
      innerPseudo.sum % 65535 = 0 := by
  rw [verifies_iff _ h5] at hicmp
  rw [gueCsum_verifies_iff _ _ _ _ _ h1 h2 h3 h4 h5 hu]
  constructor
  · intro hv; omega
  · intro hv; omega

end RfcCsum.Relation
