/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

/-!
# 16-bit ones' complement sums and checksums

RFC 1071 specifies the end-around-carry sum of 16-bit words, its complement as a
checksum, and verification by an all-ones sum. The natural number representation
distinguishes positive zero (`0`) and negative zero (`0xFFFF`). Normalization
maps zero to zero and maps positive sums into `1 .. 0xFFFF` while preserving the
residue modulo `0xFFFF`.

The checksum update laws compare RFC 1624 and the earlier RFC 1141 formula to
recomputation. The executable operations take natural numbers. Their 16-bit
interpretation applies to inputs in the stated word ranges.

Copied from the Internet checksum specification in the formal-math formalization
of RFC 1071, RFC 1141, and RFC 1624.
-/

@[expose] public section

namespace Cslib.CodingTheory.OnesComplement

/-- The canonical ones' complement representative of a deferred-carry sum. -/
def normalize (x : Nat) : Nat := if x = 0 then 0 else (x - 1) % 65535 + 1

/-- Add two 16-bit words with one end-around carry (RFC 1071 §1). -/
def add (a b : Nat) : Nat := if a + b < 65536 then a + b else a + b - 65535

/-- The ones' complement sum of a list of 16-bit words (RFC 1071 §1). -/
def sum (ws : List Nat) : Nat := ws.foldl add 0

/-- The bitwise complement of a 16-bit word. -/
def complement (x : Nat) : Nat := 65535 - x

/-- Complement the ones' complement sum of the covered words.
The sender supplies the checksum field as zero or omits it (RFC 1071 §1). -/
def checksum (ws : List Nat) : Nat := complement (sum ws)

/-- Check whether the ones' complement sum of the covered words, including the checksum field,
is all ones (RFC 1071 §1). -/
def verifies (ws : List Nat) : Bool := sum ws == 65535

/-- Every element of the list is a 16-bit word. -/
def Words16 (ws : List Nat) : Prop := ∀ w ∈ ws, w < 65536

/-- Swap the two octets of a 16-bit word. -/
def swapBytes (x : Nat) : Nat := (x % 256) * 256 + x / 256

/-- Fold the bits above bit 15 into the low 16 bits once (RFC 1071 §2(C)). -/
def foldCarry (x : Nat) : Nat := x % 65536 + x / 65536

/-- Update a checksum after replacing word `m` by `m'`, using RFC 1624 §3 (Equation 3). -/
def updateChecksum (hc m m' : Nat) : Nat := complement (add (add (complement hc) (complement m)) m')

/-- Update a checksum after replacing word `m` by `m'`, using the legacy RFC 1141 formula
(RFC 1624 §2, Equation 2). Its zero cases are characterized by `updateChecksumLegacy_vs_checksum`. -/
def updateChecksumLegacy (hc m m' : Nat) : Nat := add (add hc m) (complement m')

/-- Normalizing a natural number gives a 16-bit value. -/
theorem normalize_lt (x : Nat) : normalize x < 65536 := by unfold normalize; split <;> omega

/-- The normalized representative is positive zero exactly for an input of zero. -/
theorem normalize_eq_zero_iff (x : Nat) : normalize x = 0 ↔ x = 0 := by
  unfold normalize; split <;> (constructor <;> intro <;> omega)

/-- Normalization preserves the residue modulo `0xFFFF`. -/
theorem normalize_mod (x : Nat) : normalize x % 65535 = x % 65535 := by unfold normalize; split <;> omega

/-- Every 16-bit word is already normalized. -/
theorem normalize_of_le (x : Nat) (h : x ≤ 65535) : normalize x = x := by unfold normalize; split <;> omega

/-- The left addend can be normalized before addition and final normalization. -/
theorem normalize_normalize_add (x y : Nat) : normalize (normalize x + y) = normalize (x + y) := by
  unfold normalize; split <;> split <;> split <;> omega

/-- The normalized value fits in 16 bits, has the original residue modulo `0xFFFF`, and
is positive whenever the input is nonzero. -/
theorem normalize_spec (x : Nat) :
    normalize x < 65536 ∧ normalize x % 65535 = x % 65535 ∧
      ((x = 0 ∧ normalize x = 0) ∨ (x ≠ 0 ∧ 1 ≤ normalize x)) := by
  refine ⟨normalize_lt x, ?_, ?_⟩
  · unfold normalize; split <;> omega
  · unfold normalize
    split
    · next hx => exact Or.inl ⟨hx, rfl⟩
    · next hx => exact Or.inr ⟨hx, by omega⟩

/-- The normalized value is zero for zero and otherwise is the unique value in `[1, 0xFFFF]`
with the original residue modulo `0xFFFF`. -/
theorem normalize_eq_iff (x y : Nat) :
    normalize x = y ↔ (x = 0 ∧ y = 0) ∨ (x ≠ 0 ∧ 1 ≤ y ∧ y ≤ 65535 ∧ y % 65535 = x % 65535) := by
  unfold normalize
  split
  · next hx =>
    constructor
    · intro hy; exact Or.inl ⟨hx, hy.symm⟩
    · intro hy; rcases hy with ⟨_, hy⟩ | ⟨hx', _⟩
      · omega
      · exact absurd hx hx'
  · next hx =>
    constructor
    · intro hy; exact Or.inr ⟨hx, by omega, by omega, by omega⟩
    · intro hy; rcases hy with ⟨hx', _⟩ | ⟨_, h1, h2, h3⟩
      · exact absurd hx' hx
      · omega

/-- For a nonzero input, characterize its normalized value by range and residue. -/
theorem normalize_eq_of_ne_zero (x y : Nat) (hx : x ≠ 0) (h1 : 1 ≤ y) (h2 : y ≤ 65535)
    (hm : y % 65535 = x % 65535) : normalize x = y := by
  rw [normalize_eq_iff]
  exact Or.inr ⟨hx, h1, h2, hm⟩

/-- Two inputs normalize to the same word iff they agree on whether they are zero and
have the same residue modulo `0xFFFF`. -/
theorem normalize_eq_normalize_iff (x y : Nat) :
    normalize x = normalize y ↔ ((x = 0 ∧ y = 0) ∨ (x ≠ 0 ∧ y ≠ 0)) ∧ x % 65535 = y % 65535 := by
  unfold normalize
  split <;> split <;> rename_i hx hy
  · exact ⟨fun _ => ⟨Or.inl ⟨hx, hy⟩, by omega⟩, fun _ => rfl⟩
  · constructor
    · intro h; omega
    · intro h; rcases h.1 with ⟨_, hy'⟩ | ⟨hx', _⟩
      · exact absurd hy' hy
      · exact absurd hx hx'
  · constructor
    · intro h; omega
    · intro h; rcases h.1 with ⟨hx', _⟩ | ⟨_, hy'⟩
      · exact absurd hx' hx
      · exact absurd hy hy'
  · constructor
    · intro h; exact ⟨Or.inr ⟨hx, hy⟩, by omega⟩
    · intro h; have := h.2; omega

/-- For two 16-bit words, one end-around carry gives the normalized ordinary sum. -/
theorem add_eq_normalize (a b : Nat) (ha : a < 65536) (hb : b < 65536) :
    add a b = normalize (a + b) := by
  unfold add normalize; split <;> split <;> omega

/-- Fold end-around addition over 16-bit words from a normalized accumulator. This gives the
normalized ordinary sum of the original accumulator and the words. -/
theorem foldl_add (ws : List Nat) (h : Words16 ws) (acc : Nat) :
    ws.foldl add (normalize acc) = normalize (acc + ws.sum) := by
  induction ws generalizing acc with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons, List.sum_cons]
    have hw : w < 65536 := h w (by simp)
    rw [add_eq_normalize _ _ (normalize_lt acc) hw, normalize_normalize_add,
      ih (fun x hx => h x (by simp [hx])) (acc + w)]
    congr 1
    omega

/-- For a list of 16-bit words, carries can be deferred to the end of the sum (RFC 1071 §2(C)). -/
theorem sum_eq_normalize (ws : List Nat) (h : Words16 ws) : sum ws = normalize ws.sum := by
  have := foldl_add ws h 0
  simpa [normalize, sum] using this

/-- The ones' complement sum of 16-bit words is also a 16-bit word. -/
theorem sum_lt (ws : List Nat) (h : Words16 ws) : sum ws < 65536 := by
  rw [sum_eq_normalize ws h]; exact normalize_lt _

/-- Permuting a list of 16-bit words preserves their ones' complement sum (RFC 1071 §2(A)). -/
theorem sum_perm {ws vs : List Nat} (h : Words16 ws) (p : ws.Perm vs) :
    sum ws = sum vs := by
  have hv : Words16 vs := fun w hw => h w (p.mem_iff.mpr hw)
  rw [sum_eq_normalize ws h, sum_eq_normalize vs hv, p.sum_nat]

/-- Two groups of 16-bit words may be summed separately and combined with end-around addition (RFC 1071 §2(A)). -/
theorem sum_append (a b : List Nat) (ha : Words16 a) (hb : Words16 b) :
    sum (a ++ b) = add (sum a) (sum b) := by
  have hab : Words16 (a ++ b) := by
    intro w hw; simp only [List.mem_append] at hw; rcases hw with hw | hw
    · exact ha w hw
    · exact hb w hw
  rw [sum_eq_normalize _ hab, sum_eq_normalize _ ha, sum_eq_normalize _ hb,
    add_eq_normalize _ _ (normalize_lt _) (normalize_lt _), List.sum_append,
    normalize_normalize_add a.sum (normalize b.sum), Nat.add_comm a.sum (normalize b.sum),
    normalize_normalize_add b.sum a.sum, Nat.add_comm b.sum a.sum]

/-- For lists of 16-bit words, a sum can be split between octets `j` and `k` of the same word. Put `[j, 0]` in
the first group and `[0, k]` in the second to preserve byte positions (RFC 1071 §2(A), example 3). -/
theorem sum_split_word (a b : List Nat) (j k : Nat) (ha : Words16 a) (hb : Words16 b)
    (hj : j < 256) (hk : k < 256) :
    sum (a ++ (j * 256 + k) :: b) =
      add (sum (a ++ [j * 256])) (sum (k :: b)) := by
  have hl : Words16 (a ++ [j * 256]) := by
    intro w hw; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | rfl
    · exact ha w hw
    · omega
  have hr : Words16 (k :: b) := by
    intro w hw; simp only [List.mem_cons] at hw
    rcases hw with rfl | hw
    · omega
    · exact hb w hw
  have hall : Words16 (a ++ (j * 256 + k) :: b) := by
    intro w hw; simp only [List.mem_append, List.mem_cons] at hw
    rcases hw with hw | rfl | hw
    · exact ha w hw
    · omega
    · exact hb w hw
  have hlr : Words16 ((a ++ [j * 256]) ++ (k :: b)) := by
    intro w hw; rcases List.mem_append.mp hw with hw | hw
    · exact hl w hw
    · exact hr w hw
  rw [← sum_append _ _ hl hr, sum_eq_normalize _ hall, sum_eq_normalize _ hlr]
  congr 1
  simp only [List.sum_append, List.sum_cons, List.sum_nil]
  omega

/-- Swapping the octets commutes with end-around addition of two 16-bit words. -/
theorem add_swapBytes (a b : Nat) (ha : a < 65536) (hb : b < 65536) :
    swapBytes (add a b) = add (swapBytes a) (swapBytes b) := by
  unfold swapBytes add; split <;> split <;> omega

/-- Swapping octets preserves the 16-bit bound. -/
theorem swapBytes_lt (x : Nat) (h : x < 65536) : swapBytes x < 65536 := by unfold swapBytes; omega

/-- Swapping octets twice recovers the original 16-bit word. -/
theorem swapBytes_swapBytes (x : Nat) (h : x < 65536) : swapBytes (swapBytes x) = x := by
  unfold swapBytes; omega

private theorem foldl_add_swapBytes (ws : List Nat) (h : Words16 ws) (acc : Nat) (hacc : acc < 65536) :
    (ws.map swapBytes).foldl add (swapBytes acc) = swapBytes (ws.foldl add acc) := by
  induction ws generalizing acc with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hw : w < 65536 := h w (by simp)
    rw [← add_swapBytes _ _ hacc hw]
    apply ih (fun x hx => h x (by simp [hx]))
    unfold add; split <;> omega

/-- Summing byte-swapped 16-bit words gives the byte-swapped sum (RFC 1071 §2(B)). -/
theorem sum_swapBytes (ws : List Nat) (h : Words16 ws) :
    sum (ws.map swapBytes) = swapBytes (sum ws) := by
  have := foldl_add_swapBytes ws h 0 (by omega)
  simpa [sum, swapBytes] using this

/-- The checksum always fits in 16 bits. -/
theorem checksum_lt (ws : List Nat) : checksum ws < 65536 := by
  unfold checksum complement; omega

/-- A 16-bit word list verifies iff its ordinary sum is a nonzero multiple of `0xFFFF`. -/
theorem verifies_iff (ws : List Nat) (h : Words16 ws) :
    verifies ws = true ↔ ws.sum ≠ 0 ∧ ws.sum % 65535 = 0 := by
  simp only [verifies, beq_iff_eq, sum_eq_normalize ws h]
  unfold normalize
  split <;> rename_i hs
  · exact ⟨fun h0 => absurd h0 (by omega), fun h0 => absurd hs h0.1⟩
  · exact ⟨fun h0 => ⟨hs, by omega⟩, fun h0 => by omega⟩

/-- Prepending the checksum to a list of 16-bit words gives a word list that verifies (RFC 1071 §1). -/
theorem verifies_checksum (ws : List Nat) (h : Words16 ws) :
    verifies (checksum ws :: ws) = true := by
  have hc : Words16 (checksum ws :: ws) := by
    intro w hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact checksum_lt ws
    · exact h w hw
  rw [verifies_iff _ hc]
  simp only [List.sum_cons, checksum, complement, sum_eq_normalize ws h]
  unfold normalize
  split <;> exact ⟨by omega, by omega⟩

/-- A candidate 16-bit field verifies against a list of 16-bit words iff its value plus the ordinary data sum is a nonzero
multiple of `0xFFFF`. Both zero representations verify for a nonzero data sum divisible by `0xFFFF`. -/
theorem verifies_field_iff (ws : List Nat) (h : Words16 ws) (c : Nat) (hc : c < 65536) :
    verifies (c :: ws) = true ↔
      c + ws.sum ≠ 0 ∧ (c + ws.sum) % 65535 = 0 := by
  have hcw : Words16 (c :: ws) := by
    intro w hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact hc
    · exact h w hw
  rw [verifies_iff _ hcw]
  simp

private theorem words16_replace {pre post : List Nat} {m : Nat} (h : Words16 (pre ++ m :: post))
    (m' : Nat) (hm' : m' < 65536) : Words16 (pre ++ m' :: post) := by
  intro w hw
  simp only [List.mem_append, List.mem_cons] at hw
  rcases hw with hw | rfl | hw
  · exact h w (by simp [hw])
  · exact hm'
  · exact h w (by simp [hw])

/-- For a list of 16-bit words, with the replacement word also fitting in 16 bits, the RFC 1624 update agrees with the recomputed checksum when the new ordinary sum is nonzero. -/
theorem updateChecksum_eq_checksum (pre post : List Nat) (m m' : Nat)
    (h : Words16 (pre ++ m :: post)) (hm' : m' < 65536)
    (hne : (pre ++ m' :: post).sum ≠ 0) :
    updateChecksum (checksum (pre ++ m :: post)) m m' = checksum (pre ++ m' :: post) := by
  have h' := words16_replace h m' hm'
  have hm : m < 65536 := h m (by simp)
  simp only [updateChecksum, checksum, sum_eq_normalize _ h, sum_eq_normalize _ h']
  simp only [List.sum_append, List.sum_cons] at hne ⊢
  obtain ⟨n1, n2, n3⟩ := normalize_spec (pre.sum + (m + post.sum))
  obtain ⟨k1, k2, k3⟩ := normalize_spec (pre.sum + (m' + post.sum))
  generalize normalize (pre.sum + (m + post.sum)) = n at *
  generalize normalize (pre.sum + (m' + post.sum)) = k at *
  have e : complement (complement n) = n := by unfold complement; omega
  rw [e, add_eq_normalize _ _ n1 (by unfold complement; omega),
    add_eq_normalize _ _ (normalize_lt _) hm', normalize_normalize_add]
  have : normalize (n + complement m + m') = k :=
    normalize_eq_of_ne_zero _ _ (by unfold complement; omega) (by omega) (by omega) (by unfold complement; omega)
  rw [this]

/-- For an all-zero replacement list of 16-bit words, with the replacement word also fitting in 16 bits, the RFC 1624 update returns positive zero while
recomputation returns negative zero (`0xFFFF`). -/
theorem updateChecksum_all_zero (pre post : List Nat) (m m' : Nat)
    (h : Words16 (pre ++ m :: post)) (hm' : m' < 65536)
    (hz : (pre ++ m' :: post).sum = 0) :
    updateChecksum (checksum (pre ++ m :: post)) m m' = 0 ∧ checksum (pre ++ m' :: post) = 65535 := by
  have h' := words16_replace h m' hm'
  have hm : m < 65536 := h m (by simp)
  simp only [updateChecksum, checksum, sum_eq_normalize _ h, sum_eq_normalize _ h']
  simp only [List.sum_append, List.sum_cons] at hz ⊢
  obtain ⟨n1, n2, n3⟩ := normalize_spec (pre.sum + (m + post.sum))
  obtain ⟨k1, k2, k3⟩ := normalize_spec (pre.sum + (m' + post.sum))
  generalize normalize (pre.sum + (m + post.sum)) = n at *
  generalize normalize (pre.sum + (m' + post.sum)) = k at *
  have e : complement (complement n) = n := by unfold complement; omega
  rw [e, add_eq_normalize _ _ n1 (by unfold complement; omega),
    add_eq_normalize _ _ (normalize_lt _) hm', normalize_normalize_add]
  have : normalize (n + complement m + m') = 65535 :=
    normalize_eq_of_ne_zero _ _ (by unfold complement; omega) (by omega) (by omega) (by unfold complement; omega)
  rw [this]
  refine ⟨by unfold complement; omega, by unfold complement; omega⟩

/-- For lists of 16-bit words, the legacy RFC 1141 update agrees with a nonzero recomputed checksum. If recomputation
gives positive zero, the update gives negative zero except when the old checksum and old word are zero and the new word is `65535`. -/
theorem updateChecksumLegacy_vs_checksum (pre post : List Nat) (m m' : Nat)
    (h : Words16 (pre ++ m :: post)) (hm' : m' < 65536) :
    (checksum (pre ++ m' :: post) ≠ 0 →
      updateChecksumLegacy (checksum (pre ++ m :: post)) m m' = checksum (pre ++ m' :: post)) ∧
    (checksum (pre ++ m' :: post) = 0 →
      ¬(checksum (pre ++ m :: post) = 0 ∧ m = 0 ∧ m' = 65535) →
      updateChecksumLegacy (checksum (pre ++ m :: post)) m m' = 65535) := by
  have h' := words16_replace h m' hm'
  have hm : m < 65536 := h m (by simp)
  simp only [updateChecksumLegacy, checksum, sum_eq_normalize _ h, sum_eq_normalize _ h']
  simp only [List.sum_append, List.sum_cons]
  obtain ⟨n1, n2, n3⟩ := normalize_spec (pre.sum + (m + post.sum))
  obtain ⟨k1, k2, k3⟩ := normalize_spec (pre.sum + (m' + post.sum))
  rw [add_eq_normalize _ _ (by unfold complement; omega) hm,
    add_eq_normalize _ _ (normalize_lt _) (by unfold complement; omega), normalize_normalize_add]
  generalize normalize (pre.sum + (m + post.sum)) = n at *
  generalize normalize (pre.sum + (m' + post.sum)) = k at *
  unfold complement
  constructor
  · intro hne
    exact normalize_eq_of_ne_zero _ _ (by omega) (by omega) (by omega) (by omega)
  · intro hz hdeg
    rcases Decidable.not_and_iff_or_not.mp hdeg with h1 | h1 <;> clear hdeg
    · exact normalize_eq_of_ne_zero _ _ (by omega) (by omega) (by omega) (by omega)
    · rcases Decidable.not_and_iff_or_not.mp h1 with h2 | h2 <;> clear h1
      · exact normalize_eq_of_ne_zero _ _ (by omega) (by omega) (by omega) (by omega)
      · exact normalize_eq_of_ne_zero _ _ (by omega) (by omega) (by omega) (by omega)

end Cslib.CodingTheory.OnesComplement
