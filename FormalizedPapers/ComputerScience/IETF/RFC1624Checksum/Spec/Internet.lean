/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# The Internet checksum (RFC 1071, RFC 1624, RFC 1141)

Words are natural numbers below `2^16`. RFC 1071 §1 pairs adjacent octets into 16-bit
integers (the first octet is the high-order one), sums them in one's complement
arithmetic (end-around carry), and stores the complement of the sum. A receiver sums
every word, the checksum field included, and accepts when the result is all ones (-0).

`norm x` is the canonical one's complement value of a plain sum `x`: 0 only when
`x = 0`, otherwise the number in `1 .. 0xFFFF` congruent to `x` modulo `0xFFFF`.
`onesSum_eq_norm` shows that end-around carry addition computes exactly this, which is
RFC 1071 §2(C) (carries may be deferred and folded in at the end).
-/

namespace RfcCsum.Spec

/-- Canonical one's complement representative of a plain (deferred-carry) sum. -/
def norm (x : Nat) : Nat := if x = 0 then 0 else (x - 1) % 65535 + 1

/-- RFC 1071 §1: one's complement addition of two 16-bit words, with end-around carry. -/
def add1c (a b : Nat) : Nat := if a + b < 65536 then a + b else a + b - 65535

/-- RFC 1071 §1 step (1): the one's complement sum of a sequence of 16-bit words. -/
def onesSum (ws : List Nat) : Nat := ws.foldl add1c 0

/-- One's complement (bitwise NOT) of a 16-bit word. -/
def cpl (x : Nat) : Nat := 65535 - x

/-- RFC 1071 §1 step (2): the checksum is the complement of the one's complement sum of
the covered words, computed with the checksum field itself set to zero (and therefore
omitted here). -/
def checksum (ws : List Nat) : Nat := cpl (onesSum ws)

/-- RFC 1071 §1 step (3): a receiver sums the covered words *including* the checksum
field and accepts iff the result is all one bits. -/
def verifies (ws : List Nat) : Bool := onesSum ws == 65535

/-- Every element is a 16-bit word. -/
def Words16 (ws : List Nat) : Prop := ∀ w ∈ ws, w < 65536

/-- RFC 1071 §1: adjacent octets are paired into 16-bit integers, the first octet high;
an odd final octet is padded on the right with a zero octet (RFC 768, RFC 9293 §3.1). -/
def words : List UInt8 → List Nat
  | [] => []
  | [a] => [a.toNat * 256]
  | a :: b :: rest => (a.toNat * 256 + b.toNat) :: words rest

/-- Swap the two octets of a 16-bit word: the value a little-endian load of a
big-endian word yields. -/
def swap16 (x : Nat) : Nat := (x % 256) * 256 + x / 256

/-- RFC 1071 §2(C): one fold of the carries above bit 15 back into the low 16 bits. -/
def fold16 (x : Nat) : Nat := x % 65536 + x / 65536

/-! ## RFC 1624 incremental update -/

/-- RFC 1624 §3 [Eqn. 3]: `HC' = ~(~HC + ~m + m')`, all additions one's complement. -/
def eqn3 (hc m m' : Nat) : Nat := cpl (add1c (add1c (cpl hc) (cpl m)) m')

/-- RFC 1141, quoted as RFC 1624 §2 [Eqn. 2]: `HC' = HC + m + ~m'`. RFC 1624 §3 shows it
yields -0 (0xFFFF) where recomputation yields +0. -/
def eqn2 (hc m m' : Nat) : Nat := add1c (add1c hc m) (cpl m')

/-! ## Basic facts -/

/-- Bit `i` of `2^n - 1` (core's `Nat.testBit_two_pow_sub_one` goes through
`Classical.choice`; this induction does not). -/
theorem testBit_two_pow_sub_one (n i : Nat) : (2 ^ n - 1).testBit i = decide (i < n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    cases i with
    | zero =>
      have h2 : (2 ^ (n + 1) - 1) % 2 = 1 := by rw [Nat.pow_succ]; omega
      rw [Nat.testBit_zero, h2]
      simp
    | succ i =>
      have hd : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by rw [Nat.pow_succ]; omega
      rw [Nat.testBit_succ, hd, ih]
      simp [Nat.succ_lt_succ_iff]

/-- `x ^^^ (2^n - 1) = 2^n - 1 - x` below `2^n`, by bit recursion (core proves its
`BitVec.toNat_not` through `Classical.choice`; this does not). -/
theorem xor_two_pow_sub_one : ∀ (n x : Nat), x < 2 ^ n → x ^^^ (2 ^ n - 1) = 2 ^ n - 1 - x := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have : x = 0 := by omega
    subst this
    simp
  | succ n ih =>
    intro x hx
    have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hq : x / 2 < 2 ^ n := by rw [Nat.pow_succ] at hx; omega
    have ihq := ih (x / 2) hq
    have hhalf : (x ^^^ (2 ^ (n + 1) - 1)) / 2 = 2 ^ n - 1 - x / 2 := by
      rw [Nat.xor_div_two, show (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 by rw [Nat.pow_succ]; omega, ihq]
    have hmod : (x ^^^ (2 ^ (n + 1) - 1)) % 2 = 1 - x % 2 := by
      have h1 : (2 ^ (n + 1) - 1) % 2 = 1 := by rw [Nat.pow_succ]; omega
      rw [Nat.xor_mod_two_pow (n := 1)] at *
      simp only [Nat.pow_one] at *
      rw [h1]
      have : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases this with h | h <;> rw [h] <;> decide
    generalize hy : x ^^^ (2 ^ (n + 1) - 1) = y at hhalf hmod ⊢
    have hdm := Nat.div_add_mod y 2
    have h2 : (2 : Nat) ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    omega

/-- The 64-bit complement on naturals (core's `UInt64.toNat_not` goes through
`Classical.choice`). -/
theorem u64_not_toNat (c : UInt64) : (~~~c).toNat = 2 ^ 64 - 1 - c.toNat := by
  show (~~~c).toBitVec.toNat = _
  rw [show (~~~c).toBitVec = ~~~ c.toBitVec from rfl, BitVec.not_def, BitVec.toNat_xor,
    BitVec.toNat_allOnes, Nat.xor_comm, xor_two_pow_sub_one 64 _ (by exact c.toBitVec.isLt)]
  rfl

/-- The 32-bit complement on naturals (core's `UInt32.toNat_not` goes through
`Classical.choice`). -/
theorem u32_not_toNat (c : UInt32) : (~~~c).toNat = 2 ^ 32 - 1 - c.toNat := by
  show (~~~c).toBitVec.toNat = _
  rw [show (~~~c).toBitVec = ~~~ c.toBitVec from rfl, BitVec.not_def, BitVec.toNat_xor,
    BitVec.toNat_allOnes, Nat.xor_comm, xor_two_pow_sub_one 32 _ (by exact c.toBitVec.isLt)]
  rfl

/-- `x &&& (2^n - 1) = x % 2^n`, bit by bit. -/
theorem and_mask (x n : Nat) : x &&& (2 ^ n - 1) = x % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]

theorem norm_lt (x : Nat) : norm x < 65536 := by unfold norm; split <;> omega

/-- Constructive case split of a negated conjunction (omega would go through
`Classical.choice` on the hypothesis itself). -/
theorem not_and_or {p q : Prop} [Decidable p] (h : ¬(p ∧ q)) : ¬p ∨ ¬q :=
  if hp : p then Or.inr (fun hq => h ⟨hp, hq⟩) else Or.inl hp

theorem norm_eq_zero_iff (x : Nat) : norm x = 0 ↔ x = 0 := by
  unfold norm; split <;> (constructor <;> intro <;> omega)

theorem norm_mod (x : Nat) : norm x % 65535 = x % 65535 := by unfold norm; split <;> omega

theorem norm_of_le (x : Nat) (h : x ≤ 65535) : norm x = x := by unfold norm; split <;> omega

theorem norm_norm_add (x y : Nat) : norm (norm x + y) = norm (x + y) := by
  unfold norm; split <;> split <;> split <;> omega

theorem norm_spec (x : Nat) :
    norm x < 65536 ∧ norm x % 65535 = x % 65535 ∧
      ((x = 0 ∧ norm x = 0) ∨ (x ≠ 0 ∧ 1 ≤ norm x)) := by
  refine ⟨norm_lt x, ?_, ?_⟩
  · unfold norm; split <;> omega
  · unfold norm
    split
    · next hx => exact Or.inl ⟨hx, rfl⟩
    · next hx => exact Or.inr ⟨hx, by omega⟩

/-- `norm x` is the unique value in `{0} ∪ [1, 0xFFFF]` congruent to `x` that is zero
exactly when `x` is. -/
theorem norm_eq_iff (x y : Nat) :
    norm x = y ↔ (x = 0 ∧ y = 0) ∨ (x ≠ 0 ∧ 1 ≤ y ∧ y ≤ 65535 ∧ y % 65535 = x % 65535) := by
  unfold norm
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

/-- `norm x = y` for a nonzero `x`, without unfolding `norm`. -/
theorem norm_eq_of_pos (x y : Nat) (hx : x ≠ 0) (h1 : 1 ≤ y) (h2 : y ≤ 65535)
    (hm : y % 65535 = x % 65535) : norm x = y := by
  rw [norm_eq_iff]
  exact Or.inr ⟨hx, h1, h2, hm⟩

/-- Two plain sums have the same canonical value iff both are zero or neither is and they
agree modulo `0xFFFF`. -/
theorem norm_eq_norm_iff (x y : Nat) :
    norm x = norm y ↔ ((x = 0 ∧ y = 0) ∨ (x ≠ 0 ∧ y ≠ 0)) ∧ x % 65535 = y % 65535 := by
  unfold norm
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

theorem add1c_eq_norm (a b : Nat) (ha : a < 65536) (hb : b < 65536) :
    add1c a b = norm (a + b) := by
  unfold add1c norm; split <;> split <;> omega

theorem foldl_add1c (ws : List Nat) (h : Words16 ws) (acc : Nat) :
    ws.foldl add1c (norm acc) = norm (acc + ws.sum) := by
  induction ws generalizing acc with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons, List.sum_cons]
    have hw : w < 65536 := h w (by simp)
    rw [add1c_eq_norm _ _ (norm_lt acc) hw, norm_norm_add,
      ih (fun x hx => h x (by simp [hx])) (acc + w)]
    congr 1
    omega

/-- RFC 1071 §2(C): end-around carry summation equals the deferred-carry sum, folded. -/
theorem onesSum_eq_norm (ws : List Nat) (h : Words16 ws) : onesSum ws = norm ws.sum := by
  have := foldl_add1c ws h 0
  simpa [norm, onesSum] using this

theorem onesSum_lt (ws : List Nat) (h : Words16 ws) : onesSum ws < 65536 := by
  rw [onesSum_eq_norm ws h]; exact norm_lt _

theorem sum_perm {ws vs : List Nat} (p : ws.Perm vs) : ws.sum = vs.sum := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

/-- RFC 1071 §2(A): the sum is independent of the order of the words. -/
theorem onesSum_perm {ws vs : List Nat} (h : Words16 ws) (p : ws.Perm vs) :
    onesSum ws = onesSum vs := by
  have hv : Words16 vs := fun w hw => h w (p.mem_iff.mpr hw)
  rw [onesSum_eq_norm ws h, onesSum_eq_norm vs hv, sum_perm p]

/-- RFC 1071 §2(A): the sum can be split into groups summed separately. -/
theorem onesSum_append (a b : List Nat) (ha : Words16 a) (hb : Words16 b) :
    onesSum (a ++ b) = add1c (onesSum a) (onesSum b) := by
  have hab : Words16 (a ++ b) := by
    intro w hw; simp only [List.mem_append] at hw; rcases hw with hw | hw
    · exact ha w hw
    · exact hb w hw
  rw [onesSum_eq_norm _ hab, onesSum_eq_norm _ ha, onesSum_eq_norm _ hb,
    add1c_eq_norm _ _ (norm_lt _) (norm_lt _), List.sum_append,
    norm_norm_add a.sum (norm b.sum), Nat.add_comm a.sum (norm b.sum),
    norm_norm_add b.sum a.sum, Nat.add_comm b.sum a.sum]

/-- RFC 1071 §2(A), example [3]: a split between the two octets of the word `[J,K]`
sums `[J,0]` with the first group and `[0,K]` with the second ("as long as the even/odd
assignment of bytes is respected"). -/
theorem onesSum_split_odd (a b : List Nat) (j k : Nat) (ha : Words16 a) (hb : Words16 b)
    (hj : j < 256) (hk : k < 256) :
    onesSum (a ++ (j * 256 + k) :: b) =
      add1c (onesSum (a ++ [j * 256])) (onesSum (k :: b)) := by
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
  rw [← onesSum_append _ _ hl hr, onesSum_eq_norm _ hall, onesSum_eq_norm _ hlr]
  congr 1
  simp only [List.sum_append, List.sum_cons, List.sum_nil]
  omega

theorem add1c_swap16 (a b : Nat) (ha : a < 65536) (hb : b < 65536) :
    swap16 (add1c a b) = add1c (swap16 a) (swap16 b) := by
  unfold swap16 add1c; split <;> split <;> omega

theorem swap16_lt (x : Nat) (h : x < 65536) : swap16 x < 65536 := by unfold swap16; omega

theorem swap16_swap16 (x : Nat) (h : x < 65536) : swap16 (swap16 x) = x := by
  unfold swap16; omega

theorem foldl_add1c_swap16 (ws : List Nat) (h : Words16 ws) (acc : Nat) (hacc : acc < 65536) :
    (ws.map swap16).foldl add1c (swap16 acc) = swap16 (ws.foldl add1c acc) := by
  induction ws generalizing acc with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hw : w < 65536 := h w (by simp)
    rw [← add1c_swap16 _ _ hacc hw]
    apply ih (fun x hx => h x (by simp [hx]))
    unfold add1c; split <;> omega

/-- RFC 1071 §2(B): summing byte-swapped words gives the byte-swapped sum, so a
little-endian machine may add words as it loads them and store the result as loaded. -/
theorem onesSum_swap16 (ws : List Nat) (h : Words16 ws) :
    onesSum (ws.map swap16) = swap16 (onesSum ws) := by
  have := foldl_add1c_swap16 ws h 0 (by omega)
  simpa [onesSum, swap16] using this

theorem checksum_lt (ws : List Nat) : checksum ws < 65536 := by
  unfold checksum cpl; omega

/-- A word list verifies iff its plain sum is nonzero and divisible by `0xFFFF`. -/
theorem verifies_iff (ws : List Nat) (h : Words16 ws) :
    verifies ws = true ↔ ws.sum ≠ 0 ∧ ws.sum % 65535 = 0 := by
  simp only [verifies, beq_iff_eq, onesSum_eq_norm ws h]
  unfold norm
  split <;> rename_i hs
  · exact ⟨fun h0 => absurd h0 (by omega), fun h0 => absurd hs h0.1⟩
  · exact ⟨fun h0 => ⟨hs, by omega⟩, fun h0 => by omega⟩

/-- RFC 1071 §1 steps (2) and (3): a checksum computed over the data verifies. -/
theorem verifies_checksum (ws : List Nat) (h : Words16 ws) :
    verifies (checksum ws :: ws) = true := by
  have hc : Words16 (checksum ws :: ws) := by
    intro w hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact checksum_lt ws
    · exact h w hw
  rw [verifies_iff _ hc]
  simp only [List.sum_cons, checksum, cpl, onesSum_eq_norm ws h]
  unfold norm
  split <;> exact ⟨by omega, by omega⟩

/-- Any 16-bit field congruent to the checksum modulo `0xFFFF` verifies, unless the data and
the field are all zero; in particular both +0 and -0 do when the checksum is a zero. -/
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

/-! ## RFC 1624 against recomputation -/

theorem words16_append {pre post : List Nat} {m : Nat} (h : Words16 (pre ++ m :: post))
    (m' : Nat) (hm' : m' < 65536) : Words16 (pre ++ m' :: post) := by
  intro w hw
  simp only [List.mem_append, List.mem_cons] at hw
  rcases hw with hw | rfl | hw
  · exact h w (by simp [hw])
  · exact hm'
  · exact h w (by simp [hw])

/-- RFC 1624 §3: [Eqn. 3] gives exactly the recomputed checksum whenever the new data is
not all zero. (`pre ++ m :: post` are the covered words; field `m` changes to `m'`.) -/
theorem eqn3_eq_checksum (pre post : List Nat) (m m' : Nat)
    (h : Words16 (pre ++ m :: post)) (hm' : m' < 65536)
    (hne : (pre ++ m' :: post).sum ≠ 0) :
    eqn3 (checksum (pre ++ m :: post)) m m' = checksum (pre ++ m' :: post) := by
  have h' := words16_append h m' hm'
  have hm : m < 65536 := h m (by simp)
  simp only [eqn3, checksum, onesSum_eq_norm _ h, onesSum_eq_norm _ h']
  simp only [List.sum_append, List.sum_cons] at hne ⊢
  obtain ⟨n1, n2, n3⟩ := norm_spec (pre.sum + (m + post.sum))
  obtain ⟨k1, k2, k3⟩ := norm_spec (pre.sum + (m' + post.sum))
  generalize norm (pre.sum + (m + post.sum)) = n at *
  generalize norm (pre.sum + (m' + post.sum)) = k at *
  have e : cpl (cpl n) = n := by unfold cpl; omega
  rw [e, add1c_eq_norm _ _ n1 (by unfold cpl; omega),
    add1c_eq_norm _ _ (norm_lt _) hm', norm_norm_add]
  have : norm (n + cpl m + m') = k :=
    norm_eq_of_pos _ _ (by unfold cpl; omega) (by omega) (by omega) (by unfold cpl; omega)
  rw [this]

/-- RFC 1624 §3: when the new data is all zero, [Eqn. 3] returns +0 while recomputation
returns -0; the only exception to `eqn3_eq_checksum`. -/
theorem eqn3_all_zero (pre post : List Nat) (m m' : Nat)
    (h : Words16 (pre ++ m :: post)) (hm' : m' < 65536)
    (hz : (pre ++ m' :: post).sum = 0) :
    eqn3 (checksum (pre ++ m :: post)) m m' = 0 ∧ checksum (pre ++ m' :: post) = 65535 := by
  have h' := words16_append h m' hm'
  have hm : m < 65536 := h m (by simp)
  simp only [eqn3, checksum, onesSum_eq_norm _ h, onesSum_eq_norm _ h']
  simp only [List.sum_append, List.sum_cons] at hz ⊢
  obtain ⟨n1, n2, n3⟩ := norm_spec (pre.sum + (m + post.sum))
  obtain ⟨k1, k2, k3⟩ := norm_spec (pre.sum + (m' + post.sum))
  generalize norm (pre.sum + (m + post.sum)) = n at *
  generalize norm (pre.sum + (m' + post.sum)) = k at *
  have e : cpl (cpl n) = n := by unfold cpl; omega
  rw [e, add1c_eq_norm _ _ n1 (by unfold cpl; omega),
    add1c_eq_norm _ _ (norm_lt _) hm', norm_norm_add]
  have : norm (n + cpl m + m') = 65535 :=
    norm_eq_of_pos _ _ (by unfold cpl; omega) (by omega) (by omega) (by unfold cpl; omega)
  rw [this]
  refine ⟨by unfold cpl; omega, by unfold cpl; omega⟩

/-- RFC 1624 §3: [Eqn. 2] (RFC 1141) agrees with recomputation except that it yields -0
(0xFFFF) where recomputation yields +0. The one input on which it yields +0 is the
degenerate `HC = 0, m = 0, m' = 0xFFFF`. -/
theorem eqn2_vs_checksum (pre post : List Nat) (m m' : Nat)
    (h : Words16 (pre ++ m :: post)) (hm' : m' < 65536) :
    (checksum (pre ++ m' :: post) ≠ 0 →
      eqn2 (checksum (pre ++ m :: post)) m m' = checksum (pre ++ m' :: post)) ∧
    (checksum (pre ++ m' :: post) = 0 →
      ¬(checksum (pre ++ m :: post) = 0 ∧ m = 0 ∧ m' = 65535) →
      eqn2 (checksum (pre ++ m :: post)) m m' = 65535) := by
  have h' := words16_append h m' hm'
  have hm : m < 65536 := h m (by simp)
  simp only [eqn2, checksum, onesSum_eq_norm _ h, onesSum_eq_norm _ h']
  simp only [List.sum_append, List.sum_cons]
  obtain ⟨n1, n2, n3⟩ := norm_spec (pre.sum + (m + post.sum))
  obtain ⟨k1, k2, k3⟩ := norm_spec (pre.sum + (m' + post.sum))
  rw [add1c_eq_norm _ _ (by unfold cpl; omega) hm,
    add1c_eq_norm _ _ (norm_lt _) (by unfold cpl; omega), norm_norm_add]
  generalize norm (pre.sum + (m + post.sum)) = n at *
  generalize norm (pre.sum + (m' + post.sum)) = k at *
  unfold cpl
  constructor
  · intro hne
    exact norm_eq_of_pos _ _ (by omega) (by omega) (by omega) (by omega)
  · intro hz hdeg
    rcases not_and_or hdeg with h1 | h1 <;> clear hdeg
    · exact norm_eq_of_pos _ _ (by omega) (by omega) (by omega) (by omega)
    · rcases not_and_or h1 with h2 | h2 <;> clear h1
      · exact norm_eq_of_pos _ _ (by omega) (by omega) (by omega) (by omega)
      · exact norm_eq_of_pos _ _ (by omega) (by omega) (by omega) (by omega)

end RfcCsum.Spec
