/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.BidirectedDeBruijn
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.InformationTheory.Hamming
import MathlibExt.NumberTheory.ModInverseSwitching
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.SplitBy
import Mathlib.Data.Nat.Prime.Basic

/-!
# Quotiented bijective hashing of canonical k-mers

Zentgraf and Rahmann's k-mer key-value store for xenograft sorting keeps canonical k-mer codes in
a bucketed hash table, stores only quotients, and marks weak k-mers by sorting.

Nucleotides are the letters of `Fin 4`, with `A`, `C`, `G`, `T` encoded as `0`, `1`, `2`, `3`;
complementation `dnaComplement` and the reverse complement `rc` are those of the bidirected de
Bruijn graph construction. A word is read as a base-4 integer, first letter most significant
(`kmerCode`), and its canonical code (`canonicalCode`) is the larger of the codes of the word and
of its reverse complement. For odd `k` no word of length `k` equals its reverse complement, so
the canonical codes of the words of length `k` are exactly `4 ^ k / 2` numbers, all below `4 ^ k`.

For natural numbers `k`, `a` and `b`, `affineHash k a b` maps `x` to
`(a * (rot_k x xor b)) mod 4 ^ k`, where `rot_k` exchanges the low and high `k` bits of a
`2k`-bit word, a cyclic rotation by `k` bits (`testBit_rotHalves`). For odd `a` and `b < 4 ^ k`
it maps `{0, …, 4 ^ k - 1}` bijectively onto itself: Bézout coefficients give an inverse `a'` of
`a` modulo `4 ^ k`, and `y ↦ rot_k ((a' y mod 4 ^ k) xor b)` inverts it. With `p ≥ 1` buckets, a
key below `4 ^ k` is recovered from its bucket `g x mod p` and its quotient `g x / p`, and the
quotient is less than `2 ^ ⌈2k - log₂ p⌉`, or is `0` when that exponent is not positive. The
`h + 1` numbers `0, …, h`, which record one of `h` hash functions or an empty slot, are less than
`2 ^ ⌈log₂ (h + 1)⌉`.

For `k = 2ℓ + 1`, two words of length `k` at Hamming distance one (`HammingOne`: equal length,
exactly one position with different letters) differ in their `ℓ`-suffix, in the `ℓ`-suffix of
their reverse complements, or in their middle letter. A table is a list of words of length
`2ℓ + 1`, each with the value host, graft or both. An entry is weak (`IsWeak`) when its value is
host or graft and the word of an entry whose value is the other species or both, or that word's
reverse complement, is at Hamming distance one from its word. `weakEntries` sorts the table's
words and their reverse complements by code, scans the maximal runs of equal `(ℓ+1)`-prefix, and
re-sorts the runs of equal `ℓ`-prefix with middle letter and suffix swapped; it returns exactly
the weak entries (`mem_weakEntries_iff`). `quotiented_bijective_hashing` collects these results.
Nothing here is claimed about running time or memory use.

Source: J. Zentgraf and S. Rahmann, "Fast lightweight accurate xenograft sorting", Algorithms for
Molecular Biology 16 (2021), 2, Methods.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Indexing.CanonicalKmerHashing

open Cslib.Bioinformatics.Assembly.BidirectedDeBruijn

/-! ### Codes and canonical codes -/

-- The code of a word over `Fin 4`: the word read as a base-4 numeral, first letter most
-- significant.
def kmerCode (w : List (Fin 4)) : ℕ := Nat.ofDigits 4 (w.reverse.map Fin.val)

theorem kmerCode_lt (w : List (Fin 4)) : kmerCode w < 4 ^ w.length := by
  have h := Nat.ofDigits_lt_base_pow_length (b := 4) (l := w.reverse.map Fin.val) (by norm_num)
    (by simp)
  simpa [kmerCode] using h

theorem kmerCode_append (u v : List (Fin 4)) :
    kmerCode (u ++ v) = kmerCode u * 4 ^ v.length + kmerCode v := by
  simp only [kmerCode, List.reverse_append, List.map_append, Nat.ofDigits_append, List.length_map,
    List.length_reverse]
  ring

theorem kmerCode_inj {u v : List (Fin 4)} (hl : u.length = v.length)
    (h : kmerCode u = kmerCode v) : u = v := by
  have h' := Nat.ofDigits_inj_of_len_eq (b := 4) (by norm_num) (by simp [hl]) (by simp) (by simp) h
  have := List.map_injective_iff.2 Fin.val_injective h'
  simpa using this

-- For a word of length `n + m`, dividing its code by `4 ^ m` gives the code of its `n`-prefix.
theorem kmerCode_div_eq {w : List (Fin 4)} {n m : ℕ} (hw : w.length = n + m) :
    kmerCode w / 4 ^ m = kmerCode (w.take n) := by
  have hd : (w.drop n).length = m := by simp [hw]
  have hsplit := kmerCode_append (w.take n) (w.drop n)
  rw [List.take_append_drop, hd] at hsplit
  rw [hsplit, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt (hd ▸ kmerCode_lt _), Nat.zero_add]

theorem length_rc {α : Type*} (c : α → α) (w : List α) : (rc c w).length = w.length := by
  simp [rc]

/-- **Canonical code of a k-mer.** With nucleotides encoded as letters of `Fin 4` (`A`, `C`, `G`,
`T` as `0`, `1`, `2`, `3`), the canonical code of a word $w$ is the larger of the codes of $w$
and of its reverse complement $\bar w$ (each letter complemented, `A` with `T` and `C` with
`G`, and the order reversed), where the code of a word $x_1 x_2 \cdots x_n$ is the base-4
integer $\sum_{i=1}^{n} x_i 4^{n-i}$.

Source: J. Zentgraf and S. Rahmann, "Fast lightweight accurate xenograft sorting", Algorithms for
Molecular Biology 16 (2021), 2, Methods, "Key-value stores of canonical k-mers". -/
def canonicalCode (w : List (Fin 4)) : ℕ := max (kmerCode w) (kmerCode (rc dnaComplement w))

theorem canonicalCode_lt (w : List (Fin 4)) : canonicalCode w < 4 ^ w.length := by
  have h := kmerCode_lt (rc dnaComplement w)
  rw [length_rc] at h
  exact max_lt (kmerCode_lt w) h

theorem rc_dna_ne_of_odd {w : List (Fin 4)} (hw : Odd w.length) : rc dnaComplement w ≠ w := by
  obtain ⟨n, hn⟩ := hw
  exact rc_ne_of_odd dnaComplement_ne (n := n) hn

theorem kmerCode_rc_ne {w : List (Fin 4)} (hw : Odd w.length) :
    kmerCode (rc dnaComplement w) ≠ kmerCode w := fun h =>
  rc_dna_ne_of_odd hw (kmerCode_inj (length_rc _ _) h)

-- For odd `k` there are exactly `4 ^ k / 2` canonical codes of words of length `k`.
theorem ncard_canonicalCodes {k : ℕ} (hk : Odd k) :
    {x : ℕ | ∃ w : List (Fin 4), w.length = k ∧ canonicalCode w = x}.ncard = 4 ^ k / 2 := by
  classical
  set S : Finset (List (Fin 4)) :=
    Finset.univ.map ⟨fun v : List.Vector (Fin 4) k => v.toList, List.Vector.toList_injective⟩
    with hSdef
  have hS : ∀ w, w ∈ S ↔ w.length = k := by
    intro w
    constructor
    · rintro hw
      obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hw
      exact v.toList_length
    · intro hw
      exact Finset.mem_map.2 ⟨⟨w, hw⟩, Finset.mem_univ _, rfl⟩
  have hcard : S.card = 4 ^ k := by
    rw [hSdef, Finset.card_map, Finset.card_univ, card_vector, Fintype.card_fin]
  set P : List (Fin 4) → Prop := fun w => kmerCode (rc dnaComplement w) < kmerCode w with hP
  set M := S.filter P with hM
  have hrc : ∀ w ∈ S, rc dnaComplement w ∈ S := fun w hw => by
    rw [hS] at hw ⊢
    rw [length_rc, hw]
  have hodd : ∀ w ∈ S, Odd w.length := fun w hw => by rw [(hS w).1 hw]; exact hk
  -- The canonical codes are the codes of the words in `M`.
  have hset : {x : ℕ | ∃ w : List (Fin 4), w.length = k ∧ canonicalCode w = x} =
      ↑(M.image kmerCode) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, hM,
      Finset.mem_filter, hP]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hwS : w ∈ S := (hS w).2 hw
      by_cases hlt : kmerCode (rc dnaComplement w) < kmerCode w
      · exact ⟨w, ⟨hwS, hlt⟩, (max_eq_left hlt.le).symm⟩
      · have hne := kmerCode_rc_ne (hodd w hwS)
        have hlt' : kmerCode w < kmerCode (rc dnaComplement w) := by omega
        refine ⟨rc dnaComplement w, ⟨hrc w hwS, ?_⟩, ?_⟩
        · rwa [rc_rc dnaComplement_involutive]
        · exact (max_eq_right hlt'.le).symm
    · rintro ⟨w, ⟨hwS, hlt⟩, rfl⟩
      exact ⟨w, (hS w).1 hwS, max_eq_left hlt.le⟩
  have hinj : Set.InjOn kmerCode ↑M := by
    intro u hu v hv h
    have hu' := (hS u).1 (Finset.mem_filter.1 hu).1
    have hv' := (hS v).1 (Finset.mem_filter.1 hv).1
    exact kmerCode_inj (hu'.trans hv'.symm) h
  -- Reverse complementation exchanges `M` with the other words of length `k`.
  have hswap : (S.filter fun w => ¬ P w).card = M.card := by
    refine Finset.card_bij' (fun w _ => rc dnaComplement w) (fun w _ => rc dnaComplement w)
      ?_ ?_ ?_ ?_
    · intro w hw
      obtain ⟨hwS, hnot⟩ := Finset.mem_filter.1 hw
      have hne := kmerCode_rc_ne (hodd w hwS)
      refine Finset.mem_filter.2 ⟨hrc w hwS, ?_⟩
      simp only [hP, rc_rc dnaComplement_involutive] at hnot ⊢
      omega
    · intro w hw
      obtain ⟨hwS, hlt⟩ := Finset.mem_filter.1 hw
      refine Finset.mem_filter.2 ⟨hrc w hwS, ?_⟩
      simp only [hP, rc_rc dnaComplement_involutive] at hlt ⊢
      omega
    · intro w _
      exact rc_rc dnaComplement_involutive w
    · intro w _
      exact rc_rc dnaComplement_involutive w
  have hsum := Finset.card_filter_add_card_filter_not (s := S) P
  rw [← hM] at hsum
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]
  omega

/-! ### Rotation, exclusive or and the affine bijection -/

theorem four_pow_eq (k : ℕ) : 4 ^ k = 2 ^ k * 2 ^ k := by
  rw [← mul_pow]
  norm_num

theorem four_pow_eq_two_pow (k : ℕ) : 4 ^ k = 2 ^ (2 * k) := by
  rw [pow_mul]
  norm_num

-- Rotation of a `2k`-bit word by `k` bits: its low and high `k`-bit halves trade places.
def rotHalves (k x : ℕ) : ℕ := x % 2 ^ k * 2 ^ k + x / 2 ^ k

theorem rotHalves_lt {k x : ℕ} (hx : x < 4 ^ k) : rotHalves k x < 4 ^ k := by
  rw [four_pow_eq] at hx ⊢
  have h1 : x % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  have h2 : x / 2 ^ k < 2 ^ k := Nat.div_lt_of_lt_mul hx
  have h3 : (x % 2 ^ k + 1) * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
  unfold rotHalves
  linarith

theorem rotHalves_rotHalves {k x : ℕ} (hx : x < 4 ^ k) : rotHalves k (rotHalves k x) = x := by
  rw [four_pow_eq] at hx
  have hpos : 0 < 2 ^ k := by positivity
  have h2 : x / 2 ^ k < 2 ^ k := Nat.div_lt_of_lt_mul hx
  have hmod : rotHalves k x % 2 ^ k = x / 2 ^ k := by
    unfold rotHalves
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
  have hdiv : rotHalves k x / 2 ^ k = x % 2 ^ k := by
    unfold rotHalves
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt h2, Nat.zero_add]
  change rotHalves k x % 2 ^ k * 2 ^ k + rotHalves k x / 2 ^ k = x
  rw [hmod, hdiv]
  have := Nat.div_add_mod x (2 ^ k)
  linarith [Nat.mul_comm (x / 2 ^ k) (2 ^ k)]

-- Bit `i` of the rotation is bit `(i + k) mod 2k` of the word: a cyclic rotation by `k` places.
theorem testBit_rotHalves {k x i : ℕ} (hx : x < 4 ^ k) (hi : i < 2 * k) :
    (rotHalves k x).testBit i = x.testBit ((i + k) % (2 * k)) := by
  rw [four_pow_eq] at hx
  have h2 : x / 2 ^ k < 2 ^ k := Nat.div_lt_of_lt_mul hx
  have hrot : rotHalves k x = 2 ^ k * (x % 2 ^ k) + x / 2 ^ k := by
    unfold rotHalves
    ring
  rw [hrot, Nat.testBit_two_pow_mul_add _ h2]
  split_ifs with hik
  · rw [Nat.testBit_div_two_pow, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.testBit_mod_two_pow]
    have h3 : (i + k) % (2 * k) = i - k := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [h3]
    simp [show i - k < k by omega]

/-- **Affine hash of k-mer codes.** For natural numbers $k$, $a$ and $b$, the map
$g_{a,b}(x) = (a \cdot (\mathrm{rot}_k(x) \oplus b)) \bmod 4^k$ on natural numbers, where
$\mathrm{rot}_k(x) = (x \bmod 2^k) \cdot 2^k + \lfloor x / 2^k \rfloor$ and $\oplus$ is bitwise
exclusive or.

Source: J. Zentgraf and S. Rahmann, "Fast lightweight accurate xenograft sorting", Algorithms for
Molecular Biology 16 (2021), 2, Methods, "Bijective hash functions and quotienting". -/
def affineHash (k a b x : ℕ) : ℕ := a * (rotHalves k x ^^^ b) % 4 ^ k

-- The inverse formula `y ↦ rot_k ((a' y mod 4 ^ k) xor b)` for a multiplier `a'`.
def affineHashInv (k a' b y : ℕ) : ℕ := rotHalves k ((a' * y % 4 ^ k) ^^^ b)

theorem affineHash_lt (k a b x : ℕ) : affineHash k a b x < 4 ^ k :=
  Nat.mod_lt _ (by positivity)

theorem xor_lt_four_pow {k x y : ℕ} (hx : x < 4 ^ k) (hy : y < 4 ^ k) : x ^^^ y < 4 ^ k := by
  rw [four_pow_eq_two_pow] at hx hy ⊢
  exact Nat.xor_lt_two_pow hx hy

theorem affineHashInv_lt {k a' b : ℕ} (hb : b < 4 ^ k) (y : ℕ) : affineHashInv k a' b y < 4 ^ k :=
  rotHalves_lt (xor_lt_four_pow (Nat.mod_lt _ (by positivity)) hb)

theorem mul_mod_four_pow_cancel {k a a' z : ℕ} (ha' : a * a' ≡ 1 [MOD 4 ^ k]) (hz : z < 4 ^ k) :
    a' * (a * z % 4 ^ k) % 4 ^ k = z := by
  have h : a * a' * z ≡ 1 * z [MOD 4 ^ k] := ha'.mul_right z
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have : a' * (a * z) = a * a' * z := by ring
  rw [this, h, one_mul, Nat.mod_eq_of_lt hz]

theorem affineHashInv_affineHash {k a a' b x : ℕ} (ha' : a * a' ≡ 1 [MOD 4 ^ k])
    (hb : b < 4 ^ k) (hx : x < 4 ^ k) : affineHashInv k a' b (affineHash k a b x) = x := by
  unfold affineHashInv affineHash
  rw [mul_mod_four_pow_cancel ha' (xor_lt_four_pow (rotHalves_lt hx) hb), Nat.xor_assoc,
    Nat.xor_self, Nat.xor_zero, rotHalves_rotHalves hx]

theorem affineHash_affineHashInv {k a a' b y : ℕ} (ha' : a * a' ≡ 1 [MOD 4 ^ k])
    (hb : b < 4 ^ k) (hy : y < 4 ^ k) : affineHash k a b (affineHashInv k a' b y) = y := by
  unfold affineHashInv affineHash
  have hu : a' * y % 4 ^ k < 4 ^ k := Nat.mod_lt _ (by positivity)
  rw [rotHalves_rotHalves (xor_lt_four_pow hu hb), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have ha'' : a' * a ≡ 1 [MOD 4 ^ k] := by rwa [Nat.mul_comm] at ha'
  have h : a' * a * y ≡ 1 * y [MOD 4 ^ k] := ha''.mul_right y
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have : a * (a' * y) = a' * a * y := by ring
  rw [this, h, one_mul, Nat.mod_eq_of_lt hy]

-- An odd multiplier has an inverse modulo `4 ^ k`, from its Bézout coefficients.
theorem exists_mul_modEq_one {k a : ℕ} (ha : Odd a) : ∃ a', a * a' ≡ 1 [MOD 4 ^ k] := by
  have hcop : Nat.Coprime a (4 ^ k) := by
    rw [four_pow_eq_two_pow]
    exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 ha)
  obtain ⟨x, y, hxy⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have hx := (MathlibExt.NumberTheory.ModInverseSwitchingWanted.bezout_coeffs_are_inverses a
    (4 ^ k) ha.pos (by positivity) hcop x y hxy).1
  refine ⟨(x % ((4 ^ k : ℕ) : ℤ)).toNat, ?_⟩
  rw [← Int.natCast_modEq_iff]
  push_cast
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  calc (a : ℤ) * (x % 4 ^ k) ≡ a * x [ZMOD 4 ^ k] := (Int.mod_modEq x _).mul_left _
    _ = x * a := mul_comm _ _
    _ ≡ 1 [ZMOD 4 ^ k] := by exact_mod_cast hx

theorem bijOn_affineHash {k a b : ℕ} (ha : Odd a) (hb : b < 4 ^ k) :
    Set.BijOn (affineHash k a b) (Set.Iio (4 ^ k)) (Set.Iio (4 ^ k)) := by
  obtain ⟨a', ha'⟩ := exists_mul_modEq_one (k := k) ha
  exact Set.InvOn.bijOn
    ⟨fun x hx => affineHashInv_affineHash ha' hb hx, fun y hy => affineHash_affineHashInv ha' hb hy⟩
    (fun x _ => affineHash_lt k a b x) (fun y _ => affineHashInv_lt hb y)

/-! ### Quotienting -/

-- A quotient of a number below `4 ^ k` by `p ≥ 1` fits in `⌈2k - log₂ p⌉` bits (none when
-- that is not positive).
theorem div_lt_two_pow_ceil {k p y : ℕ} (hp : 0 < p) (hy : y < 4 ^ k) :
    y / p < 2 ^ (⌈(2 * k : ℝ) - Real.logb 2 p⌉).toNat := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hpow : ((4 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (2 * k : ℝ) := by
    rw [show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      four_pow_eq_two_pow]
    push_cast
    ring
  set m := ⌈(2 * k : ℝ) - Real.logb 2 p⌉ with hm
  rcases le_or_gt m 0 with hm0 | hm0
  · have h1 : (2 * k : ℝ) ≤ Real.logb 2 p := by
      have := Int.le_ceil ((2 * k : ℝ) - Real.logb 2 p)
      rw [← hm] at this
      have : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
      linarith
    have h2 : ((4 ^ k : ℕ) : ℝ) ≤ p := by
      rw [hpow]
      calc (2 : ℝ) ^ (2 * k : ℝ) ≤ (2 : ℝ) ^ Real.logb 2 p :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        _ = p := Real.rpow_logb (by norm_num) (by norm_num) hp'
    have h3 : 4 ^ k ≤ p := by exact_mod_cast h2
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hy h3), Int.toNat_of_nonpos hm0]
    norm_num
  · have h1 : (2 * k : ℝ) - Real.logb 2 p ≤ (m.toNat : ℝ) := by
      have := Int.le_ceil ((2 * k : ℝ) - Real.logb 2 p)
      rw [← hm] at this
      have hc : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hm0.le
      linarith
    have h2 : ((4 ^ k : ℕ) : ℝ) ≤ p * 2 ^ m.toNat := by
      have h4 : (2 : ℝ) ^ ((2 * k : ℝ) - Real.logb 2 p) ≤ (2 : ℝ) ^ (m.toNat : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      rw [Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hp',
        Real.rpow_natCast, div_le_iff₀ hp'] at h4
      rw [hpow]
      linarith
    have h3 : 4 ^ k ≤ p * 2 ^ m.toNat := by exact_mod_cast h2
    rw [Nat.div_lt_iff_lt_mul hp]
    calc y < 4 ^ k := hy
      _ ≤ p * 2 ^ m.toNat := h3
      _ = 2 ^ m.toNat * p := Nat.mul_comm _ _

-- Each of the values `0, …, h` fits in `⌈log₂ (h + 1)⌉` bits.
theorem lt_two_pow_ceil_logb {h c : ℕ} (hc : c ≤ h) :
    c < 2 ^ (⌈Real.logb 2 (h + 1)⌉).toNat := by
  have hpos : (0 : ℝ) < h + 1 := by positivity
  have h0 : 0 ≤ Real.logb 2 ((h : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)])
  set m := ⌈Real.logb 2 ((h : ℝ) + 1)⌉ with hm
  have hm0 : 0 ≤ m := Int.ceil_nonneg h0
  have h1 : ((h : ℝ) + 1) ≤ 2 ^ m.toNat := by
    have hc' : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm0
    calc ((h : ℝ) + 1) = (2 : ℝ) ^ Real.logb 2 ((h : ℝ) + 1) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
      _ ≤ (2 : ℝ) ^ (m.toNat : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          rw [hc', hm]
          exact Int.le_ceil _
      _ = 2 ^ m.toNat := Real.rpow_natCast _ _
  have h2 : h + 1 ≤ 2 ^ m.toNat := by exact_mod_cast h1
  omega

/-! ### Hamming distance one -/

-- `u` and `v` are at Hamming distance `1`: they have the same length and exactly one position
-- where their letters differ (`hammingOne_iff_hammingDist` restates this with `hammingDist`).
def HammingOne {α : Type*} [DecidableEq α] (u v : List α) : Prop :=
  u.length = v.length ∧ (u.zip v).countP (fun q => q.1 != q.2) = 1

instance {α : Type*} [DecidableEq α] (u v : List α) : Decidable (HammingOne u v) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem rc_append {α : Type*} (c : α → α) (u v : List α) : rc c (u ++ v) = rc c v ++ rc c u := by
  simp [rc]

theorem rc_cons {α : Type*} (c : α → α) (a : α) (u : List α) : rc c (a :: u) = rc c u ++ [c a] := by
  simp [rc]

theorem rc_append_cons {α : Type*} (c : α → α) (p s : List α) (a : α) :
    rc c (p ++ a :: s) = rc c s ++ c a :: rc c p := by
  rw [rc_append, rc_cons, List.append_assoc, List.singleton_append]

section Hamming

variable {α : Type*} [DecidableEq α]

theorem countP_zip_self (s : List α) : (s.zip s).countP (fun q => q.1 != q.2) = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [ih]

theorem eq_of_countP_zip_eq_zero : ∀ {u v : List α}, u.length = v.length →
    (u.zip v).countP (fun q => q.1 != q.2) = 0 → u = v
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: u, b :: v, hl, h => by
      simp only [List.zip_cons_cons, List.countP_cons] at h
      have hab : a = b := by
        by_contra hne
        simp [hne] at h
      subst hab
      have h' : (u.zip v).countP (fun q => q.1 != q.2) = 0 := by simpa using h
      rw [eq_of_countP_zip_eq_zero (by simpa using hl) h']

-- Hamming distance one means equal words except at one position, with different letters there.
theorem hammingOne_iff {u v : List α} :
    HammingOne u v ↔ ∃ p s : List α, ∃ a b : α, a ≠ b ∧ u = p ++ a :: s ∧ v = p ++ b :: s := by
  constructor
  · rintro ⟨hl, h⟩
    induction u generalizing v with
    | nil => simp at h
    | cons a u ih =>
      cases v with
      | nil => simp at hl
      | cons b v =>
        simp only [List.length_cons, add_left_inj] at hl
        simp only [List.zip_cons_cons, List.countP_cons] at h
        by_cases hab : a = b
        · subst hab
          obtain ⟨p, s, c, d, hcd, rfl, rfl⟩ := ih hl (by simpa using h)
          exact ⟨a :: p, s, c, d, hcd, rfl, rfl⟩
        · have h0 : (u.zip v).countP (fun q => q.1 != q.2) = 0 := by
            have hab' : (a != b) = true := bne_iff_ne.2 hab
            simp only [hab', ↓reduceIte] at h
            omega
          obtain rfl := eq_of_countP_zip_eq_zero hl h0
          exact ⟨[], u, a, b, hab, rfl, rfl⟩
  · rintro ⟨p, s, a, b, hab, rfl, rfl⟩
    refine ⟨by simp, ?_⟩
    induction p with
    | nil => simp [hab, countP_zip_self]
    | cons c p ih => simpa [List.countP_cons] using ih

theorem countP_zip_eq_hammingDist :
    ∀ {u v : List α} (h : u.length = v.length),
      (u.zip v).countP (fun q => q.1 != q.2) = hammingDist u.get (v.get ∘ Fin.cast h)
  | [], [], _ => by simp [hammingDist]
  | a :: u, b :: v, h => by
      have h' : u.length = v.length := by simpa using h
      rw [List.zip_cons_cons, List.countP_cons, countP_zip_eq_hammingDist h', hammingDist,
        hammingDist, Finset.card_filter, Finset.card_filter]
      erw [Fin.sum_univ_succ (n := u.length)]
      by_cases hab : a = b <;> simp [hab, Fin.val_succ, add_comm]

-- Hamming distance one in Mathlib's sense of the number of positions where the letters differ.
theorem hammingOne_iff_hammingDist {u v : List α} (h : u.length = v.length) :
    HammingOne u v ↔ hammingDist u.get (v.get ∘ Fin.cast h) = 1 := by
  rw [HammingOne, countP_zip_eq_hammingDist h]
  exact ⟨fun hh => hh.2, fun hh => ⟨h, hh⟩⟩

theorem hammingOne_append_left {p u v : List α} :
    HammingOne (p ++ u) (p ++ v) ↔ HammingOne u v := by
  simp only [HammingOne, List.length_append, Nat.add_left_cancel_iff, List.zip_append rfl,
    List.countP_append, countP_zip_self, Nat.zero_add]

theorem hammingOne_rc {c : α → α} (hc : Function.Injective c) {u v : List α}
    (h : HammingOne u v) : HammingOne (rc c u) (rc c v) := by
  obtain ⟨p, s, a, b, hab, rfl, rfl⟩ := hammingOne_iff.1 h
  exact hammingOne_iff.2 ⟨rc c s, rc c p, c a, c b, fun h => hab (hc h), rc_append_cons c p s a,
    rc_append_cons c p s b⟩

end Hamming

-- A word of length `2ℓ + 1` is its `ℓ`-prefix, its middle letter and its `ℓ`-suffix.
theorem exists_middle_decomp {α : Type*} {w : List α} {ℓ : ℕ} (hw : w.length = 2 * ℓ + 1) :
    ∃ p s : List α, ∃ m : α, p.length = ℓ ∧ s.length = ℓ ∧ w = p ++ m :: s := by
  refine ⟨w.take ℓ, w.drop (ℓ + 1), w[ℓ]'(by omega), by simp; omega, by simp; omega, ?_⟩
  rw [← List.drop_eq_getElem_cons, List.take_append_drop]

-- For `k = 2ℓ + 1`, two k-mers at Hamming distance one differ in their `ℓ`-suffix, in the
-- `ℓ`-suffix of their reverse complements, or in their middle base.
theorem hammingOne_cases {ℓ : ℕ} {u v : List (Fin 4)} (hu : u.length = 2 * ℓ + 1)
    (huv : HammingOne u v) :
    (u.take (ℓ + 1) = v.take (ℓ + 1) ∧ HammingOne (u.drop (ℓ + 1)) (v.drop (ℓ + 1))) ∨
      ((rc dnaComplement u).take (ℓ + 1) = (rc dnaComplement v).take (ℓ + 1) ∧
        HammingOne ((rc dnaComplement u).drop (ℓ + 1)) ((rc dnaComplement v).drop (ℓ + 1))) ∨
      (u.take ℓ = v.take ℓ ∧ u.drop (ℓ + 1) = v.drop (ℓ + 1) ∧ u[ℓ]? ≠ v[ℓ]?) := by
  obtain ⟨p, s, a, b, hab, rfl, rfl⟩ := hammingOne_iff.1 huv
  simp only [List.length_append, List.length_cons] at hu
  rcases lt_trichotomy p.length ℓ with hp | hp | hp
  · right; left
    have hs : ℓ + 1 ≤ (rc dnaComplement s).length := by rw [length_rc]; omega
    rw [rc_append_cons, rc_append_cons, List.take_append_of_le_length hs,
      List.take_append_of_le_length hs, List.drop_append_of_le_length hs,
      List.drop_append_of_le_length hs]
    exact ⟨rfl, hammingOne_iff.2 ⟨_, _, _, _,
      fun h => hab (dnaComplement_involutive.injective h), rfl, rfl⟩⟩
  · right; right
    subst hp
    refine ⟨by rw [List.take_left' rfl, List.take_left' rfl], ?_, ?_⟩
    · rw [List.drop_append, List.drop_append]
      simp
    · rw [List.getElem?_append_right le_rfl, List.getElem?_append_right le_rfl]
      simpa using hab
  · left
    have hp' : ℓ + 1 ≤ p.length := hp
    rw [List.take_append_of_le_length hp', List.take_append_of_le_length hp',
      List.drop_append_of_le_length hp', List.drop_append_of_le_length hp']
    exact ⟨rfl, hammingOne_iff.2 ⟨_, _, _, _, hab, rfl, rfl⟩⟩

/-! ### Maximal runs of a sorted list -/

section Runs

variable {γ β : Type*}

theorem key_eq_of_isChain [BEq β] [LawfulBEq β] {key : γ → β} {g : List γ}
    (h : g.IsChain (fun x y => (key x == key y) = true)) : ∀ x ∈ g, ∀ y ∈ g, key x = key y := by
  have hc : (g.map key).IsChain (· = ·) :=
    (List.isChain_map key).2 (h.imp fun _ _ hxy => by simpa using hxy)
  intro x hx y hy
  cases g with
  | nil => simp at hx
  | cons a g =>
    have hr := List.isChain_eq_iff_eq_replicate.1 hc (key a) (by simp)
    have hx' : key x ∈ (a :: g).map key := List.mem_map_of_mem hx
    have hy' : key y ∈ (a :: g).map key := List.mem_map_of_mem hy
    rw [hr] at hx' hy'
    rw [List.eq_of_mem_replicate hx', List.eq_of_mem_replicate hy']

theorem pairwise_key_ne {key : γ → β} {le : γ → γ → Prop} :
    ∀ G : List (List γ), (∀ g ∈ G, g ≠ []) → (∀ g ∈ G, ∀ x ∈ g, ∀ y ∈ g, key x = key y) →
      G.IsChain (fun g h => ∀ x ∈ g.getLast?, ∀ y ∈ h.head?, key x ≠ key y) →
      G.Pairwise (fun g h => ∀ x ∈ g, ∀ y ∈ h, le x y) →
      (∀ x ∈ G.flatten, ∀ y ∈ G.flatten, ∀ z ∈ G.flatten, le x y → le y z → key x = key z →
        key y = key x) →
      G.Pairwise (fun g h => ∀ x ∈ g, ∀ y ∈ h, key x ≠ key y)
  | [], _, _, _, _, _ => List.Pairwise.nil
  | g :: G, hne, hkey, hbd, hle, hconv => by
      rw [List.pairwise_cons] at hle ⊢
      refine ⟨?_, pairwise_key_ne G (fun g' hg' => hne g' (List.mem_cons_of_mem _ hg'))
        (fun g' hg' => hkey g' (List.mem_cons_of_mem _ hg')) hbd.tail hle.2
        (fun x hx y hy z hz => hconv x (List.mem_flatten.2 (by
          obtain ⟨l, hl, hxl⟩ := List.mem_flatten.1 hx
          exact ⟨l, List.mem_cons_of_mem _ hl, hxl⟩)) y (List.mem_flatten.2 (by
          obtain ⟨l, hl, hyl⟩ := List.mem_flatten.1 hy
          exact ⟨l, List.mem_cons_of_mem _ hl, hyl⟩)) z (List.mem_flatten.2 (by
          obtain ⟨l, hl, hzl⟩ := List.mem_flatten.1 hz
          exact ⟨l, List.mem_cons_of_mem _ hl, hzl⟩)))⟩
      intro h hh x hx y hy hxy
      cases G with
      | nil => simp at hh
      | cons h0 G =>
        have hg : g ≠ [] := hne g List.mem_cons_self
        have hh0 : h0 ≠ [] := hne h0 (by simp)
        have hb : key (g.getLast hg) ≠ key (h0.head hh0) :=
          (List.isChain_cons_cons.1 hbd).1 _ (by simp [List.getLast?_eq_some_getLast hg]) _
            (by simp [List.head?_eq_some_head hh0])
        have hxl : key x = key (g.getLast hg) :=
          hkey g List.mem_cons_self x hx _ (List.getLast_mem hg)
        rcases List.mem_cons.1 hh with rfl | hhG
        · have := hkey h (by simp) y hy _ (List.head_mem hh0)
          exact hb (by rw [← hxl, hxy, this])
        · have h1 : le (g.getLast hg) (h0.head hh0) :=
            hle.1 h0 List.mem_cons_self _ (List.getLast_mem hg) _ (List.head_mem hh0)
          have h2 : le (h0.head hh0) y :=
            (List.pairwise_cons.1 hle.2).1 h hhG _ (List.head_mem hh0) _ hy
          have hmem : ∀ l ∈ g :: h0 :: G, ∀ z ∈ l, z ∈ (g :: h0 :: G).flatten :=
            fun l hl z hz => List.mem_flatten.2 ⟨l, hl, hz⟩
          have h3 := hconv _ (hmem g List.mem_cons_self _ (List.getLast_mem hg)) _
            (hmem h0 (by simp) _ (List.head_mem hh0)) _
            (hmem h (List.mem_cons_of_mem _ hh) _ hy) h1 h2 (by rw [← hxl, hxy])
          exact hb h3.symm

-- In a list sorted along a relation for which a key is convex, two elements with the same key
-- lie in the same maximal run of equal keys.
theorem exists_mem_splitBy_of_key_eq [BEq β] [LawfulBEq β] {key : γ → β} {le : γ → γ → Prop}
    {l : List γ} (hl : l.Pairwise le)
    (hconv : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, le x y → le y z → key x = key z → key y = key x)
    {x z : γ} (hx : x ∈ l) (hz : z ∈ l) (hxz : key x = key z) :
    ∃ B ∈ l.splitBy (fun a b => key a == key b), x ∈ B ∧ z ∈ B := by
  set G := l.splitBy (fun a b => key a == key b) with hG
  have hflat : G.flatten = l := List.flatten_splitBy _ _
  have hne : ∀ g ∈ G, g ≠ [] := fun g hg => List.ne_nil_of_mem_splitBy hg
  have hkey : ∀ g ∈ G, ∀ x ∈ g, ∀ y ∈ g, key x = key y :=
    fun g hg => key_eq_of_isChain (List.isChain_of_mem_splitBy hg)
  have hbd : G.IsChain (fun g h => ∀ x ∈ g.getLast?, ∀ y ∈ h.head?, key x ≠ key y) := by
    refine (List.isChain_getLast_head_splitBy _ l).imp ?_
    rintro g h ⟨hg, hh, hr⟩ x hx y hy
    rw [List.getLast?_eq_some_getLast hg, Option.mem_some_iff] at hx
    rw [List.head?_eq_some_head hh, Option.mem_some_iff] at hy
    subst hx hy
    simpa using hr
  have hle : G.Pairwise (fun g h => ∀ x ∈ g, ∀ y ∈ h, le x y) :=
    (List.pairwise_flatten.1 (hflat ▸ hl)).2
  have hpw := pairwise_key_ne G hne hkey hbd hle (by rw [hflat]; exact hconv)
  obtain ⟨g, hg, hxg⟩ := List.mem_flatten.1 (hflat ▸ hx)
  obtain ⟨h, hh, hzh⟩ := List.mem_flatten.1 (hflat ▸ hz)
  by_cases hgh : g = h
  · exact ⟨g, hg, hxg, hgh ▸ hzh⟩
  · have : Std.Symm (fun g h : List γ => ∀ x ∈ g, ∀ y ∈ h, key x ≠ key y) :=
      ⟨fun g h H y hy x hx hyx => H x hx y hy hyx.symm⟩
    exact absurd hxz (hpw.forall hg hh hgh x hxg z hzh)

end Runs

/-! ### Weak k-mers and their marking by sorting -/

-- The value stored with a k-mer: it occurs only in the host, only in the graft, or in both.
inductive Origin where
  | host
  | graft
  | both
  deriving DecidableEq

-- `inOther o o'`: the value `o` is exclusive to one species and `o'` records an occurrence in
-- the other species (exclusively or in both).
def inOther : Origin → Origin → Bool
  | .host, .graft => true
  | .host, .both => true
  | .graft, .host => true
  | .graft, .both => true
  | _, _ => false

/-- **Weak k-mers of a xenograft k-mer table.** For a list $T$ of entries $(w, o)$, each a word
$w$ over `Fin 4` (nucleotides `A`, `C`, `G`, `T` as `0`, `1`, `2`, `3`) with a value $o$ that is
host, graft or both, an entry $e = (w, o)$ is weak when $e$ is in $T$, $o$ is host or graft, and
some entry $(w', o')$ of $T$, with $o'$ the other species or both, has $w'$ or its reverse
complement at Hamming distance 1 from $w$: of the same length as $w$ and differing from it in
exactly one position.

Source: J. Zentgraf and S. Rahmann, "Fast lightweight accurate xenograft sorting", Algorithms for
Molecular Biology 16 (2021), 2, Methods, "Key-value stores of canonical k-mers" and "Annotating
weak k-mers". -/
def IsWeak (T : List (List (Fin 4) × Origin)) (e : List (Fin 4) × Origin) : Prop :=
  e ∈ T ∧ ∃ f ∈ T, inOther e.2 f.2 = true ∧
    (HammingOne e.1 f.1 ∨ HammingOne e.1 (rc dnaComplement f.1))

instance (T : List (List (Fin 4) × Origin)) (e : List (Fin 4) × Origin) :
    Decidable (IsWeak T e) :=
  inferInstanceAs (Decidable (_ ∧ _))

-- Every entry, together with the reverse complement of its k-mer carrying the same value.
def bothStrands (T : List (List (Fin 4) × Origin)) : List (List (Fin 4) × Origin) :=
  T.flatMap fun e => [e, (rc dnaComplement e.1, e.2)]

-- Sorting by k-mer code, which orders k-mers of one length lexicographically.
def sortByCode {β : Type*} (L : List (List (Fin 4) × β)) : List (List (Fin 4) × β) :=
  L.mergeSort fun e f => kmerCode e.1 ≤ kmerCode f.1

-- The maximal runs of consecutive entries whose k-mers share their `n`-prefix.
def prefixBlocks {β : Type*} (n : ℕ) (L : List (List (Fin 4) × β)) :
    List (List (List (Fin 4) × β)) :=
  L.splitBy fun e f => e.1.take n == f.1.take n

-- In a block, the entries whose `ℓ`-suffix is at Hamming distance one from the `ℓ`-suffix of an
-- entry recording the other species.
def suffixScan (ℓ : ℕ) (B : List (List (Fin 4) × Origin)) : List (List (Fin 4) × Origin) :=
  B.filter fun e => B.any fun f =>
    decide (HammingOne (e.1.drop (ℓ + 1)) (f.1.drop (ℓ + 1))) && inOther e.2 f.2

-- A k-mer `p ++ m :: s` with `p` of length `ℓ`, rewritten as `p ++ s ++ [m]`.
def swapMiddle (ℓ : ℕ) (w : List (Fin 4)) : List (Fin 4) :=
  w.take ℓ ++ w.drop (ℓ + 1) ++ (w.drop ℓ).take 1

-- In a block of equal `ℓ`-prefix: swap middle base and suffix, sort, and in each run of equal
-- `2ℓ`-prefix keep the entries whose middle base differs from that of an entry recording the
-- other species.
def middleScan (ℓ : ℕ) (B : List (List (Fin 4) × Origin)) : List (List (Fin 4) × Origin) :=
  (prefixBlocks (2 * ℓ) (sortByCode (B.map fun e => (swapMiddle ℓ e.1, e)))).flatMap fun G =>
    (G.filter fun x => G.any fun y =>
      (x.1.drop (2 * ℓ) != y.1.drop (2 * ℓ)) && inOther x.2.2 y.2.2).map Prod.snd

-- The entries of the sorted list of both strands that the two scans mark.
def weakMarks (ℓ : ℕ) (T : List (List (Fin 4) × Origin)) : List (List (Fin 4) × Origin) :=
  (prefixBlocks (ℓ + 1) (sortByCode (bothStrands T))).flatMap (suffixScan ℓ) ++
    (prefixBlocks ℓ (sortByCode (bothStrands T))).flatMap (middleScan ℓ)

/-- **Sort-and-scan marking of a xenograft k-mer table.** For $\ell \ge 0$ and a list $T$ of entries
$(w, o)$, each a word $w$ over `Fin 4` with a value $o$ that is host, graft or both: list every
entry together with the reverse complement of its word carrying the same value, and sort this list
by the base-4 codes of the words (`kmerCode`). In each maximal run of consecutive entries of the
sorted list whose words share their $(\ell+1)$-prefix, mark every entry with value host or graft
whose word without its first $\ell + 1$ letters is at Hamming distance 1 from the word, without its
first $\ell + 1$ letters, of an entry of the run whose value is the other species or both. In each
maximal run of consecutive entries of the sorted list whose words share their $\ell$-prefix, rewrite
each word by moving its letter at position $\ell$ (counting from $0$) behind the rest of the word,
sort the run by the codes of the rewritten words, and in each maximal run of rewritten words sharing
their $2\ell$-prefix mark every entry with value host or graft whose rewritten word, after its first
$2\ell$ letters, differs from that of an entry of the run whose value is the other species or both.
The result lists, in their order in $T$, the entries of $T$ that are marked or whose reverse
complement carrying the same value is marked.

Source: J. Zentgraf and S. Rahmann, "Fast lightweight accurate xenograft sorting", Algorithms for
Molecular Biology 16 (2021), 2, Methods, "Annotating weak k-mers". -/
def weakEntries (ℓ : ℕ) (T : List (List (Fin 4) × Origin)) : List (List (Fin 4) × Origin) :=
  T.filter fun e => e ∈ weakMarks ℓ T || (rc dnaComplement e.1, e.2) ∈ weakMarks ℓ T

section Correctness

variable {β : Type*}

theorem mem_sortByCode {L : List (List (Fin 4) × β)} {x : List (Fin 4) × β} :
    x ∈ sortByCode L ↔ x ∈ L :=
  List.mem_mergeSort

theorem pairwise_sortByCode (L : List (List (Fin 4) × β)) :
    (sortByCode L).Pairwise (fun e f => kmerCode e.1 ≤ kmerCode f.1) := by
  have h := List.pairwise_mergeSort
    (le := fun e f : List (Fin 4) × β => decide (kmerCode e.1 ≤ kmerCode f.1))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) L
  simpa [sortByCode] using h

-- Dividing by a power of four is monotone, so in a list sorted by code the k-mers sharing an
-- `n`-prefix are consecutive.
theorem take_eq_of_kmerCode_le {u w v : List (Fin 4)} {n m : ℕ} (hu : u.length = n + m)
    (hw : w.length = n + m) (hv : v.length = n + m) (h1 : kmerCode u ≤ kmerCode w)
    (h2 : kmerCode w ≤ kmerCode v) (h : u.take n = v.take n) : w.take n = u.take n := by
  have a1 : kmerCode (u.take n) ≤ kmerCode (w.take n) := by
    rw [← kmerCode_div_eq hu, ← kmerCode_div_eq hw]
    exact Nat.div_le_div_right h1
  have a2 : kmerCode (w.take n) ≤ kmerCode (v.take n) := by
    rw [← kmerCode_div_eq hw, ← kmerCode_div_eq hv]
    exact Nat.div_le_div_right h2
  rw [← h] at a2
  exact kmerCode_inj (by simp [hu, hw]) (le_antisymm a2 a1)

theorem exists_mem_prefixBlocks {L : List (List (Fin 4) × β)} {n m : ℕ}
    (hL : L.Pairwise (fun e f => kmerCode e.1 ≤ kmerCode f.1))
    (hlen : ∀ e ∈ L, e.1.length = n + m) {x z : List (Fin 4) × β} (hx : x ∈ L) (hz : z ∈ L)
    (hxz : x.1.take n = z.1.take n) : ∃ B ∈ prefixBlocks n L, x ∈ B ∧ z ∈ B :=
  exists_mem_splitBy_of_key_eq (key := fun e : List (Fin 4) × β => e.1.take n) hL
    (fun a ha b hb c hc h1 h2 h3 =>
      take_eq_of_kmerCode_le (hlen a ha) (hlen b hb) (hlen c hc) h1 h2 h3) hx hz hxz

theorem mem_of_mem_prefixBlocks {L : List (List (Fin 4) × β)} {n : ℕ} {B} {x}
    (hB : B ∈ prefixBlocks n L) (hx : x ∈ B) : x ∈ L := by
  have := List.flatten_splitBy (fun e f : List (Fin 4) × β => e.1.take n == f.1.take n) L
  rw [← this]
  exact List.mem_flatten.2 ⟨B, hB, hx⟩

theorem take_eq_of_mem_prefixBlocks {L : List (List (Fin 4) × β)} {n : ℕ} {B} {x y}
    (hB : B ∈ prefixBlocks n L) (hx : x ∈ B) (hy : y ∈ B) : x.1.take n = y.1.take n :=
  key_eq_of_isChain (key := fun e : List (Fin 4) × β => e.1.take n)
    (List.isChain_of_mem_splitBy hB) x hx y hy

end Correctness

theorem mem_bothStrands {T : List (List (Fin 4) × Origin)} {f : List (Fin 4) × Origin} :
    f ∈ bothStrands T ↔ ∃ e ∈ T, f = e ∨ f = (rc dnaComplement e.1, e.2) := by
  simp [bothStrands]

theorem rc_mem_bothStrands {T : List (List (Fin 4) × Origin)} {f : List (Fin 4) × Origin}
    (hf : f ∈ bothStrands T) : (rc dnaComplement f.1, f.2) ∈ bothStrands T := by
  obtain ⟨e, he, h | h⟩ := mem_bothStrands.1 hf
  · exact mem_bothStrands.2 ⟨e, he, Or.inr (by rw [h])⟩
  · exact mem_bothStrands.2 ⟨e, he, Or.inl (by rw [h]; simp [rc_rc dnaComplement_involutive])⟩

theorem length_of_mem_bothStrands {ℓ : ℕ} {T : List (List (Fin 4) × Origin)}
    (hT : ∀ e ∈ T, e.1.length = 2 * ℓ + 1) {f : List (Fin 4) × Origin}
    (hf : f ∈ bothStrands T) : f.1.length = 2 * ℓ + 1 := by
  obtain ⟨e, he, h | h⟩ := mem_bothStrands.1 hf
  · rw [h]
    exact hT e he
  · rw [h, length_rc]
    exact hT e he

theorem swapMiddle_append {ℓ : ℕ} {p s : List (Fin 4)} {m : Fin 4} (hp : p.length = ℓ) :
    swapMiddle ℓ (p ++ m :: s) = p ++ s ++ [m] := by
  subst hp
  simp [swapMiddle, List.drop_append]

-- Every entry the scans mark has a Hamming-one partner recording the other species.
theorem weakMarks_sound {ℓ : ℕ} {T : List (List (Fin 4) × Origin)}
    (hT : ∀ e ∈ T, e.1.length = 2 * ℓ + 1) {x : List (Fin 4) × Origin}
    (hx : x ∈ weakMarks ℓ T) :
    ∃ y ∈ bothStrands T, HammingOne x.1 y.1 ∧ inOther x.2 y.2 = true := by
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨B, hB, hxB⟩ := List.mem_flatMap.1 hx
    obtain ⟨hxB, hany⟩ := List.mem_filter.1 hxB
    obtain ⟨y, hyB, hy⟩ := List.any_eq_true.1 hany
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
    refine ⟨y, mem_sortByCode.1 (mem_of_mem_prefixBlocks hB hyB), ?_, hy.2⟩
    have hk := take_eq_of_mem_prefixBlocks hB hxB hyB
    rw [← List.take_append_drop (ℓ + 1) x.1, ← List.take_append_drop (ℓ + 1) y.1, hk]
    exact hammingOne_append_left.2 hy.1
  · obtain ⟨B, hB, hxB⟩ := List.mem_flatMap.1 hx
    obtain ⟨G, hG, hxG⟩ := List.mem_flatMap.1 hxB
    obtain ⟨X, hXG, rfl⟩ := List.mem_map.1 hxG
    obtain ⟨hXG, hany⟩ := List.mem_filter.1 hXG
    obtain ⟨Y, hYG, hY⟩ := List.any_eq_true.1 hany
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hY
    have hXB := mem_sortByCode.1 (mem_of_mem_prefixBlocks hG hXG)
    have hYB := mem_sortByCode.1 (mem_of_mem_prefixBlocks hG hYG)
    obtain ⟨e, heB, rfl⟩ := List.mem_map.1 hXB
    obtain ⟨f, hfB, rfl⟩ := List.mem_map.1 hYB
    have heL := mem_sortByCode.1 (mem_of_mem_prefixBlocks hB heB)
    have hfL := mem_sortByCode.1 (mem_of_mem_prefixBlocks hB hfB)
    refine ⟨f, hfL, ?_, hY.2⟩
    have hk := take_eq_of_mem_prefixBlocks hG hXG hYG
    obtain ⟨p, s, m, hp, hs, he⟩ := exists_middle_decomp (length_of_mem_bothStrands hT heL)
    obtain ⟨p', s', m', hp', hs', hf⟩ := exists_middle_decomp (length_of_mem_bothStrands hT hfL)
    simp only [he, hf, swapMiddle_append hp, swapMiddle_append hp'] at hk hY ⊢
    have hl : (p ++ s).length = 2 * ℓ := by simp; omega
    have hl' : (p' ++ s').length = 2 * ℓ := by simp; omega
    rw [List.take_left' hl, List.take_left' hl'] at hk
    rw [List.drop_left' hl, List.drop_left' hl'] at hY
    obtain ⟨rfl, rfl⟩ := List.append_inj hk (hp.trans hp'.symm)
    exact hammingOne_iff.2 ⟨p, s, m, m', fun h => hY.1 (by rw [h]), rfl, rfl⟩

-- Every entry with a Hamming-one partner recording the other species is marked, itself or
-- through its reverse complement.
theorem weakMarks_complete {ℓ : ℕ} {T : List (List (Fin 4) × Origin)}
    (hT : ∀ e ∈ T, e.1.length = 2 * ℓ + 1) {e f : List (Fin 4) × Origin}
    (he : e ∈ bothStrands T) (hf : f ∈ bothStrands T) (hef : HammingOne e.1 f.1)
    (ho : inOther e.2 f.2 = true) :
    e ∈ weakMarks ℓ T ∨ (rc dnaComplement e.1, e.2) ∈ weakMarks ℓ T := by
  set L := sortByCode (bothStrands T) with hLdef
  have hsorted : L.Pairwise (fun e f => kmerCode e.1 ≤ kmerCode f.1) := pairwise_sortByCode _
  have hlenL : ∀ g ∈ L, g.1.length = 2 * ℓ + 1 :=
    fun g hg => length_of_mem_bothStrands hT (mem_sortByCode.1 hg)
  -- A pair sharing its `(ℓ+1)`-prefix, with `ℓ`-suffixes at Hamming distance one, is found by
  -- the first scan.
  have hsuffix : ∀ x ∈ bothStrands T, ∀ z ∈ bothStrands T, inOther x.2 z.2 = true →
      x.1.take (ℓ + 1) = z.1.take (ℓ + 1) → HammingOne (x.1.drop (ℓ + 1)) (z.1.drop (ℓ + 1)) →
      x ∈ weakMarks ℓ T := by
    intro x hx z hz hxz hk hh
    obtain ⟨B, hB, hxB, hzB⟩ := exists_mem_prefixBlocks (m := ℓ) hsorted
      (fun g hg => by rw [hlenL g hg]; ring) (mem_sortByCode.2 hx) (mem_sortByCode.2 hz) hk
    refine List.mem_append.2 (Or.inl (List.mem_flatMap.2 ⟨B, hB, List.mem_filter.2 ⟨hxB, ?_⟩⟩))
    exact List.any_eq_true.2 ⟨z, hzB, by simp [hh, hxz]⟩
  have hlen := length_of_mem_bothStrands hT he
  rcases hammingOne_cases hlen hef with ⟨hk, hh⟩ | ⟨hk, hh⟩ | ⟨hp, hs, hm⟩
  · exact Or.inl (hsuffix e he f hf ho hk hh)
  · exact Or.inr (hsuffix _ (rc_mem_bothStrands he) _ (rc_mem_bothStrands hf) ho hk hh)
  · left
    obtain ⟨B, hB, heB, hfB⟩ := exists_mem_prefixBlocks (m := ℓ + 1) hsorted
      (fun g hg => by rw [hlenL g hg]; ring) (mem_sortByCode.2 he) (mem_sortByCode.2 hf) hp
    set B' := B.map fun g => (swapMiddle ℓ g.1, g) with hB'
    have hB'sorted := pairwise_sortByCode B'
    have hlenB : ∀ g ∈ B, g.1.length = 2 * ℓ + 1 :=
      fun g hg => hlenL g (mem_of_mem_prefixBlocks hB hg)
    have hlenB' : ∀ X ∈ sortByCode B', X.1.length = 2 * ℓ + 1 := by
      intro X hX
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (mem_sortByCode.1 hX)
      obtain ⟨p, s, m, hp, hs, hgd⟩ := exists_middle_decomp (hlenB g hg)
      simp only [hgd, swapMiddle_append hp]
      simp
      omega
    obtain ⟨p, s, m, hpl, hsl, hed⟩ := exists_middle_decomp hlen
    obtain ⟨p', s', m', hpl', hsl', hfd⟩ :=
      exists_middle_decomp (length_of_mem_bothStrands hT hf)
    have hpp : p = p' := by
      rw [hed, hfd, List.take_left' hpl, List.take_left' hpl'] at hp
      exact hp
    have hss : s = s' := by
      rw [hed, hfd] at hs
      have hdp : p.drop (ℓ + 1) = [] := List.drop_eq_nil_of_le (by omega)
      have hdp' : p'.drop (ℓ + 1) = [] := List.drop_eq_nil_of_le (by omega)
      simpa [List.drop_append, hpl, hpl', hdp, hdp'] using hs
    have hmm : m ≠ m' := by
      rw [hed, hfd] at hm
      simpa [List.getElem?_append_right, hpl, hpl'] using hm
    subst hpp hss
    have hXmem : (swapMiddle ℓ e.1, e) ∈ sortByCode B' :=
      mem_sortByCode.2 (List.mem_map.2 ⟨e, heB, rfl⟩)
    have hYmem : (swapMiddle ℓ f.1, f) ∈ sortByCode B' :=
      mem_sortByCode.2 (List.mem_map.2 ⟨f, hfB, rfl⟩)
    have hl2 : (p ++ s).length = 2 * ℓ := by simp; omega
    have hkey : (swapMiddle ℓ e.1).take (2 * ℓ) = (swapMiddle ℓ f.1).take (2 * ℓ) := by
      rw [hed, hfd, swapMiddle_append hpl, swapMiddle_append hpl, List.take_left' hl2,
        List.take_left' hl2]
    obtain ⟨G, hG, hXG, hYG⟩ := exists_mem_prefixBlocks (m := 1) hB'sorted
      (fun X hX => by rw [hlenB' X hX]) hXmem hYmem hkey
    have hd2 : (swapMiddle ℓ e.1).drop (2 * ℓ) = [m] := by
      rw [hed, swapMiddle_append hpl, List.drop_left' hl2]
    have hd2' : (swapMiddle ℓ f.1).drop (2 * ℓ) = [m'] := by
      rw [hfd, swapMiddle_append hpl, List.drop_left' hl2]
    refine List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨B, hB, ?_⟩))
    refine List.mem_flatMap.2 ⟨G, hG, List.mem_map.2 ⟨(swapMiddle ℓ e.1, e),
      List.mem_filter.2 ⟨hXG, List.any_eq_true.2 ⟨(swapMiddle ℓ f.1, f), hYG, ?_⟩⟩, rfl⟩⟩
    simp [hd2, hd2', hmm, ho]

-- The marking returns exactly the weak entries.
theorem mem_weakEntries_iff {ℓ : ℕ} {T : List (List (Fin 4) × Origin)}
    (hT : ∀ e ∈ T, e.1.length = 2 * ℓ + 1) (e : List (Fin 4) × Origin) :
    e ∈ weakEntries ℓ T ↔ IsWeak T e := by
  unfold weakEntries IsWeak
  rw [List.mem_filter]
  constructor
  · rintro ⟨heT, hm⟩
    refine ⟨heT, ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hm
    rcases hm with hm | hm
    · obtain ⟨y, hy, hxy, ho⟩ := weakMarks_sound hT hm
      obtain ⟨f, hfT, h | h⟩ := mem_bothStrands.1 hy
      · rw [h] at hxy ho
        exact ⟨f, hfT, ho, Or.inl hxy⟩
      · rw [h] at hxy ho
        exact ⟨f, hfT, ho, Or.inr hxy⟩
    · obtain ⟨y, hy, hxy, ho⟩ := weakMarks_sound hT hm
      have h' := hammingOne_rc dnaComplement_involutive.injective hxy
      rw [rc_rc dnaComplement_involutive] at h'
      obtain ⟨f, hfT, h | h⟩ := mem_bothStrands.1 hy
      · rw [h] at h' ho
        exact ⟨f, hfT, ho, Or.inr h'⟩
      · rw [h, rc_rc dnaComplement_involutive] at h'
        rw [h] at ho
        exact ⟨f, hfT, ho, Or.inl h'⟩
  · rintro ⟨heT, f, hfT, ho, hh⟩
    refine ⟨heT, ?_⟩
    have he : e ∈ bothStrands T := mem_bothStrands.2 ⟨e, heT, Or.inl rfl⟩
    have hc : e ∈ weakMarks ℓ T ∨ (rc dnaComplement e.1, e.2) ∈ weakMarks ℓ T := by
      rcases hh with hh | hh
      · exact weakMarks_complete hT he (mem_bothStrands.2 ⟨f, hfT, Or.inl rfl⟩) hh ho
      · exact weakMarks_complete hT he (f := (rc dnaComplement f.1, f.2))
          (mem_bothStrands.2 ⟨f, hfT, Or.inr rfl⟩) hh ho
    simpa using hc

/-- **Quotiented bijective hashing of canonical k-mers.** Encode nucleotides as letters of
`Fin 4` (`A`, `C`, `G`, `T` as `0`, `1`, `2`, `3`), read a word $x_1 \cdots x_n$ as the base-4
integer $\sum_i x_i 4^{n-i}$, and let the canonical code of a k-mer (`canonicalCode`) be the
larger of the codes of the k-mer and of its reverse complement. Then:

* for odd $k$, no word of length $k$ equals its reverse complement, the canonical codes of the
  words of length $k$ are exactly $4^k / 2$ numbers, and each is less than $4^k$;
* $\mathrm{rot}_k(x) = (x \bmod 2^k) \cdot 2^k + \lfloor x / 2^k \rfloor$ rotates a $2k$-bit word
  cyclically by $k$ bits: for $x < 4^k$ and $i < 2k$, bit $i$ of $\mathrm{rot}_k(x)$ is bit
  $(i + k) \bmod 2k$ of $x$;
* for natural numbers $k$, $b < 4^k$ and odd $a < 4^k$, the map
  $g_{a,b}(x) = (a \cdot (\mathrm{rot}_k(x) \oplus b)) \bmod 4^k$ (`affineHash`), where
  $\oplus$ is bitwise exclusive or, maps $K = \{0, \dots, 4^k - 1\}$ bijectively onto
  itself; some $a'$ satisfies $a a' \equiv 1 \pmod{4^k}$, and for every such $a'$ the map
  $y \mapsto \mathrm{rot}_k((a' y \bmod 4^k) \oplus b)$ is the inverse of $g_{a,b}$ on $K$;
* for such $a$, $b$ and $a'$ and $p \ge 1$ buckets, every $x \in K$, with bucket
  $f(x) = g_{a,b}(x) \bmod p$ and quotient $q(x) = \lfloor g_{a,b}(x) / p \rfloor$, satisfies
  $g_{a,b}(x) = p \, q(x) + f(x)$, is recovered from $f(x)$ and $q(x)$ as
  $x = \mathrm{rot}_k((a' (p \, q(x) + f(x)) \bmod 4^k) \oplus b)$, and has $q(x) < 2^m$ for
  $m = \max(0, \lceil 2k - \log_2 p \rceil)$, so the quotient fits in $m$ bits;
* for every $h$, each of the $h + 1$ numbers $0, \dots, h$ (which of $h$ hash functions placed
  a key, or $0$ for an empty slot) is less than $2^{\lceil \log_2 (h + 1) \rceil}$, so it fits
  in $\lceil \log_2 (h + 1) \rceil$ bits;
* for $k = 2\ell + 1$, two words of length $k$ at Hamming distance 1 (differing in exactly one
  position) share their $(\ell+1)$-prefix and have $\ell$-suffixes at Hamming distance 1, or
  their reverse complements do, or they share their $\ell$-prefix and their $\ell$-suffix and
  differ in their middle letter;
* for a list $T$ of words of length $2\ell + 1$ with values host, graft or both, the marking by
  sorting `weakEntries` returns exactly the weak entries of $T$ (`IsWeak`).

Source: J. Zentgraf and S. Rahmann, "Fast lightweight accurate xenograft sorting", Algorithms for
Molecular Biology 16 (2021), 2, Methods: "Key-value stores of canonical k-mers", "Bijective hash
functions and quotienting" (Lemma 1) and "Annotating weak k-mers" (Observation 1). -/
theorem quotiented_bijective_hashing :
    (∀ k : ℕ, Odd k →
      (∀ w : List (Fin 4), w.length = k → rc dnaComplement w ≠ w) ∧
      {x : ℕ | ∃ w : List (Fin 4), w.length = k ∧ canonicalCode w = x}.ncard = 4 ^ k / 2 ∧
      ∀ w : List (Fin 4), w.length = k → canonicalCode w < 4 ^ k) ∧
    (∀ k x i : ℕ, x < 4 ^ k → i < 2 * k →
      (rotHalves k x).testBit i = x.testBit ((i + k) % (2 * k))) ∧
    (∀ k a b : ℕ, Odd a → a < 4 ^ k → b < 4 ^ k →
      Set.BijOn (affineHash k a b) (Set.Iio (4 ^ k)) (Set.Iio (4 ^ k)) ∧
      (∃ a' : ℕ, a * a' ≡ 1 [MOD 4 ^ k]) ∧
      ∀ a' : ℕ, a * a' ≡ 1 [MOD 4 ^ k] →
        Set.InvOn (affineHashInv k a' b) (affineHash k a b) (Set.Iio (4 ^ k))
          (Set.Iio (4 ^ k))) ∧
    (∀ k a b a' p : ℕ, Odd a → a < 4 ^ k → b < 4 ^ k → a * a' ≡ 1 [MOD 4 ^ k] → 0 < p →
      ∀ x < 4 ^ k,
        affineHash k a b x = p * (affineHash k a b x / p) + affineHash k a b x % p ∧
        affineHashInv k a' b (p * (affineHash k a b x / p) + affineHash k a b x % p) = x ∧
        affineHash k a b x / p < 2 ^ (⌈(2 * k : ℝ) - Real.logb 2 p⌉).toNat) ∧
    (∀ h c : ℕ, c ≤ h → c < 2 ^ (⌈Real.logb 2 (h + 1)⌉).toNat) ∧
    (∀ (ℓ : ℕ) (u v : List (Fin 4)), u.length = 2 * ℓ + 1 → v.length = 2 * ℓ + 1 →
      HammingOne u v →
      (u.take (ℓ + 1) = v.take (ℓ + 1) ∧ HammingOne (u.drop (ℓ + 1)) (v.drop (ℓ + 1))) ∨
      ((rc dnaComplement u).take (ℓ + 1) = (rc dnaComplement v).take (ℓ + 1) ∧
        HammingOne ((rc dnaComplement u).drop (ℓ + 1)) ((rc dnaComplement v).drop (ℓ + 1))) ∨
      (u.take ℓ = v.take ℓ ∧ u.drop (ℓ + 1) = v.drop (ℓ + 1) ∧ u[ℓ]? ≠ v[ℓ]?)) ∧
    (∀ (ℓ : ℕ) (T : List (List (Fin 4) × Origin)), (∀ e ∈ T, e.1.length = 2 * ℓ + 1) →
      ∀ e, e ∈ weakEntries ℓ T ↔ IsWeak T e) :=
  ⟨fun _ hk => ⟨fun w hw => rc_dna_ne_of_odd (hw ▸ hk), ncard_canonicalCodes hk,
      fun w hw => hw ▸ canonicalCode_lt w⟩,
    fun _ _ _ hx hi => testBit_rotHalves hx hi,
    fun _ _ _ ha _ hb => ⟨bijOn_affineHash ha hb, exists_mul_modEq_one ha,
      fun _ ha' => ⟨fun _ hx => affineHashInv_affineHash ha' hb hx,
        fun _ hy => affineHash_affineHashInv ha' hb hy⟩⟩,
    fun k a b _ _ _ _ hb ha' hp x hx => ⟨(Nat.div_add_mod _ _).symm,
      by rw [Nat.div_add_mod]; exact affineHashInv_affineHash ha' hb hx,
      div_lt_two_pow_ceil hp (affineHash_lt k a b x)⟩,
    fun _ _ hc => lt_two_pow_ceil_logb hc,
    fun _ _ _ hu _ huv => hammingOne_cases hu huv,
    fun _ _ hT e => mem_weakEntries_iff hT e⟩

end Cslib.Bioinformatics.Indexing.CanonicalKmerHashing
