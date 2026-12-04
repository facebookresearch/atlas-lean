/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PPML.DReLUFromMSB
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-point numbers encoded in a modular ring

A fixed-point number of length $k$ with $f$ fractional bits is a rational $\bar x \cdot 2^{-f}$
whose integer representation $\bar x$ lies in
$\mathbb{Z}_{\langle k\rangle} = \{-2^{k-1}+1, \dots, 2^{k-1}-1\}$. The fixed-point type
$\mathbb{Q}_{\langle k,f\rangle}$ is the set of these rationals, and multiplying by $2^f$ (the map
$\mathrm{int}_f$ of Catrina and Saxena) gives back the representation. Catrina and Saxena encode
$\bar x$ in a prime field as $\mathrm{fld}(\bar x) = \bar x \bmod q$ with $q > 2^k$; the results
below hold for every modulus $q > 2^k$. A product of two fixed-point numbers is brought back to
resolution $2^{-f}$ by truncating $f$ bits, and SecureML stores negative values in
$\mathbb{Z}_{2^\ell}$ in two's complement, where its truncation rounds toward zero.

## Main definitions

* `signedRange k`: the signed range $\mathbb{Z}_{\langle k\rangle}$.
* `fixedPoint k f`: the fixed-point type $\mathbb{Q}_{\langle k,f\rangle}$.
* `fld q`: the encoding $\bar x \mapsto \bar x \bmod q$, as a ring homomorphism `ℤ →+* ZMod q`.
* `truncNearest f`: truncation by $f$ bits rounding to the nearest integer with ties down.
  Truncation rounding down is the integer division `x / 2 ^ f`.

## Main statements

* `fixedPoint_samples_Icc`: for $k > 0$, $\mathbb{Q}_{\langle k,f\rangle}$ is the set of
  multiples of $2^{-f}$ in $[-2^{e-1} + 2^{-f}, 2^{e-1} - 2^{-f}]$, where $e = k - f$, and
  contains both ends.
* `fld_injOn`: for $q > 2^k$, `fld q` is injective on $\mathbb{Z}_{\langle k\rangle}$.
* `recover_of_mem`: for $q > 2^k$ and $\circ \in \{+, -, \cdot\}$, a result
  $\bar a \circ \bar b \in \mathbb{Z}_{\langle k\rangle}$ is the only element of
  $\mathbb{Z}_{\langle k\rangle}$ that `fld q` sends to
  $\mathrm{fld}(\bar a) \circ \mathrm{fld}(\bar b)$, and the signed residue `ZMod.valMinAbs`
  returns it.
* `recover_mul_counterexample`: without the range condition the recovery fails, for $k = 4$,
  $q = 17$ and $\bar a = \bar b = 7$.
* `trunc_error`: the truncation error $\delta_t$ satisfies $0 \le \delta_t < 1$ when rounding down
  and $-1/2 < \delta_t \le 1/2$ when rounding to the nearest integer with ties down.
* `mul_trunc_error`: a product of two elements of $\mathbb{Q}_{\langle k,f\rangle}$ has resolution
  $2^{-2f}$, and truncating its representation by $f$ bits changes it by $\delta_t \cdot 2^{-f}$.
* `trunc_mul_overflow_example`: the truncated product can lie outside
  $\mathbb{Z}_{\langle k\rangle}$.
* `secureML_trunc_neg`: SecureML's truncation of a negative value rounds toward zero, while an
  arithmetic right shift rounds down.

## References

* Octavian Catrina and Amitabh Saxena, *Secure Computation with Fixed-Point Numbers*, Financial
  Cryptography and Data Security 2010, LNCS 6052, §2.2, §3.1 and §3.3.
* Payman Mohassel and Yupeng Zhang, *SecureML: A System for Scalable Privacy-Preserving Machine
  Learning*, IEEE Symposium on Security and Privacy 2017, §IV-A.
-/

@[expose] public section

namespace Cslib.Crypto.PPML.FixedPointRingEncoding

open Cslib.Crypto.PPML.DReLUFromMSB (toSigned)

/-- **Fixed-point ring encoding: the signed range.** For `k : ℕ`, the set
$\mathbb{Z}_{\langle k\rangle} = \{-2^{k-1}+1, \dots, 2^{k-1}-1\}$ of the integers $\bar x$ with
$-2^{k-1} + 1 \le \bar x \le 2^{k-1} - 1$, where $k - 1$ is truncated subtraction, so that
$\mathbb{Z}_{\langle 0\rangle} = \{0\}$.

Source: Catrina and Saxena, *Secure Computation with Fixed-Point Numbers*, §2.2, for $k > 0$. -/
def signedRange (k : ℕ) : Finset ℤ := Finset.Icc (1 - 2 ^ (k - 1)) (2 ^ (k - 1) - 1)

/-- **Fixed-point ring encoding: the fixed-point type.** For `k f : ℕ`, the set
$\mathbb{Q}_{\langle k,f\rangle}$ of the rationals $\bar x \cdot 2^{-f}$ for $\bar x$ in the
signed range $\mathbb{Z}_{\langle k\rangle} = \{-2^{k-1}+1, \dots, 2^{k-1}-1\}$ (`signedRange k`),
where $k - 1$ is truncated subtraction, so that $k = 0$ gives $\{0\}$.

Source: Catrina and Saxena, *Secure Computation with Fixed-Point Numbers*, §2.2, for $k > 0$ and
$0 \le f \le k$. -/
def fixedPoint (k f : ℕ) : Set ℚ := (fun x : ℤ => (x : ℚ) / 2 ^ f) '' signedRange k

/-- **Fixed-point ring encoding: the encoding map.** For `q : ℕ`, the ring homomorphism
`ℤ →+* ZMod q` sending an integer $\bar x$ to its residue $\bar x \bmod q$. For $q = 0$,
`ZMod 0` is `ℤ` and the residue is $\bar x$ itself.

Source: Catrina and Saxena, *Secure Computation with Fixed-Point Numbers*, §2.2, which defines it
on $\mathbb{Z}_{\langle k\rangle}$ for a prime $q > 2^k$. -/
def fld (q : ℕ) : ℤ →+* ZMod q := Int.castRingHom (ZMod q)

-- Truncation by `f` bits rounding to the nearest integer with ties down, `⌈x̄ / 2 ^ f - 1 / 2⌉`
-- (`abs_sub_truncNearest_le`, `truncNearest_eq_of_eq_add_half`). It has no docstring, and so no
-- page of its own: the statements that use it give the formula.
@[nolint docBlame]
def truncNearest (f : ℕ) (x : ℤ) : ℤ := ⌈(x : ℚ) / 2 ^ f - 1 / 2⌉

@[simp] theorem mem_signedRange {k : ℕ} {x : ℤ} :
    x ∈ signedRange k ↔ 1 - 2 ^ (k - 1) ≤ x ∧ x ≤ 2 ^ (k - 1) - 1 :=
  Finset.mem_Icc

@[simp] theorem fld_apply (q : ℕ) (x : ℤ) : fld q x = x := rfl

-- Twice an element of `ℤ⟨k⟩` is less than `2 ^ k` in absolute value.
private theorem two_mul_abs_lt {k : ℕ} {x : ℤ} (hx : x ∈ signedRange k) : 2 * |x| < 2 ^ k := by
  rw [mem_signedRange] at hx
  rcases k with _ | k
  · have hx0 : x = 0 := by norm_num at hx; omega
    simp [hx0]
  · rw [Nat.add_sub_cancel] at hx
    rw [pow_succ]
    have h := abs_le.mpr (⟨by linarith, by linarith⟩ : -(2 ^ k - 1) ≤ x ∧ x ≤ 2 ^ k - 1)
    linarith

-- The signed residue `ZMod.valMinAbs`, the representative in `(-q/2, q/2]`, inverts `fld q` on
-- `ℤ⟨k⟩` when `2 ^ k < q`.
theorem valMinAbs_fld {k q : ℕ} (hq : 2 ^ k < q) {x : ℤ} (hx : x ∈ signedRange k) :
    (fld q x).valMinAbs = x := by
  have : NeZero q := NeZero.of_pos (lt_of_le_of_lt (Nat.zero_le _) hq)
  have h := two_mul_abs_lt hx
  have hq' : (2 : ℤ) ^ k < q := by exact_mod_cast hq
  have h1 := neg_abs_le x
  have h2 := le_abs_self x
  rw [ZMod.valMinAbs_spec]
  exact ⟨rfl, by linarith, by linarith⟩

/-- **Fixed-point ring encoding: the encoding is injective.** For every $q > 2^k$, the map
`fld q` is injective on $\mathbb{Z}_{\langle k\rangle}$.

Source: Catrina and Saxena, *Secure Computation with Fixed-Point Numbers*, §2.2, who take $q$
prime and write $\mathrm{fld}^{-1}$ for the inverse on its image. -/
theorem fld_injOn {k q : ℕ} (hq : 2 ^ k < q) : Set.InjOn (fld q) (signedRange k) := by
  intro x hx y hy hxy
  rw [← valMinAbs_fld hq hx, ← valMinAbs_fld hq hy, hxy]

-- An element of `ℤ⟨k⟩` is the only element of `ℤ⟨k⟩` with its residue, and `valMinAbs`
-- returns it.
private theorem unique_preimage {k q : ℕ} (hq : 2 ^ k < q) {c : ℤ} (hc : c ∈ signedRange k) :
    (fld q c).valMinAbs = c ∧ ∀ x ∈ signedRange k, fld q x = fld q c ↔ x = c :=
  ⟨valMinAbs_fld hq hc, fun _ hx => ⟨fun h => fld_injOn hq hx hc h, fun h => h ▸ rfl⟩⟩

/-- **Fixed-point ring encoding: results in range are recovered.** Let $q > 2^k$ and let
$\bar a, \bar b$ be integers, for instance in $\mathbb{Z}_{\langle k\rangle}$. For each
$\circ \in \{+, -, \cdot\}$, if $\bar a \circ \bar b \in \mathbb{Z}_{\langle k\rangle}$, then
$\bar a \circ \bar b$ is the only $\bar x \in \mathbb{Z}_{\langle k\rangle}$ with
$\mathrm{fld}(\bar x) = \mathrm{fld}(\bar a) \circ \mathrm{fld}(\bar b)$, and the signed residue
`ZMod.valMinAbs` of $\mathrm{fld}(\bar a) \circ \mathrm{fld}(\bar b)$ is $\bar a \circ \bar b$.

Source: Catrina and Saxena, *Secure Computation with Fixed-Point Numbers*, §2.2, which states the
identity $\bar a \circ \bar b = \mathrm{fld}^{-1}(\mathrm{fld}(\bar a) \circ \mathrm{fld}(\bar b))$
for $\bar a, \bar b \in \mathbb{Z}_{\langle k\rangle}$ without the range condition, and §3.3,
which computes a product "if overflow does not occur". -/
theorem recover_of_mem {k q : ℕ} (hq : 2 ^ k < q) (a b : ℤ) :
    (a + b ∈ signedRange k → (fld q a + fld q b).valMinAbs = a + b ∧
      ∀ x ∈ signedRange k, fld q x = fld q a + fld q b ↔ x = a + b) ∧
    (a - b ∈ signedRange k → (fld q a - fld q b).valMinAbs = a - b ∧
      ∀ x ∈ signedRange k, fld q x = fld q a - fld q b ↔ x = a - b) ∧
    (a * b ∈ signedRange k → (fld q a * fld q b).valMinAbs = a * b ∧
      ∀ x ∈ signedRange k, fld q x = fld q a * fld q b ↔ x = a * b) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [← map_add (fld q)]
    exact unique_preimage hq h
  · rw [← map_sub (fld q)]
    exact unique_preimage hq h
  · rw [← map_mul (fld q)]
    exact unique_preimage hq h

/-- **Fixed-point ring encoding: recovery needs the range condition.** For $k = 4$ and
$q = 17 > 2^4$: $7 \in \mathbb{Z}_{\langle 4\rangle}$ but
$7 \cdot 7 = 49 \notin \mathbb{Z}_{\langle 4\rangle}$, and
$\mathrm{fld}(7)\,\mathrm{fld}(7) = 15 = \mathrm{fld}(-2)$ in `ZMod 17` with
$-2 \in \mathbb{Z}_{\langle 4\rangle}$. So $-2$, not $49$, is the only element of
$\mathbb{Z}_{\langle 4\rangle}$ that `fld 17` sends to $\mathrm{fld}(7)\,\mathrm{fld}(7)$, and it
is the signed residue `ZMod.valMinAbs` of $\mathrm{fld}(7)\,\mathrm{fld}(7)$.

Source: Catrina and Saxena, *Secure Computation with Fixed-Point Numbers*, §2.2, for
$\mathbb{Z}_{\langle k\rangle}$, $\mathrm{fld}$ and the identity printed without the range
condition; the instance is not in the source. -/
theorem recover_mul_counterexample :
    2 ^ 4 < 17 ∧ (7 : ℤ) ∈ signedRange 4 ∧ 7 * 7 ∉ signedRange 4 ∧
      fld 17 7 * fld 17 7 = 15 ∧ fld 17 (-2) = 15 ∧ -2 ∈ signedRange 4 ∧
      (fld 17 7 * fld 17 7).valMinAbs = -2 ∧
      ∀ x ∈ signedRange 4, fld 17 x = fld 17 7 * fld 17 7 ↔ x = -2 := by
  have h49 : fld 17 7 * fld 17 7 = fld 17 (-2) := by decide
  have hm : (-2 : ℤ) ∈ signedRange 4 := by decide
  have hu := unique_preimage (q := 17) (by norm_num) hm
  refine ⟨by norm_num, by decide, by decide, by decide, by decide, hm, ?_, ?_⟩
  · rw [h49]
    exact hu.1
  · rw [h49]
    exact hu.2

/-- **Fixed-point ring encoding: the fixed-point type samples an interval.** For $k > 0$ and
every $f$, let $e = k - f$ (an integer exponent). Then $\mathbb{Q}_{\langle k,f\rangle}$ is the set
of rationals of the form $m \cdot 2^{-f}$ with $m \in \mathbb{Z}$ that lie in
$[-2^{e-1} + 2^{-f}, 2^{e-1} - 2^{-f}]$, and both ends of this interval are in
$\mathbb{Q}_{\langle k,f\rangle}$.

Source: Catrina and Saxena, *Secure Computation with Fixed-Point Numbers*, §2.2, which describes
$\mathbb{Q}_{\langle k,f\rangle}$ this way for $k > 0$ and $f \le k$. -/
theorem fixedPoint_samples_Icc {k : ℕ} (hk : 0 < k) (f : ℕ) :
    fixedPoint k f = {x : ℚ | (∃ m : ℤ, (m : ℚ) / 2 ^ f = x) ∧
        x ∈ Set.Icc (-(2 : ℚ) ^ ((k : ℤ) - f - 1) + 2 ^ (-(f : ℤ)))
          ((2 : ℚ) ^ ((k : ℤ) - f - 1) - 2 ^ (-(f : ℤ)))} ∧
      -(2 : ℚ) ^ ((k : ℤ) - f - 1) + 2 ^ (-(f : ℤ)) ∈ fixedPoint k f ∧
      (2 : ℚ) ^ ((k : ℤ) - f - 1) - 2 ^ (-(f : ℤ)) ∈ fixedPoint k f := by
  have h2 : (0 : ℚ) < 2 ^ f := by positivity
  have he : (2 : ℚ) ^ ((k : ℤ) - f - 1) = 2 ^ (k - 1) / 2 ^ f := by
    rw [show (k : ℤ) - f - 1 = ((k - 1 : ℕ) : ℤ) - f by omega, zpow_sub₀ two_ne_zero,
      zpow_natCast, zpow_natCast]
  have hf : (2 : ℚ) ^ (-(f : ℤ)) = 1 / 2 ^ f := by rw [zpow_neg, zpow_natCast, one_div]
  have hlo : -(2 : ℚ) ^ ((k : ℤ) - f - 1) + 2 ^ (-(f : ℤ)) =
      ((1 - 2 ^ (k - 1) : ℤ) : ℚ) / 2 ^ f := by
    rw [he, hf]
    push_cast
    ring
  have hhi : (2 : ℚ) ^ ((k : ℤ) - f - 1) - 2 ^ (-(f : ℤ)) =
      ((2 ^ (k - 1) - 1 : ℤ) : ℚ) / 2 ^ f := by
    rw [he, hf]
    push_cast
    ring
  have hone : (1 : ℤ) ≤ 2 ^ (k - 1) := one_le_pow₀ (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [fixedPoint, Set.mem_image, Finset.mem_coe, mem_signedRange, Set.mem_ofPred_eq,
      Set.mem_Icc, hlo, hhi]
    constructor
    · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
      exact ⟨⟨m, rfl⟩, (div_le_div_iff_of_pos_right h2).2 (by exact_mod_cast hm1),
        (div_le_div_iff_of_pos_right h2).2 (by exact_mod_cast hm2)⟩
    · rintro ⟨⟨m, rfl⟩, h1, h3⟩
      exact ⟨m, ⟨by exact_mod_cast (div_le_div_iff_of_pos_right h2).1 h1,
        by exact_mod_cast (div_le_div_iff_of_pos_right h2).1 h3⟩, rfl⟩
  · rw [hlo]
    exact ⟨1 - 2 ^ (k - 1), mem_signedRange.2 ⟨le_rfl, by linarith⟩, rfl⟩
  · rw [hhi]
    exact ⟨2 ^ (k - 1) - 1, mem_signedRange.2 ⟨by linarith, le_rfl⟩, rfl⟩

-- The integer division `x / 2 ^ f` is the floor of `x / 2 ^ f` in `ℚ`.
private theorem floor_div_two_pow (f : ℕ) (x : ℤ) : ⌊(x : ℚ) / 2 ^ f⌋ = x / 2 ^ f := by
  have h := Rat.floor_intCast_div_natCast x (2 ^ f)
  push_cast at h
  exact h

/-- **Fixed-point ring encoding: the truncation error.** For every integer $\bar x$ and every
$f$, let $\delta_t = \bar x / 2^f - \mathrm{trunc}(\bar x, f)$. Rounding down,
$\mathrm{trunc}(\bar x, f) = \lfloor \bar x / 2^f \rfloor$ (the integer division `x / 2 ^ f`),
gives $0 \le \delta_t < 1$; rounding to the nearest integer with ties down,
$\mathrm{trunc}(\bar x, f) = \lceil \bar x / 2^f - 1/2 \rceil$, gives $-1/2 < \delta_t \le 1/2$.

Source: Catrina and Saxena, *Secure Computation with Fixed-Point Numbers*, §3.1, for both bounds;
it says "rounds to the nearest integer", and its bound $-0.5 < \delta_t \le 0.5$ is what makes
ties go down. -/
theorem trunc_error (f : ℕ) (x : ℤ) :
    (0 ≤ (x : ℚ) / 2 ^ f - ((x / 2 ^ f : ℤ) : ℚ) ∧ (x : ℚ) / 2 ^ f - ((x / 2 ^ f : ℤ) : ℚ) < 1) ∧
      (-(1 / 2) < (x : ℚ) / 2 ^ f - truncNearest f x ∧
        (x : ℚ) / 2 ^ f - truncNearest f x ≤ 1 / 2) := by
  have h1 := Int.floor_le ((x : ℚ) / 2 ^ f)
  have h2 := Int.lt_floor_add_one ((x : ℚ) / 2 ^ f)
  have h3 := Int.le_ceil ((x : ℚ) / 2 ^ f - 1 / 2)
  have h4 := Int.ceil_lt_add_one ((x : ℚ) / 2 ^ f - 1 / 2)
  rw [floor_div_two_pow] at h1 h2
  simp only [truncNearest]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

-- `truncNearest f x` is an integer nearest to `x / 2 ^ f`.
theorem abs_sub_truncNearest_le (f : ℕ) (x n : ℤ) :
    |(x : ℚ) / 2 ^ f - truncNearest f x| ≤ |(x : ℚ) / 2 ^ f - n| := by
  obtain ⟨-, h1, h2⟩ := trunc_error f x
  have hc : |(x : ℚ) / 2 ^ f - truncNearest f x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, h2⟩
  rcases lt_trichotomy n (truncNearest f x) with h | h | h
  · have h' : (n : ℚ) + 1 ≤ truncNearest f x := by exact_mod_cast h
    exact hc.trans (le_abs.mpr (Or.inl (by linarith)))
  · rw [h]
  · have h' : (truncNearest f x : ℚ) + 1 ≤ n := by exact_mod_cast h
    exact hc.trans (le_abs.mpr (Or.inr (by linarith)))

-- A tie goes down: if `x / 2 ^ f = n + 1 / 2`, then `truncNearest f x = n`.
theorem truncNearest_eq_of_eq_add_half {f : ℕ} {x n : ℤ} (h : (x : ℚ) / 2 ^ f = n + 1 / 2) :
    truncNearest f x = n := by
  rw [truncNearest, h, add_sub_cancel_right, Int.ceil_intCast]

/-- **Fixed-point ring encoding: truncating a product.** Let
$\tilde x, \tilde y \in \mathbb{Q}_{\langle k,f\rangle}$. Then $\tilde x = \bar a \cdot 2^{-f}$ and
$\tilde y = \bar b \cdot 2^{-f}$ with $\bar a, \bar b \in \mathbb{Z}_{\langle k\rangle}$, and
$\tilde x \tilde y = \bar a \bar b \cdot 2^{-2f}$, of resolution $2^{-2f}$. With
$\bar d = \lfloor \bar a \bar b / 2^f \rfloor$ (rounding down, the integer division
`a * b / 2 ^ f`), $0 \le \tilde x \tilde y - \bar d \cdot 2^{-f} < 2^{-f}$; with
$\bar d = \lceil \bar a \bar b / 2^f - 1/2 \rceil$ (rounding to the nearest integer with ties
down), $-2^{-f}/2 < \tilde x \tilde y - \bar d \cdot 2^{-f} \le 2^{-f}/2$.

Source: Catrina and Saxena, *Secure Computation with Fixed-Point Numbers*, §3.3 (resolution
$2^{-2f}$ and error $\delta_t \cdot 2^{-f}$), with the bounds on $\delta_t$ from §3.1. -/
theorem mul_trunc_error {k f : ℕ} {x y : ℚ} (hx : x ∈ fixedPoint k f)
    (hy : y ∈ fixedPoint k f) :
    ∃ a ∈ signedRange k, ∃ b ∈ signedRange k, x = a / 2 ^ f ∧ y = b / 2 ^ f ∧
      x * y = ((a * b : ℤ) : ℚ) / 2 ^ (2 * f) ∧
      (0 ≤ x * y - ((a * b / 2 ^ f : ℤ) : ℚ) / 2 ^ f ∧
        x * y - ((a * b / 2 ^ f : ℤ) : ℚ) / 2 ^ f < 1 / 2 ^ f) ∧
      (-(1 / 2 / 2 ^ f) < x * y - truncNearest f (a * b) / 2 ^ f ∧
        x * y - truncNearest f (a * b) / 2 ^ f ≤ 1 / 2 / 2 ^ f) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  have h2 : (0 : ℚ) < 2 ^ f := by positivity
  have key : ∀ d : ℤ, (a : ℚ) / 2 ^ f * (b / 2 ^ f) - d / 2 ^ f =
      (((a * b : ℤ) : ℚ) / 2 ^ f - d) / 2 ^ f := by
    intro d
    push_cast
    field_simp
  obtain ⟨⟨d1, d2⟩, n1, n2⟩ := trunc_error f (a * b)
  refine ⟨a, ha, b, hb, rfl, rfl, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · push_cast
    rw [two_mul, pow_add]
    field_simp
  · rw [key]
    exact div_nonneg d1 h2.le
  · rw [key]
    exact (div_lt_div_iff_of_pos_right h2).2 d2
  · rw [key, ← neg_div]
    exact (div_lt_div_iff_of_pos_right h2).2 n1
  · rw [key]
    exact (div_le_div_iff_of_pos_right h2).2 n2

/-- **Fixed-point ring encoding: a truncated product can overflow.** For $k = 4$ and $f = 1$,
$7 \in \mathbb{Z}_{\langle 4\rangle}$, and truncating $7 \cdot 7 = 49$ by one bit gives $24$
both when rounding down, $\lfloor 49 / 2 \rfloor$ (the integer division `7 * 7 / 2 ^ 1`), and
when rounding to the nearest integer with ties down, $\lceil 49 / 2 - 1/2 \rceil$, but
$24 \notin \mathbb{Z}_{\langle 4\rangle}$.

Source: Catrina and Saxena, *Secure Computation with Fixed-Point Numbers*, §3.3, which notes that
the output overflows once $\bar a \bar b$ reaches $k + f$ bits; the instance is not theirs. -/
theorem trunc_mul_overflow_example :
    (7 : ℤ) ∈ signedRange 4 ∧ (7 * 7 : ℤ) / 2 ^ 1 = 24 ∧ truncNearest 1 (7 * 7) = 24 ∧
      (24 : ℤ) ∉ signedRange 4 := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  rw [truncNearest, Int.ceil_eq_iff]
  norm_num

/-- **Fixed-point ring encoding: SecureML's truncation rounds toward zero.** Let $z < 0$ with
$-2^\ell \le 2z$, stored in $\mathbb{Z}_{2^\ell}$ as $2^\ell - |z|$: its two's-complement reading
`toSigned` is $z$. Its truncation by $\ell_D$ bits,
$(2^\ell - \lfloor |z| / 2^{\ell_D} \rfloor) \bmod 2^\ell$, reads as `Int.tdiv z (2 ^ ℓD)`, the
quotient $z / 2^{\ell_D}$ rounded toward zero. The arithmetic right shift `BitVec.sshiftRight` of
the stored $\ell$-bit word by $\ell_D$ bits reads as `z >>> ℓD`, the quotient rounded down, and
the truncation exceeds it by $1$ unless $2^{\ell_D}$ divides $z$.

Source: Mohassel and Zhang, *SecureML: A System for Scalable Privacy-Preserving Machine Learning*,
§IV-A, for the storage $2^\ell - |z|$ of a negative $z$ and its truncation
$2^\ell - \lfloor |z| / 2^{\ell_D} \rfloor$; the comparisons with rounding toward zero and with the
arithmetic right shift are not in the source. -/
theorem secureML_trunc_neg {ℓ ℓD : ℕ} {z : ℤ} (hz : z < 0) (hzℓ : -(2 : ℤ) ^ ℓ ≤ 2 * z) :
    toSigned ℓ (2 ^ ℓ - z.natAbs) = z ∧
      toSigned ℓ ((2 ^ ℓ - z.natAbs / 2 ^ ℓD) % 2 ^ ℓ) = z.tdiv (2 ^ ℓD) ∧
      ((BitVec.ofNat ℓ (2 ^ ℓ - z.natAbs)).sshiftRight ℓD).toInt = z >>> ℓD ∧
      z.tdiv (2 ^ ℓD) = (z >>> ℓD) + if (2 : ℤ) ^ ℓD ∣ z then 0 else 1 := by
  have hn : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos hz.le
  have hP : ((2 ^ ℓ : ℕ) : ℤ) = 2 ^ ℓ := by push_cast; rfl
  have hle : z.natAbs ≤ 2 ^ ℓ := by
    have : (z.natAbs : ℤ) ≤ ((2 ^ ℓ : ℕ) : ℤ) := by rw [hn, hP]; linarith
    exact_mod_cast this
  have hdiv : z.natAbs / 2 ^ ℓD ≤ z.natAbs := Nat.div_le_self _ _
  -- the stored word reads as `z`
  have hstore : toSigned ℓ (2 ^ ℓ - z.natAbs) = z := by
    rw [toSigned, BitVec.toInt_ofNat', Nat.cast_sub hle, sub_eq_add_neg, hn, neg_neg,
      add_comm, Int.add_bmod_right]
    apply Int.bmod_eq_of_le_mul_two <;> rw [hP] <;> linarith
  refine ⟨hstore, ?_, ?_, ?_⟩
  · have hm : ((z.natAbs / 2 ^ ℓD : ℕ) : ℤ) ≤ z.natAbs := by exact_mod_cast hdiv
    have hm0 : (0 : ℤ) ≤ ((z.natAbs / 2 ^ ℓD : ℕ) : ℤ) := Int.natCast_nonneg _
    have hpos : (0 : ℤ) < 2 ^ ℓ := by positivity
    rw [toSigned, BitVec.toInt_ofNat', Int.natCast_emod, Int.emod_bmod,
      Nat.cast_sub (hdiv.trans hle), sub_eq_add_neg, add_comm, Int.add_bmod_right,
      Int.bmod_eq_of_le_mul_two (by rw [hP]; linarith) (by rw [hP]; linarith)]
    have hz' : z = -(z.natAbs : ℤ) := by rw [hn, neg_neg]
    conv_rhs => rw [hz']
    rw [Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by positivity)]
    push_cast
    rfl
  · rw [BitVec.toInt_sshiftRight]
    change toSigned ℓ (2 ^ ℓ - z.natAbs) >>> ℓD = z >>> ℓD
    rw [hstore]
  · rw [Int.tdiv_eq_ediv, Int.shiftRight_eq_div_pow]
    have hpos : (0 : ℤ) < 2 ^ ℓD := by positivity
    push_cast
    by_cases h : (2 : ℤ) ^ ℓD ∣ z
    · simp [h]
    · simp [h, not_le.mpr hz, Int.sign_eq_one_of_pos hpos]

end Cslib.Crypto.PPML.FixedPointRingEncoding
