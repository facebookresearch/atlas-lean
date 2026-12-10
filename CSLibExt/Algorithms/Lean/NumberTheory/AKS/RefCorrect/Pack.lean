/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Ref

/-!
# Packed digit sequences

`pack x c k` is $\sum_{i < k} c_i x^i$ in any commutative semiring. At a natural-number base $pw$
with digits below $pw$ it is the base-$pw$ number with digits $c_i$ (Kronecker substitution);
at $x = X$ it is the polynomial with coefficients $c_i$. Products of packings are packings of
convolutions, and `normalize` reads base-$pw$ digits.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.AKS.Ref

open Finset

/-- **Packing.** The number (or polynomial) $\sum_{i < k} c_i x^i$ with digits (coefficients)
$c_0, \dots, c_{k-1}$ at base $x$. -/
def pack {S : Type*} [CommSemiring S] (x : S) (c : ℕ → ℕ) (k : ℕ) : S :=
  ∑ i ∈ range k, (c i : S) * x ^ i

variable {S : Type*} [CommSemiring S]

/-- **Packing no digits.** The empty packing is zero. -/
theorem pack_zero (x : S) (c : ℕ → ℕ) : pack x c 0 = 0 := by simp [pack]

/-- **Packing, lowest digit first.**
$\sum_{i < k + 1} c_i x^i = c_0 + x \sum_{i < k} c_{i+1} x^i$. -/
theorem pack_succ (x : S) (c : ℕ → ℕ) (k : ℕ) :
    pack x c (k + 1) = c 0 + x * pack x (fun i => c (i + 1)) k := by
  simp only [pack, sum_range_succ', pow_zero, mul_one, mul_sum]
  rw [add_comm]; congr 1
  refine sum_congr rfl fun i _ => by ring

/-- **Packings add digitwise.** -/
theorem pack_add (x : S) (c d : ℕ → ℕ) (k : ℕ) :
    pack x c k + pack x d k = pack x (fun i => c i + d i) k := by
  simp only [pack, ← sum_add_distrib, Nat.cast_add, add_mul]

/-- **Splitting a packing.** The first $k + m$ digits split into the lowest $k$ digits and $x^k$
times the next $m$. -/
theorem pack_split (x : S) (c : ℕ → ℕ) (k m : ℕ) :
    pack x c (k + m) = pack x c k + x ^ k * pack x (fun i => c (k + i)) m := by
  simp only [pack, sum_range_add, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => by ring

/-- **Convolution.** Coefficient $k$ of the product of $\sum_{i < r} c_i X^i$ and
$\sum_{j < r} d_j X^j$: the sum of $c_i d_j$ over $i, j < r$ with $i + j = k$. -/
def convCoeff (c d : ℕ → ℕ) (r k : ℕ) : ℕ :=
  ∑ i ∈ range r, ∑ j ∈ range r, if i + j = k then c i * d j else 0

/-- **Kronecker substitution.** The product of two packings of $r$ digits is the packing of the
$2r$ digits of their convolution. -/
theorem pack_mul (x : S) (c d : ℕ → ℕ) (r : ℕ) :
    pack x c r * pack x d r = pack x (convCoeff c d r) (r + r) := by
  simp only [pack, convCoeff, Nat.cast_sum]
  symm
  calc ∑ k ∈ range (r + r), (∑ i ∈ range r, ∑ j ∈ range r,
        ((if i + j = k then c i * d j else 0 : ℕ) : S)) * x ^ k
      = ∑ i ∈ range r, ∑ j ∈ range r, ∑ k ∈ range (r + r),
          if k = i + j then (c i : S) * x ^ i * ((d j : S) * x ^ j) else 0 := by
        simp only [sum_mul]
        rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
        refine sum_congr rfl fun k _ => ?_
        split_ifs with h1 h2 h2
        · subst h1; push_cast; ring
        · omega
        · omega
        · simp
    _ = _ := by
        rw [sum_mul]
        refine sum_congr rfl fun i hi => ?_
        rw [mul_sum]
        refine sum_congr rfl fun j hj => ?_
        rw [sum_ite_eq']
        simp only [mem_range] at hi hj
        rw [ite_eq_left_iff.2 (fun h => absurd (by simp; omega) h)]

/-- **Folded convolution digits are small.** If all digits are at most $B$, then for $k < r$ the
convolution digits of $X^k$ and $X^{k+r}$ add up to at most $r B^2$: every $i < r$ meets exactly
one $j < r$ with $i + j \in \{k, k + r\}$. -/
theorem convCoeff_add_convCoeff_le {c d : ℕ → ℕ} {B r k : ℕ} (hc : ∀ i, c i ≤ B) (hd : ∀ i, d i ≤ B)
    (hk : k < r) : convCoeff c d r k + convCoeff c d r (k + r) ≤ r * (B * B) := by
  rw [convCoeff, convCoeff, ← sum_add_distrib]
  calc _ ≤ ∑ _i ∈ range r, B * B := sum_le_sum fun i hi => ?_
    _ = r * (B * B) := by simp
  simp only [mem_range] at hi
  rw [← sum_add_distrib]
  calc _ = ∑ j ∈ range r, if j = (if i ≤ k then k - i else k + r - i) then c i * d j else 0 := by
        refine sum_congr rfl fun j hj => ?_
        simp only [mem_range] at hj
        split_ifs <;> omega
    _ ≤ B * B := by
        rw [sum_ite_eq']
        split_ifs
        all_goals first | exact Nat.mul_le_mul (hc i) (hd _) | exact Nat.zero_le _

/-- **Packings are bounded.** If the $k$ digits are less than $pw$, the packing is less than
$pw^k$. -/
theorem pack_lt {pw : ℕ} {c : ℕ → ℕ} {k : ℕ} (hc : ∀ i < k, c i < pw) : pack pw c k < pw ^ k := by
  induction k generalizing c with
  | zero => simp [pack_zero]
  | succ k ih =>
    rw [pack_succ, pow_succ']
    have h0 := hc 0 (by omega)
    have h1 := ih (c := fun i => c (i + 1)) (fun i hi => hc _ (by omega))
    nlinarith

/-- **Reading a digit.** If the $k$ digits are less than $pw$, digit $j < k$ of the packing plus
$pw^k t$ is $c_j$. -/
theorem pack_add_mul_div_mod {pw : ℕ} {c : ℕ → ℕ} {k : ℕ} (hc : ∀ i < k, c i < pw) (t : ℕ)
    {j : ℕ} (hj : j < k) : (pack pw c k + pw ^ k * t) / pw ^ j % pw = c j := by
  induction k generalizing c j with
  | zero => omega
  | succ k ih =>
    have h0 := hc 0 (by omega)
    have hpw : 0 < pw := by omega
    rw [pack_succ, pow_succ', mul_assoc, add_assoc, ← mul_add, Nat.cast_id]
    rcases j with _ | j
    · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    · rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hpw, Nat.div_eq_of_lt h0,
        zero_add]
      exact ih (c := fun i => c (i + 1)) (fun i hi => hc _ (by omega)) (by omega)

/-- **The low part.** If the $k$ digits are less than $pw$, the packing plus $pw^k t$ is the
packing modulo $pw^k$. -/
theorem pack_add_mul_mod {pw : ℕ} {c : ℕ → ℕ} {k : ℕ} (hc : ∀ i < k, c i < pw) (t : ℕ) :
    (pack pw c k + pw ^ k * t) % pw ^ k = pack pw c k := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pack_lt hc)]

/-- **The high part.** If the $k$ digits are less than $pw$, the packing plus $pw^k t$ divided by
$pw^k$ is $t$. -/
theorem pack_add_mul_div {pw : ℕ} {c : ℕ → ℕ} {k : ℕ} (hc : ∀ i < k, c i < pw) (t : ℕ) :
    (pack pw c k + pw ^ k * t) / pw ^ k = t := by
  have := pack_lt hc
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt this, zero_add]

/-- **Coefficient reduction.** `reduceCoeffs n pw k s acc sh` adds to `acc` the packing, at place
value `sh`, of the $k$ lowest base-$pw$ digits of $s$, each reduced modulo $n$. -/
theorem reduceCoeffs_eq (n pw : ℕ) (k s acc sh : ℕ) :
    reduceCoeffs n pw k s acc sh = acc + sh * pack pw (fun i => s / pw ^ i % pw % n) k := by
  induction k generalizing s acc sh with
  | zero => simp [reduceCoeffs, pack_zero]
  | succ k ih =>
    rw [reduceCoeffs, ih, pack_succ]
    simp only [pow_zero, Nat.div_one, Nat.cast_id, pow_succ', Nat.div_div_eq_div_mul]
    ring

/-- **Normal form.** `normalize n r pw s` packs the $r$ lowest base-$pw$ digits of $s$, each
reduced modulo $n$. -/
theorem normalize_eq (n r pw s : ℕ) :
    normalize n r pw s = pack pw (fun i => s / pw ^ i % pw % n) r := by
  simp [normalize, reduceCoeffs_eq]

/-- **Packing one digit.** The packing whose only nonzero digit is $v$ at place $m < k$ is
$v x^m$. -/
theorem pack_single {S : Type*} [CommSemiring S] (x : S) (m v k : ℕ) (hm : m < k) :
    pack x (fun i => if i = m then v else 0) k = v * x ^ m := by
  simp only [pack, Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul]
  rw [sum_ite_eq']
  simp [hm]

end Cslib.Algorithms.Lean.AKS.Ref
