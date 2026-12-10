/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.NumberTheory.AKS.RefCorrect.Pack
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.LinearCombination

/-!
# The packed congruence test

A polynomial over $\mathbb{Z}/n\mathbb{Z}$ reduced modulo $X^r - 1$ is packed into one natural
number at base $pw = 2^w$, one coefficient in $[0, n)$ per digit (`Packs`). `polyMulMod` multiplies
packed forms, `polyPowLoop` raises them to a power by repeated squaring, and equal packed forms
are packed forms of polynomials with equal remainders, so `polyCheckRef n r a` decides the AKS
congruence `CongHolds n r a` once $w$ = `width n r` is wide enough.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.AKS.Ref

open Finset Polynomial

variable {R : Type*} [CommRing R]

/-- **Coefficients of a packed polynomial.** Coefficient $j$ of $\sum_{i < k} c_i X^i$ is $c_j$
for $j < k$ and $0$ otherwise. -/
theorem coeff_pack_X (c : ℕ → ℕ) (k j : ℕ) :
    (pack (X : R[X]) c k).coeff j = if j < k then (c j : R) else 0 := by
  simp only [pack, ← map_natCast (C : R →+* R[X])]
  rw [finsetSum_coeff]
  simp

private theorem degree_X_pow_sub_one' [Nontrivial R] {r : ℕ} (hr : 0 < r) :
    (X ^ r - 1 : R[X]).degree = r := by
  rw [← C_1, degree_X_pow_sub_C hr]

/-- **Short polynomials are remainders.** A polynomial $\sum_{i < r} c_i X^i$ is its own remainder
modulo $X^r - 1$. -/
theorem pack_X_modByMonic [Nontrivial R] (c : ℕ → ℕ) {r : ℕ} (hr : 0 < r) :
    pack (X : R[X]) c r %ₘ (X ^ r - 1) = pack X c r := by
  rw [(modByMonic_eq_self_iff (monic_X_pow_sub_one hr.ne')).2]
  rw [degree_X_pow_sub_one' hr, degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_pack_X, ite_eq_right (by omega)]

/-- **Packed forms.** The number $s$ is a packed form of $f \in (\mathbb{Z}/n\mathbb{Z})[X]$
modulo $X^r - 1$ at base $pw$: $s = \sum_{i < r} c_i \, pw^i$ with digits $c_i < n$, and the
remainder of $f$ modulo $X^r - 1$ is $\sum_{i < r} c_i X^i$. -/
def Packs (n r pw s : ℕ) (f : (ZMod n)[X]) : Prop :=
  ∃ c : ℕ → ℕ, (∀ i, c i < n) ∧ s = pack pw c r ∧ f %ₘ (X ^ r - 1) = pack X c r

variable {n r pw : ℕ}

/-- **Packed forms see only remainders.** A packed form of $f$ is one of every $g$ congruent to
$f$ modulo $X^r - 1$. -/
theorem Packs.congr {s : ℕ} {f g : (ZMod n)[X]} (hr : 0 < r) (h : Packs n r pw s f)
    (hfg : (X ^ r - 1 : (ZMod n)[X]) ∣ f - g) : Packs n r pw s g := by
  obtain ⟨c, hc, hs, hf⟩ := h
  exact ⟨c, hc, hs, (modByMonic_eq_of_dvd_sub (monic_X_pow_sub_one hr.ne') hfg).symm.trans hf⟩

/-- **Coefficients reduce modulo `n`.** In $(\mathbb{Z}/n\mathbb{Z})[X]$, reducing each
coefficient modulo $n$ does not change a packed polynomial. -/
theorem pack_X_natCast_mod (c : ℕ → ℕ) (k : ℕ) :
    pack (X : (ZMod n)[X]) (fun i => c i % n) k = pack X c k := by
  refine sum_congr rfl fun i _ => ?_
  rw [← map_natCast (C : ZMod n →+* (ZMod n)[X]), ZMod.natCast_mod, map_natCast]

/-- **Normal forms are packed forms.** `normalize n r pw s` is the packed form of the polynomial
whose coefficients are the $r$ lowest base-$pw$ digits of $s$. -/
theorem packs_normalize [hn : Fact (1 < n)] (hr : 0 < r) (s : ℕ) :
    Packs n r pw (normalize n r pw s) (pack X (fun i => s / pw ^ i % pw) r) := by
  have hn0 : 0 < n := by have := hn.out; omega
  refine ⟨fun i => s / pw ^ i % pw % n, fun i => Nat.mod_lt _ hn0, normalize_eq _ _ _ _, ?_⟩
  rw [pack_X_modByMonic _ hr, pack_X_natCast_mod]

/-- **Normal forms of packings.** If $s$ packs $r$ digits $d_i < pw$, then `normalize n r pw s` is
the packed form of $\sum_{i < r} d_i X^i$. -/
theorem packs_normalize_of_eq [Fact (1 < n)] (hr : 0 < r) {s : ℕ} {d : ℕ → ℕ}
    (hd : ∀ i < r, d i < pw)
    (hs : s = pack pw d r) : Packs n r pw (normalize n r pw s) (pack X d r) := by
  have := packs_normalize (n := n) (pw := pw) hr s
  convert this using 1
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have := pack_add_mul_div_mod hd 0 hi
  rw [mul_zero, add_zero, ← hs] at this
  dsimp only
  rw [this]

/-- **Packed products.** If $r (n - 1)^2 < pw$, `polyMulMod` takes packed forms of $f$ and $g$ to
a packed form of $f g$: the convolution digits of the product need no carry, and adding the
high half to the low half folds the product modulo $X^r - 1$ with digits still below $pw$. -/
theorem packs_polyMulMod [Fact (1 < n)] (hr : 0 < r) (hpw : r * ((n - 1) * (n - 1)) < pw)
    {a b : ℕ} {f g : (ZMod n)[X]} (ha : Packs n r pw a f) (hb : Packs n r pw b g) :
    Packs n r pw (polyMulMod n r pw a b) (f * g) := by
  obtain ⟨c, hc, rfl, hf⟩ := ha
  obtain ⟨d, hd, rfl, hg⟩ := hb
  set e := convCoeff c d r with he
  have hbound : ∀ k < r, e k + e (r + k) < pw := fun k hk => by
    rw [Nat.add_comm r k]
    exact (convCoeff_add_convCoeff_le (B := n - 1) (fun i => by have := hc i; omega)
      (fun i => by have := hd i; omega) hk).trans_lt hpw
  have hmulN :
      pack pw c r * pack pw d r = pack pw e r + pw ^ r * pack pw (fun i => e (r + i)) r := by
    rw [pack_mul, pack_split]
  have he1 : ∀ k < r, e k < pw := fun k hk => by have := hbound k hk; omega
  have hsum : pack pw c r * pack pw d r % pw ^ r + pack pw c r * pack pw d r / pw ^ r =
      pack pw (fun i => e i + e (r + i)) r := by
    rw [hmulN, pack_add_mul_mod he1, pack_add_mul_div he1, pack_add]
  have key := packs_normalize_of_eq (n := n) hr hbound hsum
  rw [polyMulMod]
  refine key.congr hr ?_
  -- polynomial side
  have hfx := modByMonic_add_div f (X ^ r - 1)
  have hgx := modByMonic_add_div g (X ^ r - 1)
  rw [hf] at hfx
  rw [hg] at hgx
  have hmulX : pack (X : (ZMod n)[X]) c r * pack X d r =
      pack X e r + X ^ r * pack X (fun i => e (r + i)) r := by
    rw [pack_mul, pack_split]
  have haddX := pack_add (X : (ZMod n)[X]) e (fun i => e (r + i)) r
  refine ⟨-pack X (fun i => e (r + i)) r - pack X c r * (g /ₘ (X ^ r - 1)) -
    (f /ₘ (X ^ r - 1)) * pack X d r - (X ^ r - 1) * (f /ₘ (X ^ r - 1)) * (g /ₘ (X ^ r - 1)), ?_⟩
  linear_combination g * hfx + (pack X c r + (X ^ r - 1) * (f /ₘ (X ^ r - 1))) * hgx - hmulX -
    haddX

/-- **Packed powers.** If $e < 2^{fuel}$, repeated squaring over `fuel` bits takes packed forms of
$F$ and $B$ to a packed form of $F B^e$. -/
theorem packs_polyPowLoop [Fact (1 < n)] (hr : 0 < r) (hpw : r * ((n - 1) * (n - 1)) < pw)
    (fuel : ℕ) {e base acc : ℕ} {F B : (ZMod n)[X]} (hacc : Packs n r pw acc F)
    (hbase : Packs n r pw base B) (he : e < 2 ^ fuel) :
    Packs n r pw (polyPowLoop n r pw fuel e base acc) (F * B ^ e) := by
  induction fuel generalizing e base acc F B with
  | zero =>
    obtain rfl : e = 0 := by simpa using he
    simpa [polyPowLoop] using hacc
  | succ k ih =>
    rw [polyPowLoop]
    have hb2 := packs_polyMulMod hr hpw hbase hbase
    have he2 : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
    split_ifs with h
    · have := ih (packs_polyMulMod hr hpw hacc hbase) hb2 he2
      convert this using 1
      conv_lhs => rw [← Nat.div_add_mod e 2, h]
      ring
    · have := ih hacc hb2 he2
      convert this using 1
      have h0 : e % 2 = 0 := by omega
      conv_lhs => rw [← Nat.div_add_mod e 2, h0]
      ring

/-- **Equal packed forms.** If $n \le pw$, two packed forms are equal exactly when their
polynomials have equal remainders modulo $X^r - 1$. -/
theorem packs_eq_iff [Fact (1 < n)] (hpw : n ≤ pw) {s t : ℕ} {f g : (ZMod n)[X]}
    (hs : Packs n r pw s f) (ht : Packs n r pw t g) :
    s = t ↔ f %ₘ (X ^ r - 1) = g %ₘ (X ^ r - 1) := by
  obtain ⟨c, hc, rfl, hf⟩ := hs
  obtain ⟨d, hd, rfl, hg⟩ := ht
  rw [hf, hg]
  have hc' : ∀ i < r, c i < pw := fun i _ => (hc i).trans_le hpw
  have hd' : ∀ i < r, d i < pw := fun i _ => (hd i).trans_le hpw
  constructor
  · intro h
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have e1 := pack_add_mul_div_mod hc' 0 hi
    have e2 := pack_add_mul_div_mod hd' 0 hi
    rw [h] at e1
    rw [← e1.symm.trans e2]
  · intro h
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have := congrArg (fun p => p.coeff i) h
    simp only [coeff_pack_X, hi, ite_true] at this
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hc i), Nat.mod_eq_of_lt (hd i)] at this
    rw [this]

/-- **Packed binomials.** If $m < r$ and $a + 1 < pw$, the normal form of $pw^m + a$ is a packed
form of $X^m + a$. -/
theorem packs_pow_add [Fact (1 < n)] (hr : 0 < r) {m a : ℕ} (hm : m < r) (ha : a + 1 < pw) :
    Packs n r pw (normalize n r pw (pw ^ m + a)) (X ^ m + C (a : ZMod n)) := by
  have hd : ∀ i < r, (fun i => (if i = m then 1 else 0) + (if i = 0 then a else 0)) i
      < pw := fun i _ => by dsimp only; split_ifs <;> omega
  have hs : pw ^ m + a = pack pw (fun i => (if i = m then 1 else 0) +
      (if i = 0 then a else 0)) r := by
    rw [← pack_add, pack_single _ _ _ _ hm, pack_single _ _ _ _ hr]
    simp
  convert packs_normalize_of_eq (n := n) hr hd hs using 1
  rw [← pack_add, pack_single _ _ _ _ hm, pack_single _ _ _ _ hr]
  simp

/-- **Powers of `X` modulo `X ^ r - 1`.** $X^r - 1$ divides $X^n - X^{n \bmod r}$. -/
theorem X_pow_sub_X_pow_mod_dvd {R : Type*} [CommRing R] (n r : ℕ) :
    (X ^ r - 1 : R[X]) ∣ X ^ n - X ^ (n % r) := by
  have h := sub_dvd_pow_sub_pow (X ^ r : R[X]) 1 (n / r)
  rw [one_pow, ← pow_mul] at h
  have : (X : R[X]) ^ n - X ^ (n % r) = X ^ (n % r) * (X ^ (r * (n / r)) - 1) := by
    rw [mul_sub, mul_one, ← pow_add, Nat.mod_add_div]
  rw [this]
  exact h.mul_left _

/-- **The packed congruence test.** For $n \ge 2$ and $r \ge 2$, if the coefficient width is wide
enough ($r (n - 1)^2 < 2^w$, $n \le 2^w$ and $a + 1 < 2^w$), `polyCheckRef n r a` decides the AKS
congruence $(X + a)^n \equiv X^n + a$ modulo $X^r - 1$ in $(\mathbb{Z}/n\mathbb{Z})[X]$. -/
theorem polyCheckRef_eq_true_iff [Fact (1 < n)] (hr : 2 ≤ r) {a : ℕ}
    (hw : r * ((n - 1) * (n - 1)) < 2 ^ width n r) (hn : n ≤ 2 ^ width n r)
    (ha : a + 1 < 2 ^ width n r) :
    polyCheckRef n r a = true ↔ CongHolds n r a := by
  have hr0 : 0 < r := by omega
  rw [polyCheckRef, beq_iff_eq, CongHolds]
  have hbase := packs_pow_add (n := n) hr0 (Nat.mod_lt 1 hr0) ha
  rw [Nat.mod_eq_of_lt (show 1 < r by omega), pow_one, pow_one] at hbase
  rw [Nat.mod_eq_of_lt (show 1 < r by omega), pow_one]
  have hone := packs_pow_add (n := n) (pw := 2 ^ width n r) hr0 hr0 (a := 0) (by omega)
  simp only [pow_zero, add_zero, Nat.cast_zero, map_zero] at hone
  have hpow := packs_polyPowLoop hr0 hw (Nat.size n) (e := n) hone hbase (Nat.lt_size_self n)
  rw [one_mul] at hpow
  have hrhs := (packs_pow_add (n := n) hr0 (Nat.mod_lt n hr0) ha).congr hr0
    (g := X ^ n + C (a : ZMod n)) (by
      rw [show (X ^ (n % r) + C (a : ZMod n)) - (X ^ n + C (a : ZMod n)) =
        -(X ^ n - X ^ (n % r)) by ring]
      exact (X_pow_sub_X_pow_mod_dvd n r).neg_right)
  exact packs_eq_iff hn hpow hrhs

end Cslib.Algorithms.Lean.AKS.Ref
