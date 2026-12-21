/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Fourth-power lifts for four mutual Wieferich pairs -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def pr : Fin 8 → ℕ :=
  ![5, 1645333507, 83, 4871, 2903, 18787, 911, 318917]

private def b : Fin 8 → ℕ :=
  ![1645333507, 5, 4871, 83, 18787, 2903, 318917, 911]

private def p : Fin 8 → ℕ :=
  ![5, 1645333507, 83, 4871, 2903, 18787, 911, 318917]

private def lo : Fin 8 → ℕ :=
  ![2, 1539998817, 2, 1018, 2100, 10909, 418, 308015]

private def hi : Fin 8 → ℕ :=
  ![3, 941033476, 74, 1863, 446, 8993, 862, 274044]

private def fast {R : Type*} [Monoid R] (a : R) (n : ℕ) : R :=
  if _h : n = 0 then 1
  else
    let q := fast a (n / 2);
    if n % 2 = 0 then q * q else q * q * a
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)
private theorem fastEq {R : Type*} [Monoid R] (a : R) (n : ℕ) : fast a n = a ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [fast]; split_ifs with h e
    · subst n; simp
    · rw [ih _ (by omega), ← pow_add]; congr 1; omega
    · dsimp only; rw [ih _ (by omega), ← pow_add, ← pow_succ]; congr 1; omega

private theorem tangent {R : Type*} [CommRing R] (a h : R) (e : h ^ 2 = 0) (n : ℕ) :
    (a + h) ^ (n + 1) = a ^ (n + 1) + (n + 1 : R) * a ^ n * h := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (a + h), ih]; push_cast; simp only [pow_succ]
    linear_combination ((n : R) + 1) * a ^ n * e

private theorem fm (b n m : ℕ) : Nat.ModEq m (b ^ n) 1 ↔ fast (b : ZMod m) n = 1 := by
  rw [fastEq];
  simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff (b ^ n) 1 m).symm

private def c : Fin 8 → ℕ :=
  ![22, 541424470180450511, 5660, 6574911, 6995104, 126688028, 794324, 111644755]

private def a : Fin 8 → ℕ :=
  ![26, 6794938820510972028435666880168574116, 4353849, 21524618902073, 64184217224944,
    22138418254404884, 186898209201, 3711919645236776300490]

private theorem zsq (i j : Fin 8) (ne : i ≠ j) :
    Nat.ModEq ((pr j) ^ 2) ((pr i) ^ (pr j - 1)) 1 ↔ ∃ r : Fin 8, b r = pr i ∧ p r = pr j := by
  rw [fm]
  exact
    (by decide +kernel :
        ∀ i j : Fin 8,
          i ≠ j →
            (fast (pr i : ZMod ((pr j) ^ 2)) (pr j - 1) = 1 ↔
              ∃ r : Fin 8, b r = pr i ∧ p r = pr j))
      i j ne

private theorem lin (r : Fin 8) (t : ℕ) :
    Nat.ModEq ((p r) ^ 4) ((b r + (p r) ^ 2 * t) ^ (p r - 1))
      (a r + ((p r) ^ 2) * (c r) * t) := by
  let m : ℕ := (p r) ^ 4; let k : ℕ := (p r) ^ 2; let R := ZMod m;
  have hp : 2 ≤ p r := (by decide +kernel : ∀ r : Fin 8, 2 ≤ p r) r
  have hnil : ((k : R) * (t : R)) ^ 2 = 0 := by
    have e : (k : R) ^ 2 = 0 := by
      rw [← Nat.cast_pow]; have h : k ^ 2 = m := by dsimp [k, m]; ring
      rw [h]; exact ZMod.natCast_self m
    rw [mul_pow, e, zero_mul]
  have hA : fast (b r : R) (p r - 1) = (a r : R) :=
    (by decide +kernel :
        ∀ r : Fin 8, fast (b r : ZMod ((p r) ^ 4)) (p r - 1) = (a r : ZMod ((p r) ^ 4)))
      r
  have hC : ((p r - 1 : ℕ) : R) * fast (b r : R) (p r - 2) * (k : R) = (k : R) * (c r : R) :=
    (by decide +kernel :
        ∀ r : Fin 8,
          let m := (p r) ^ 4;
          ((p r - 1 : ℕ) : ZMod m) * fast (b r : ZMod m) (p r - 2) * ((p r) ^ 2 : ℕ) =
            ((p r) ^ 2 : ℕ) * (c r : ZMod m))
      r
  rw [fastEq] at hA hC
  apply (ZMod.natCast_eq_natCast_iff _ _ m).mp; push_cast;
  have e := tangent (b r : R) ((k : R) * (t : R)) hnil (p r - 2);
  have n : p r - 2 + 1 = p r - 1 := by omega
  rw [n, ← Nat.cast_add_one, n] at e; rw [← Nat.cast_pow (p r) 2];
  change
    ((b r : R) + (k : R) * (t : R)) ^ (p r - 1) = (a r : R) + (k : R) * (c r : R) * (t : R);
  rw [e, hA]; linear_combination (t : R) * hC

private theorem solved (r : Fin 8) (t : ℕ) :
    Nat.ModEq ((p r) ^ 4) ((b r + (p r) ^ 2 * t) ^ (p r - 1)) 1 ↔
      t % ((p r) ^ 2) = lo r + p r * hi r := by
  let m : ℕ := (p r) ^ 4; let k : ℕ := (p r) ^ 2; let d : ℕ := lo r + p r * hi r;
  let coeff : ℕ := k * c r
  have ref : Nat.ModEq m (a r + coeff * d) 1 :=
    (by decide +kernel :
        ∀ r : Fin 8, Nat.ModEq ((p r) ^ 4) (a r + ((p r) ^ 2) * c r * (lo r + p r * hi r)) 1)
      r
  have calcM : m / m.gcd coeff = k :=
    (by decide +kernel :
        ∀ r : Fin 8, ((p r) ^ 4) / Nat.gcd ((p r) ^ 4) ((p r) ^ 2 * c r) = (p r) ^ 2)
      r
  have pos : 0 < m := (by decide +kernel : ∀ r : Fin 8, 0 < (p r) ^ 4) r
  have small : d < k := (by decide +kernel : ∀ r : Fin 8, lo r + p r * hi r < (p r) ^ 2) r
  have h := lin r t; constructor
  · intro z;
    have eq : Nat.ModEq m (a r + coeff * t) (a r + coeff * d) :=
      h.symm.trans (z.trans ref.symm)
    have can : Nat.ModEq m (coeff * t) (coeff * d) :=
      Nat.ModEq.add_left_cancel (Nat.ModEq.refl (a r)) eq
    have c := Nat.ModEq.cancel_left_div_gcd pos can; rw [calcM] at c;
    change t % k = d % k at c; simpa only [Nat.mod_eq_of_lt small] using c
  · intro z;
    have e : Nat.ModEq k t d := by change t % k = d % k; rw [Nat.mod_eq_of_lt small]; exact z
    have scale : Nat.ModEq (k * k) (k * (c r * t)) (k * (c r * d)) :=
      (e.mul_left (c r)).mul_left' k
    have mk : k * k = m := by dsimp [k, m]; ring
    rw [mk, ← Nat.mul_assoc, ← Nat.mul_assoc] at scale;
    exact h.trans ((scale.add_left (a r)).trans ref)

/-- **Fourth-power lifts for four mutual Wieferich pairs**

Among the eight primes from Granville’s four examples, the congruence
$b^{p-1}\equiv1\pmod{p^2}$ holds for distinct $b,p$ only within the four mutual pairs.
None of the eight orientations still satisfies the congruence modulo $p^3$.

For modulus $p^4$, replace $b$ by $b+p^2t$. The unique two correction digits are given
in the theorem: $t\equiv l+ph\pmod{p^2}$. For example, for $b=4871,p=83$ the digits are
$2,74$, and in the opposite direction they are $1018,1863$. This characterizes every
displacement, not just a single successful lift for each orientation.

Source: Andrew Granville, [The latest on Catalan’s conjecture](https://dms.umontreal.ca/~andrew/PDF/catalan.pdf#page=3),
undated preprint on the author's Université de Montréal page (no date stated), p. 3, the mutual
Wieferich criterion and examples attributed to Grantham and Wheeler. The cross-pair comparisons
and fourth-power displacements are derived here. -/
public theorem fourth_power_lifts_for_four_mutual_wieferich_pairs :
    let pr : Fin 8 → ℕ := ![5, 1645333507, 83, 4871, 2903, 18787, 911, 318917]
    let b : Fin 8 → ℕ := ![1645333507, 5, 4871, 83, 18787, 2903, 318917, 911]
    let p : Fin 8 → ℕ := ![5, 1645333507, 83, 4871, 2903, 18787, 911, 318917]
    let lo : Fin 8 → ℕ := ![2, 1539998817, 2, 1018, 2100, 10909, 418, 308015]
    let hi : Fin 8 → ℕ := ![3, 941033476, 74, 1863, 446, 8993, 862, 274044]
    (∀ i : Fin 8, (pr i).Prime) ∧
      (∀ i j : Fin 8,
          i ≠ j →
            (Nat.ModEq ((pr j) ^ 2) ((pr i) ^ (pr j - 1)) 1 ↔
              ∃ r : Fin 8, b r = pr i ∧ p r = pr j)) ∧
        ∀ r : Fin 8,
          ¬Nat.ModEq ((p r) ^ 3) ((b r) ^ (p r - 1)) 1 ∧
            lo r < p r ∧
              hi r < p r ∧
                ∀ t : ℕ,
                  Nat.ModEq ((p r) ^ 4) ((b r + (p r) ^ 2 * t) ^ (p r - 1)) 1 ↔
                    t % ((p r) ^ 2) = lo r + p r * hi r := by
  intro pr b p lo hi
  refine ⟨?_, zsq, ?_⟩
  · intro i; fin_cases i
    · change Nat.Prime 5; norm_num
    · change Nat.Prime 1645333507; norm_num
    · change Nat.Prime 83; norm_num
    · change Nat.Prime 4871; norm_num
    · change Nat.Prime 2903; norm_num
    · change Nat.Prime 18787; norm_num
    · change Nat.Prime 911; norm_num
    · change Nat.Prime 318917; norm_num
  · intro r; refine ⟨?_, ?_, ?_, solved r⟩
    · change
        ¬Nat.ModEq ((MetaMathlibExt.p r) ^ 3)
            ((MetaMathlibExt.b r) ^ (MetaMathlibExt.p r - 1)) 1;
      rw [fm];
      exact
        (by decide +kernel :
            ∀ r : Fin 8,
              fast (MetaMathlibExt.b r : ZMod ((MetaMathlibExt.p r) ^ 3))
                  (MetaMathlibExt.p r - 1) ≠
                1)
          r
    · exact (by decide +kernel : ∀ r : Fin 8, MetaMathlibExt.lo r < MetaMathlibExt.p r) r
    · exact (by decide +kernel : ∀ r : Fin 8, MetaMathlibExt.hi r < MetaMathlibExt.p r) r

end MetaMathlibExt
