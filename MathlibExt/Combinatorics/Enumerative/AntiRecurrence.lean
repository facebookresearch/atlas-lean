/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AntiBonacci
public import MathlibExt.Combinatorics.Words.Automatic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import MathlibExt.Combinatorics.Enumerative.AntiRecurrenceGaps

/-!
# Automatic corrections of bounded anti-recurrence sequences

For positive coefficient lists of length greater than one satisfying the boundedness condition,
`antiRecurrence_sub_isKAutomatic_of_bounded` proves automaticity after subtracting the linear
term. The proof uses the interval location and complementary-sequence characterization to
show that equal corrections remain equal under base-trace digit extensions. Every kernel
sequence therefore factors through the finite range of the correction.

Source: Robbert Fokkink and Gandhar Joshi, *Anti-Recurrence Sequences*, INTEGERS 26 (2026),
Article A24, Theorem 4.
-/

namespace MetaMathlibExt

@[expose] public section

private theorem complement_interval (a : List ℕ) (ha : ∀ x ∈ a, 0 < x)
    (hk : 1 < a.length) (hb : antiRecurrence a 1 ≤ (a.length - 1) * a.sum + 2)
    (q s : ℕ) (hs : s < a.length * a.sum) :
    antiRecurrenceComplement a (a.length * a.sum * q + s + 1) =
      (a.length * a.sum + 1) * q + s + 1 +
        if antiRecurrence a (q + 1) ≤ (a.length * a.sum + 1) * q + s + 1 then 1 else 0 := by
  let A (i : ℕ) := antiRecurrence a (i + 1)
  let B (i : ℕ) := antiRecurrenceComplement a (i + 1)
  let c := a.length * a.sum
  let w := c + 1
  obtain ⟨_, hB, hpos, hcover, _⟩ :=
    (antiRecurrence_unique a ha hk A B).mpr ⟨rfl, rfl⟩
  have hc : 0 < c := Nat.mul_pos (by omega)
    (lt_of_lt_of_le (by omega : 0 < a.length) (List.length_le_sum_of_one_le a ha))
  have hbound (i : ℕ) : w * i + 1 ≤ A i ∧ A i ≤ w * (i + 1) := by
    simpa only [Finset.mem_Icc, Nat.add_one_sub_one] using
      (antiRecurrence_mem_Icc_of_bounded a ha hk hb (n := i + 1) (by omega)).1
  have hanchor : B (c * q) = w * q + 1 := by
    have h := (antiRecurrence_mem_Icc_of_bounded a ha hk hb
      (n := q + 1) (by omega)).2 0 (by omega)
    simpa only [Nat.add_one_sub_one, Nat.add_zero, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] using h
  have hdisjoint (i : ℕ) : B i ∉ Set.range A := by
    intro h
    exact (hcover _ (hpos i)).mp h ⟨i, rfl⟩
  have hfirst : w * q + 1 < A q := by
    have hn := hdisjoint (c * q)
    have hl := (hbound q).1
    rw [hanchor] at hn
    have hne : A q ≠ w * q + 1 := fun h => hn ⟨q, h⟩
    omega
  have hlocal (x : ℕ) (hl : w * q + 1 ≤ x) (hr : x ≤ w * (q + 1)) :
      x ∈ Set.range A ↔ x = A q := by
    constructor
    · rintro ⟨i, rfl⟩
      have hi := hbound i
      have he : i = q := by
        rcases lt_trichotomy i q with h | h | h
        · have hm := Nat.mul_le_mul_left w (by omega : i + 1 ≤ q)
          omega
        · exact h
        · have hm := Nat.mul_le_mul_left w (by omega : q + 1 ≤ i)
          omega
      rw [he]
    · intro h
      exact ⟨q, h.symm⟩
  change B (c * q + s) = w * q + s + 1 + if A q ≤ w * q + s + 1 then 1 else 0
  change s < c at hs
  induction s with
  | zero => simpa only [Nat.add_zero, ite_eq_right (not_le_of_gt hfirst)] using hanchor
  | succ s ih =>
    have hprev := ih (by omega)
    let y := w * q + (s + 1) + 1 + if A q ≤ w * q + (s + 1) + 1 then 1 else 0
    have hyl : w * q + 1 ≤ y := by dsimp [y]; split <;> omega
    have hyr : y ≤ w * (q + 1) := by
      dsimp [y, w]
      rw [Nat.mul_add, Nat.mul_one]
      split <;> omega
    have hyne : y ≠ A q := by dsimp [y]; split <;> omega
    have hyB : y ∈ Set.range B := by
      by_contra h
      exact hyne ((hlocal y hyl hyr).mp ((hcover y (by omega)).mpr h))
    obtain ⟨i, hi⟩ := hyB
    have hpy : B (c * q + s) < y := by
      rw [hprev]
      dsimp [y]
      split_ifs <;> omega
    have hupper : B (c * q + (s + 1)) ≤ y := by
      rw [← hi]
      apply hB.monotone
      have hidx := hB.lt_iff_lt.mp (hi ▸ hpy)
      omega
    have hstrict := hB (by omega : c * q + s < c * q + (s + 1))
    have hnot := hdisjoint (c * q + (s + 1))
    have hneq : B (c * q + (s + 1)) ≠ A q := fun he => hnot ⟨q, he.symm⟩
    change B (c * q + (s + 1)) = y
    rw [hprev] at hstrict
    dsimp [y] at hupper ⊢
    split_ifs at hstrict hupper ⊢ <;> omega

private theorem finite_kernel_of_digit_congr {Δ : Type*} (k : ℕ) (hk : 0 < k)
    (f : ℕ → Δ) (hf : (Set.range f).Finite)
    (hd : ∀ r < k, ∀ m n, f m = f n → f (k * m + r) = f (k * n + r)) :
    Finite ↥(kKernel k f) := by
  classical
  have hiter (e r : ℕ) (hr : r < k ^ e) (m n : ℕ) (hmn : f m = f n) :
      f (k ^ e * m + r) = f (k ^ e * n + r) := by
    induction e generalizing r with
    | zero =>
      have he : r = 0 := by simpa using hr
      simpa [he] using hmn
    | succ e ih =>
      have hrd : r / k < k ^ e := by
        rw [Nat.div_lt_iff_lt_mul hk]
        simpa only [pow_succ] using hr
      have hrec := ih (r / k) hrd
      have h := hd (r % k) (Nat.mod_lt _ hk) _ _ hrec
      have he (i : ℕ) : k ^ (e + 1) * i + r = k * (k ^ e * i + r / k) + r % k := by
        rw [pow_succ]
        have hh := Nat.div_add_mod r k
        nlinarith
      simpa only [← he] using h
  let S := Set.range f
  let : Fintype S := hf.fintype
  let lift (n : ℕ) : S := ⟨f n, ⟨n, rfl⟩⟩
  let eval (g : S → S) (n : ℕ) : Δ := (g (lift n)).val
  have hfin : (Set.range eval).Finite := Set.finite_range eval
  rw [Set.finite_coe_iff]
  apply hfin.subset
  rintro b ⟨e, r, hr, rfl⟩
  let rep (x : S) := Classical.choose x.property
  have hrep (x : S) : f (rep x) = x.val := Classical.choose_spec x.property
  let g (x : S) : S := lift (k ^ e * rep x + r)
  refine ⟨g, funext fun n => ?_⟩
  exact hiter e r hr (rep (lift n)) n (hrep (lift n))

private theorem correction_digit_congr (a : List ℕ) (ha : ∀ x ∈ a, 0 < x)
    (hk : 1 < a.length) (hb : antiRecurrence a 1 ≤ (a.length - 1) * a.sum + 2)
    (u : ℕ) (hu : u < a.sum) (m n : ℕ)
    (hmn : (antiRecurrence a (m + 1) : ℤ) - (a.length * a.sum + 1) * (m + 1) =
      (antiRecurrence a (n + 1) : ℤ) - (a.length * a.sum + 1) * (n + 1)) :
    (antiRecurrence a (a.sum * m + u + 1) : ℤ) -
        (a.length * a.sum + 1) * (a.sum * m + u + 1) =
      (antiRecurrence a (a.sum * n + u + 1) : ℤ) -
        (a.length * a.sum + 1) * (a.sum * n + u + 1) := by
  let k := a.length
  let t := a.sum
  let w := k * t + 1
  let A (i : ℕ) := antiRecurrence a (i + 1)
  let B (i : ℕ) := antiRecurrenceComplement a (i + 1)
  have hw : (w : ℤ) = (a.length : ℤ) * a.sum + 1 := by simp [w, k, t]
  have hmn' : (A m : ℤ) - (w : ℤ) * m = (A n : ℤ) - (w : ℤ) * n := by
    change (A m : ℤ) - ((a.length : ℤ) * a.sum + 1) * ((m : ℤ) + 1) =
      (A n : ℤ) - ((a.length : ℤ) * a.sum + 1) * ((n : ℤ) + 1) at hmn
    rw [← hw] at hmn
    linarith
  have hentry (r : ℕ) (j : Fin a.length) :
      B ((t * r + u) * k + j) =
        w * r + u * k + j + 1 + if A r ≤ w * r + u * k + j + 1 then 1 else 0 := by
    have hindex : (t * r + u) * k + (j : ℕ) = k * t * r + (u * k + j) := by ring
    have hs : u * k + (j : ℕ) < k * t := by
      have hmul := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hu)
      have hj := j.isLt
      dsimp [k, t] at *
      nlinarith
    change antiRecurrenceComplement a ((t * r + u) * k + j + 1) = _
    rw [hindex]
    simpa only [Nat.add_assoc] using complement_interval a ha hk hb r (u * k + j) hs
  have htest (j : Fin a.length) :
      (A m ≤ w * m + u * k + j + 1) ↔ (A n ≤ w * n + u * k + j + 1) := by
    have he (r : ℕ) :
        A r ≤ w * r + u * k + j + 1 ↔
          (A r : ℤ) ≤ (w : ℤ) * r + (u : ℤ) * k + j + 1 := by
      norm_cast
    rw [he, he]
    constructor <;> intro h <;> linarith
  have hdiff (j : Fin a.length) :
      (B ((t * m + u) * k + j) : ℤ) - B ((t * n + u) * k + j) =
        (w : ℤ) * ((m : ℤ) - n) := by
    rw [hentry, hentry]
    simp only [htest]
    push_cast
    ring
  have hsum (r : ℕ) : A r = ∑ j : Fin a.length, a[j] * B (r * a.length + j) :=
    ((antiRecurrence_unique a ha hk A B).mpr ⟨rfl, rfl⟩).2.2.2.2 r
  have htrace : (∑ j : Fin a.length, (a[j] : ℤ)) = (t : ℤ) := by
    rw [← Nat.cast_sum]
    congr 1
    simp only [Fin.getElem_fin, ← List.sum_ofFn, List.ofFn_getElem, t]
  have hsumdiff : (A (t * m + u) : ℤ) - A (t * n + u) =
      (t : ℤ) * ((w : ℤ) * ((m : ℤ) - n)) := by
    rw [hsum, hsum]
    simp only [Nat.cast_sum, Nat.cast_mul, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [Finset.sum_congr rfl (fun j _ => congrArg (((a[j] : ℕ) : ℤ) * ·) (hdiff j)),
      ← Finset.sum_mul, htrace]
  change (A (t * m + u) : ℤ) - ((a.length : ℤ) * a.sum + 1) *
      ((t : ℤ) * m + u + 1) = (A (t * n + u) : ℤ) -
      ((a.length : ℤ) * a.sum + 1) * ((t : ℤ) * n + u + 1)
  rw [← hw]
  nlinarith only [hsumdiff]

/-- **Bounded anti-recurrence sequences are automatic up to a linear term.** Let
$a = (a_1, \dots, a_k)$ be a linear form with positive integer coefficients and $k > 1$, of trace
$\tau = a_1 + \dots + a_k$, with anti-recurrence numbers $A_1, A_2, \dots$, and let
$\kappa = k\tau + 1$. If $a$ is $A_1$-bounded, that is, $A_1 \le (k - 1)\tau + 2$, then the
integer sequence $n \mapsto A_{n+1} - \kappa(n + 1)$, indexed from $n = 0$, is $\tau$-automatic:
$\tau \ge 2$ and its $\tau$-kernel is finite.

Automaticity is stated through Eilenberg's characterization by a finite kernel, in place of the
paper's definition by a finite automaton with output.

Source: Robbert Fokkink and Gandhar Joshi, *Anti-Recurrence Sequences*, INTEGERS 26 (2026),
Article A24, Theorem 4 (`integers-2026-A24-thm-4`). -/
public theorem antiRecurrence_sub_isKAutomatic_of_bounded (a : List ℕ)
    (ha : ∀ x ∈ a, 0 < x) (hk : 1 < a.length)
    (hb : antiRecurrence a 1 ≤ (a.length - 1) * a.sum + 2) :
    IsKAutomatic a.sum fun n =>
      (antiRecurrence a (n + 1) : ℤ) - (a.length * a.sum + 1) * (n + 1) := by
  have ht : 2 ≤ a.sum := le_trans hk (List.length_le_sum_of_one_le a ha)
  let f (n : ℕ) : ℤ :=
    (antiRecurrence a (n + 1) : ℤ) - (a.length * a.sum + 1) * (n + 1)
  have hf : (Set.range f).Finite := by
    apply (Finset.Icc (1 - ((a.length : ℤ) * a.sum + 1)) 0).finite_toSet.subset
    rintro x ⟨n, rfl⟩
    rw [Finset.mem_coe, Finset.mem_Icc]
    have hi := (antiRecurrence_mem_Icc_of_bounded a ha hk hb (n := n + 1) (by omega)).1
    simp only [Finset.mem_Icc, Nat.add_one_sub_one] at hi
    have hl : ((a.length : ℤ) * a.sum + 1) * n + 1 ≤ (antiRecurrence a (n + 1) : ℤ) := by
      exact_mod_cast hi.1
    have hu : (antiRecurrence a (n + 1) : ℤ) ≤
        ((a.length : ℤ) * a.sum + 1) * ((n : ℤ) + 1) := by exact_mod_cast hi.2
    dsimp [f]
    constructor <;> linarith
  exact ⟨ht, finite_kernel_of_digit_congr a.sum (by omega) f hf
    (fun r hr m n h => correction_digit_congr a ha hk hb r hr m n h)⟩
end

end MetaMathlibExt
