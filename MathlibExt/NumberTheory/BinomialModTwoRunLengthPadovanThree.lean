/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BinomialModTwoRunLength
public import MathlibExt.NumberTheory.PadovanSequence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.IntervalCases

/-!
# Shifted Padovan run length transform of a binomial parity sum

We use the one-digit form of Lucas's theorem to count admissible bits of `k` from the least
significant end, tracking the carries in `n + 7 * k` and `3 * n + k`. A finite check groups the
reachable carry pairs by their transitions. The resulting recurrence agrees with the product of
shifted Padovan values over maximal runs of ones.

## References

* Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
  2-Regular Sequences*, INTEGERS 24 (2024), Article A73, Theorem 13.
  https://math.colgate.edu/~integers/y73/y73.pdf
-/

namespace MetaMathlibExt

private abbrev Carry := Fin 8 × Fin 4

private def upperDigit (s : Carry) (x y : Bool) : ℕ := x.toNat + 7 * y.toNat + s.1

private def lowerDigit (s : Carry) (x y : Bool) : ℕ := 3 * x.toNat + y.toNat + s.2

-- The input bit of `n` is `x`, the chosen bit of `k` is `y`. A transition is possible only
-- if both low-digit binomial coefficients are odd.
private def nextCarry (s : Carry) (x y : Bool) : Option Carry :=
  if y.toNat ≤ x.toNat ∧ lowerDigit s x y % 2 ≤ upperDigit s x y % 2 then
    some (⟨upperDigit s x y / 2, by
      have := s.1.isLt
      cases x <;> cases y <;> simp [upperDigit] <;> omega⟩,
      ⟨lowerDigit s x y / 2, by
        have := s.2.isLt
        cases x <;> cases y <;> simp [lowerDigit] <;> omega⟩)
  else none

private def successors (s : Carry) (x : Bool) : List Carry :=
  (nextCarry s x false).toList ++ (nextCarry s x true).toList

private def parityTerm (n k : ℕ) (s : Carry) : ℤ :=
  (((n + 7 * k + (s.1 : ℕ)).choose (3 * n + k + (s.2 : ℕ)) * n.choose k) % 2 : ℕ)

private theorem choose_digit (n k a b : ℕ) :
    (2 * n + a).choose (2 * k + b) ≡
      (a % 2).choose (b % 2) * (n + a / 2).choose (k + b / 2) [MOD 2] := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa only [show (2 * n + a) % 2 = a % 2 by omega,
    show (2 * k + b) % 2 = b % 2 by omega,
    show (2 * n + a) / 2 = n + a / 2 by omega,
    show (2 * k + b) / 2 = k + b / 2 by omega] using
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := 2 * n + a) (k := 2 * k + b))

private theorem choose_small {a b : ℕ} (ha : a < 2) (hb : b < 2) :
    a.choose b = if b ≤ a then 1 else 0 := by
  interval_cases a <;> interval_cases b <;> decide

private theorem parityTerm_bit (n k : ℕ) (s : Carry) (x y : Bool) :
    parityTerm (Nat.bit x n) (Nat.bit y k) s =
      ((nextCarry s x y).toList.map (parityTerm n k)).sum := by
  have hx : x.toNat < 2 := by cases x <;> decide
  have hy : y.toNat < 2 := by cases y <;> decide
  have hu : Nat.bit x n + 7 * Nat.bit y k + (s.1 : ℕ) =
      2 * (n + 7 * k) + upperDigit s x y := by simp only [Nat.bit_val, upperDigit]; omega
  have hv : 3 * Nat.bit x n + Nat.bit y k + (s.2 : ℕ) =
      2 * (3 * n + k) + lowerDigit s x y := by simp only [Nat.bit_val, lowerDigit]; omega
  have hin := choose_digit n k x.toNat y.toNat
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy,
    Nat.add_zero, Nat.add_zero] at hin
  unfold parityTerm
  rw [hu, hv, Nat.bit_val, Nat.bit_val]
  rw [show _ % 2 = _ % 2 from
    (choose_digit (n + 7 * k) (3 * n + k) (upperDigit s x y) (lowerDigit s x y)).mul hin]
  rw [choose_small hx hy, choose_small (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
  by_cases hxy : y.toNat ≤ x.toNat <;>
    by_cases huv : lowerDigit s x y % 2 ≤ upperDigit s x y % 2 <;>
    simp [nextCarry, hxy, huv]

private def parityCount (n : ℕ) (s : Carry) : ℤ := ∑ k ∈ Finset.range (n + 1), parityTerm n k s

private theorem parityCount_bit (n : ℕ) (s : Carry) (x : Bool) :
    parityCount (Nat.bit x n) s = ((successors s x).map (parityCount n)).sum := by
  let f := fun k => parityTerm (Nat.bit x n) k s
  have hbound : Nat.bit x n + 1 ≤ (n + 1) * 2 := by cases x <;> simp [Nat.bit_val] <;> omega
  have hpad : (∑ k ∈ Finset.range (Nat.bit x n + 1), f k) =
      ∑ k : Fin ((n + 1) * 2), f k := by
    rw [Fin.sum_univ_eq_sum_range]
    apply Finset.sum_subset (Finset.range_mono hbound)
    intro k _ hk
    have hk' : Nat.bit x n < k := by simpa using hk
    simp [f, parityTerm, Nat.choose_eq_zero_of_lt hk']
  change (∑ k ∈ Finset.range (Nat.bit x n + 1), f k) = _
  let e : Fin (n + 1) × Fin 2 ≃ Fin ((n + 1) * 2) := finProdFinEquiv
  rw [hpad, ← e.sum_comp (fun k => f k), Fintype.sum_prod_type]
  simp only [e, finProdFinEquiv_apply_val, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    Nat.zero_add, Nat.add_comm 1, Finset.sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun k => f (2 * k)),
    Fin.sum_univ_eq_sum_range (fun k => f (2 * k + 1))]
  have hf₀ (k : ℕ) : f (2 * k) =
      ((nextCarry s x false).toList.map (parityTerm n k)).sum := by
    simpa only [Nat.bit_false_apply] using parityTerm_bit n k s x false
  have hf₁ (k : ℕ) : f (2 * k + 1) =
      ((nextCarry s x true).toList.map (parityTerm n k)).sum := by
    have hbit : Nat.bit true k = 2 * k + 1 := by simp [Nat.bit_val]
    simpa only [hbit] using parityTerm_bit n k s x true
  simp only [hf₀, hf₁, successors, List.map_append, List.sum_append]
  cases nextCarry s x false <;> cases nextCarry s x true <;> simp [parityCount]

private inductive Phase where
  | start | one | extra | dead
  deriving DecidableEq

-- `none` means outside the reachable set; `some .dead` means reachable but with no accepting
-- continuation. A live carry is in one of three classes with the same future counts.
private def classify (s : Carry) : Option Phase :=
  match (s.1.val, s.2.val) with
  | (0, 0) | (1, 1) | (2, 2) | (3, 3) => some .start
  | (4, 2) | (5, 3) => some .one
  | (6, 3) => some .extra
  | (0, 1) | (0, 2) | (1, 2) | (1, 3) | (2, 1) | (2, 3) | (4, 3) => some .dead
  | _ => none

private def isLive : Phase → Bool
  | .dead => false
  | _ => true

private def livePhases (ss : List Carry) : Option (List Phase) :=
  (ss.mapM classify).map (·.filter isLive)

private def phaseSuccessors : Phase → Bool → List Phase
  | .start, false => [.start]
  | .start, true => [.one]
  | .one, true => [.start, .extra]
  | .extra, true => [.start]
  | _, _ => []

-- These finite equalities certify closure, transitions (including multiplicities), and the
-- acceptance test on the remaining carries. None of them tests the parity sum at sample inputs.
private theorem transition_certificate (s : Carry) (x : Bool) (p : Phase)
    (h : classify s = some p) : livePhases (successors s x) = some (phaseSuccessors p x) := by
  cases p <;> revert h x s <;> decide

private theorem terminal_certificate (s : Carry) (p : Phase) (h : classify s = some p) :
    parityTerm 0 0 s = if p = .start then 1 else 0 := by
  cases p <;> revert h s <;> decide

private theorem sum_livePhases (f : Carry → ℤ) (g : Phase → ℤ)
    (hf : ∀ s p, classify s = some p → f s = g p) (hd : g .dead = 0)
    {ss : List Carry} {ps : List Phase} (h : livePhases ss = some ps) :
    (ss.map f).sum = (ps.map g).sum := by
  induction ss generalizing ps with
  | nil => simp [livePhases] at h; subst ps; rfl
  | cons s ss ih =>
    cases hs : classify s with
    | none => simp [livePhases, hs] at h
    | some p =>
      cases ht : ss.mapM classify with
      | none => simp [livePhases, hs, ht] at h
      | some qs =>
        have htail : (ss.map f).sum = ((qs.filter isLive).map g).sum :=
          ih (by simp [livePhases, ht])
        cases p <;> simp [livePhases, hs, ht, isLive] at h <;> subst ps <;>
          simp [hf s _ hs, hd, htail, List.filter_cons, isLive]

private def runProduct (bs : List ℕ) (c : ℕ) : ℤ :=
  ((bitRunLengths bs c).map (fun i => (shiftedPadovanSequence i : ℤ))).prod

private theorem runProduct_nil (c : ℕ) : runProduct [] c = shiftedPadovanSequence c := by
  by_cases hc : c = 0 <;> simp [runProduct, bitRunLengths_nil, hc]

private theorem runProduct_cons_zero (bs : List ℕ) (c : ℕ) :
    runProduct (0 :: bs) c = shiftedPadovanSequence c * runProduct bs 0 := by
  by_cases hc : c = 0 <;> simp [runProduct, bitRunLengths_cons, hc]

private theorem runProduct_cons_one (bs : List ℕ) (c : ℕ) :
    runProduct (1 :: bs) c = runProduct bs (c + 1) := by simp [runProduct, bitRunLengths_cons]

private theorem runProduct_add_three (bs : List ℕ) (c : ℕ) :
    runProduct bs (c + 3) = runProduct bs (c + 1) + runProduct bs c := by
  induction bs generalizing c with
  | nil => simp [runProduct_nil, shiftedPadovanSequence_add_three]
  | cons b bs ih =>
    by_cases hb : b = 1
    · subst b
      simpa only [runProduct_cons_one, Nat.add_right_comm c] using ih (c + 1)
    · have h (d : ℕ) : runProduct (b :: bs) d = shiftedPadovanSequence d * runProduct bs 0 := by
        by_cases hd : d = 0 <;> simp [runProduct, bitRunLengths_cons, hb, hd]
      simp only [h, shiftedPadovanSequence_add_three, Nat.cast_add, add_mul]

-- After one input one, the start class moves to the one class. After two input ones it reaches
-- both the start and extra classes. Thus the extra class accounts for the difference between
-- a pending run of length two and one of length zero.
private def phaseValue (bs : List ℕ) : Phase → ℤ
  | .start => runProduct bs 0
  | .one => runProduct bs 1
  | .extra => runProduct bs 2 - runProduct bs 0
  | .dead => 0

private theorem phaseValue_cons (bs : List ℕ) (x : Bool) (p : Phase) :
    phaseValue (x.toNat :: bs) p = ((phaseSuccessors p x).map (phaseValue bs)).sum := by
  cases x <;> cases p <;>
    simp [phaseValue, phaseSuccessors, runProduct_cons_zero, runProduct_cons_one,
      runProduct_add_three bs 0, add_comm]

private theorem phaseValue_bit (n : ℕ) (x : Bool) (p : Phase) :
    phaseValue (Nat.digits 2 (Nat.bit x n)) p =
      ((phaseSuccessors p x).map (phaseValue (Nat.digits 2 n))).sum := by
  by_cases h : Nat.bit x n = 0
  · obtain ⟨rfl, rfl⟩ := Nat.bit_eq_zero_iff.mp h
    cases p <;> simp [phaseValue, phaseSuccessors, runProduct_nil]
  · rw [Nat.digits_eq_cons_digits_div (by decide) h, Nat.bit_mod_two, Nat.bit_div_two]
    exact phaseValue_cons _ _ _

private theorem parityCount_eq_phaseValue (n : ℕ) (s : Carry) (p : Phase)
    (h : classify s = some p) : parityCount n s = phaseValue (Nat.digits 2 n) p := by
  induction n using Nat.binaryRec generalizing s p with
  | zero =>
    have ht := terminal_certificate s p h
    cases p <;> simp [parityCount, ht, phaseValue, runProduct_nil]
  | bit x n ih =>
    rw [parityCount_bit, phaseValue_bit]
    exact sum_livePhases _ _ ih rfl (transition_certificate s x p h)

/-- **Sum of $\binom{n+7k}{3n+k}\binom{n}{k} \bmod 2$ as a run length transform.** For every
natural number $n$, the sum $\sum_{k=0}^{n} \bigl(\binom{n+7k}{3n+k}\binom{n}{k} \bmod 2\bigr)$
equals the value at $n$ of the run length transform of the shifted Padovan sequence $P$, given by
$P(0) = 1$, $P(1) = 0$, $P(2) = 1$ and $P(i + 3) = P(i + 1) + P(i)$, that is,
$1, 0, 1, 1, 1, 2, 2, 3, \dots$ (the Padovan numbers, OEIS A000931, from offset $3$).

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 13. -/
public theorem runLengthTransform_choose_add_seven_mul_padovan_three (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((n + 7 * k).choose (3 * n + k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform (fun i => (shiftedPadovanSequence i : ℤ)) n := by
  rw [Nat.cast_sum, runLengthTransform_eq_prod]
  simpa [parityCount, parityTerm, phaseValue, runProduct] using
    parityCount_eq_phaseValue n (0, 0) .start rfl

end MetaMathlibExt
