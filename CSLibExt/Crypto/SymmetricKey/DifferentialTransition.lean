/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.FinEnum
public import Mathlib.Probability.Independence.Basic
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Differential transition probability and differential characteristics

For an arbitrary function between bit vectors, the difference distribution table records
normalized counts of input pairs with the specified XOR differences. Consecutive rounds may have
different widths; a characteristic matches differences at shared boundaries. Compatibility does
not require positive entries or a plaintext pair that realizes the characteristic.
For a substitution–permutation network, the product of the active-box entries models the
characteristic probability only under the stated independence and marginal-probability assumptions.

## References

* Howard M. Heys, *A Tutorial on Linear and Differential Cryptanalysis*,
  Cryptologia 26(3):189–221 (2002), §§4.1–4.3.
  https://www.engr.mun.ca/~howard/PAPERS/ldc_tutorial.pdf
-/

@[expose] public section

open scoped BigOperators

namespace Cslib.Crypto.SymmetricKey

variable {n m : ℕ}

/-- **Differential transition probability.** For a function `F` from `n`-bit to `m`-bit words,
this is the number of inputs `x` with `F x ^^^ F (x ^^^ a) = b`, divided by $2^n$ in $\mathbb{Q}$.
The inputs are uniform; each `x` is counted separately. As a function of `a` and `b`, it is the
normalized difference distribution table (Heys, §4.2). This also allows `n = 0`, with one input. -/
def differentialTransitionProb (F : BitVec n → BitVec m) (a : BitVec n) (b : BitVec m) : ℚ :=
  (Finset.univ.filter (fun x => F x ^^^ F (x ^^^ a) = b)).card / (2 : ℚ) ^ n

/-- **Recovering transition counts.** A rational value `p` is the entry at `(a, b)` exactly when
$p\,2^n$ equals the number of inputs that produce this difference pair. -/
theorem differentialTransitionProb_eq_iff (F : BitVec n → BitVec m)
    (a : BitVec n) (b : BitVec m) (p : ℚ) :
    differentialTransitionProb F a b = p ↔
      p * (2 : ℚ) ^ n = (Finset.univ.filter (fun x => F x ^^^ F (x ^^^ a) = b)).card := by
  rw [differentialTransitionProb, div_eq_iff (pow_ne_zero _ two_ne_zero), eq_comm]

/-- **Nonnegativity of table entries.** Every normalized difference count is nonnegative. -/
theorem differentialTransitionProb_nonneg (F : BitVec n → BitVec m) (a : BitVec n) (b : BitVec m) :
    0 ≤ differentialTransitionProb F a b :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)

/-- **Zero input difference.** The entry in the zero row is one at output difference zero
and zero at every other output difference, without any injectivity assumption on `F`. -/
theorem differentialTransitionProb_zero_input (F : BitVec n → BitVec m) (b : BitVec m) :
    differentialTransitionProb F 0 b = if b = 0 then 1 else 0 := by
  have hcard : Fintype.card (BitVec n) = 2 ^ n := by
    rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec]
  by_cases hb : b = 0
  · subst b
    simp [differentialTransitionProb, hcard, pow_ne_zero n (two_ne_zero : (2 : ℚ) ≠ 0)]
  · change b ≠ 0#m at hb
    simp [differentialTransitionProb, Ne.symm hb, hb]

/-- **Row normalization.** For each input difference the sum over all output differences is one. -/
theorem sum_differentialTransitionProb (F : BitVec n → BitVec m) (a : BitVec n) :
    ∑ b, differentialTransitionProb F a b = 1 := by
  have h := Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ
    (fun x => F x ^^^ F (x ^^^ a))
  simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ,
    ← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec] at h
  simp only [differentialTransitionProb, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, h,
    Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (pow_ne_zero n (two_ne_zero : (2 : ℚ) ≠ 0))]

/-- **Even counts off the zero row.** If `a ≠ 0`, the inputs producing any output difference `b`
are paired by the fixed-point-free involution $x \mapsto x \oplus a$; their number is even. -/
theorem even_differentialTransition_count (F : BitVec n → BitVec m)
    {a : BitVec n} (ha : a ≠ 0) (b : BitVec m) :
    Even (Finset.univ.filter (fun x => F x ^^^ F (x ^^^ a) = b)).card := by
  let s := Finset.univ.filter (fun x => F x ^^^ F (x ^^^ a) = b)
  let f (x : s) : s := ⟨x.val ^^^ a, by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [xor_cancel_right, BitVec.xor_comm]
    exact (Finset.mem_filter.mp x.property).2⟩
  have hf : Function.Involutive f := fun x => Subtype.ext (xor_cancel_right x.val a)
  have : IsEmpty (Function.fixedPoints f) := ⟨fun ⟨x, hx⟩ =>
    ha (isFixedPt_xor_right_iff.mp (congrArg Subtype.val hx))⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) (f := f) (funext hf)
  rw [show Fintype.card (Function.fixedPoints f) = 0 from Fintype.card_eq_zero,
    Fintype.card_coe] at h
  exact even_iff_two_dvd.mpr (Nat.modEq_zero_iff_dvd.mp h)

/-- **Invariance under input translation.** Precomposing `F` with XOR by a fixed `k` leaves
every entry of the difference distribution table unchanged. -/
theorem differentialTransitionProb_xor_input (F : BitVec n → BitVec m) (k a : BitVec n)
    (b : BitVec m) :
    differentialTransitionProb (fun x => F (x ^^^ k)) a b = differentialTransitionProb F a b := by
  unfold differentialTransitionProb
  apply congrArg (fun c : ℕ => (c : ℚ) / (2 : ℚ) ^ n)
  refine Finset.card_bijective (Equiv.xor k) (Equiv.xor k).bijective fun x => ?_
  have h : (x ^^^ a) ^^^ k = (k ^^^ x) ^^^ a := by ac_rfl
  simp only [Finset.mem_filter, Finset.mem_univ, Equiv.xor_apply, h, BitVec.xor_comm x k]

/-- **Differential characteristic.** The `r` difference pairs at successive round boundaries
of widths `w : Fin (r + 1) → ℕ` form a characteristic when they come from one sequence `Δ` of
boundary differences: round `i` has input `Δ i.castSucc` and output `Δ i.succ` (Heys, §4.1).
The endpoints are unrestricted. Compatibility alone requires neither positive transition
probabilities nor a common input that realizes the sequence. For an actual round function `F i`,
the transition has probability `differentialTransitionProb (F i) (d i).1 (d i).2`.
With zero rounds the condition is vacuous. -/
def IsDifferentialCharacteristic {r : ℕ} {w : Fin (r + 1) → ℕ}
    (d : (i : Fin r) → BitVec (w i.castSucc) × BitVec (w i.succ)) : Prop :=
  ∃ Δ : (j : Fin (r + 1)) → BitVec (w j), ∀ i, d i = (Δ i.castSucc, Δ i.succ)

/-- **Adjacent-round criterion.** For a nonempty sequence of round difference pairs, a shared
boundary sequence exists exactly when each round output equals the next round input. -/
theorem isDifferentialCharacteristic_iff_adjacent {r : ℕ} {w : Fin (r + 2) → ℕ}
    (d : (i : Fin (r + 1)) → BitVec (w i.castSucc) × BitVec (w i.succ)) :
    IsDifferentialCharacteristic d ↔ ∀ i : Fin r, (d i.castSucc).2 = (d i.succ).1 := by
  constructor
  · rintro ⟨Δ, h⟩ i
    rw [h i.castSucc, h i.succ]
    rfl
  · intro h
    let Δ : (j : Fin (r + 2)) → BitVec (w j) := Fin.cases (d 0).1 fun i => (d i).2
    refine ⟨Δ, fun i => Prod.ext ?_ ?_⟩
    · refine Fin.cases (motive := fun j => (d j).1 = Δ j.castSucc) ?_ ?_ i
      · rfl
      · intro j
        exact (h j).symm
    · rfl

/-- **No rounds.** Every empty family of round difference pairs forms a characteristic. -/
theorem isDifferentialCharacteristic_zero {w : Fin 1 → ℕ}
    (d : (i : Fin 0) → BitVec (w i.castSucc) × BitVec (w i.succ)) :
    IsDifferentialCharacteristic d :=
  ⟨fun _ => 0, fun i => i.elim0⟩

open MeasureTheory ProbabilityTheory in
/-- **Independent-box product.** For a finite family of box transitions, if the events `E i`
are mutually independent under `μ` and each has real probability equal to its box's table entry,
then the real probability of all events is the product of those entries (Heys, §4.3). The index
can range over active boxes across all rounds; with no active boxes the product is one. This is
the product under the independence model, not a claim that a cipher with uniform plaintexts and
keys has this joint law. -/
theorem measureReal_iInter_eq_prod_differentialTransitionProb {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {E : ι → Set Ω}
    {u v : ι → ℕ} (F : (i : ι) → BitVec (u i) → BitVec (v i))
    (a : (i : ι) → BitVec (u i)) (b : (i : ι) → BitVec (v i))
    (hInd : iIndepSet E μ)
    (hProb : ∀ i, μ.real (E i) = differentialTransitionProb (F i) (a i) (b i)) :
    μ.real (⋂ i, E i) = ∏ i, (differentialTransitionProb (F i) (a i) (b i) : ℝ) := by
  have h := hInd.meas_biInter Finset.univ
  simp only [Finset.mem_univ, Set.iInter_true] at h
  simp only [measureReal_def, h, ENNReal.toReal_prod, ← hProb]

end Cslib.Crypto.SymmetricKey
