/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Independent-product hybrids for restricted Boolean tests

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.1, Proposition 7.14, pp. 225–226; the book gives (t,kε) indistinguishability for k
independent copies; here a finite-test hybrid works for nonidentical factors and individual
budgets. -/

public section

namespace MathlibExt.Complexity.ProductTestHardwiring

open Finset

variable {X : Type*} {k : ℕ} {A : Fin k → Type*}

/-- **Acceptance by a finite test.** For a probability table $p$ and a Boolean test $f$, add
up the masses of accepted inputs. The formula can also be evaluated on unnormalized tables.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.1, Proposition 7.14, pp. 225–226; distinguishing advantage compares acceptance
probabilities; here acceptance sums finite atom masses, even for unnormalized tables. -/
noncomputable def accept [Fintype X] (p : X → ℝ) (f : X → Bool) : ℝ :=
  ∑ x, p x * (if f x then 1 else 0)

/-- **Acceptance on independent coordinates.** The input has $k$ coordinates; the law at each
coordinate can have its own finite alphabet and masses. Multiply the individual atom masses
for each whole input, then sum the accepted masses. At $k=0$ the empty product has mass one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.1, Proposition 7.14, pp. 225–226; the book tests k independent copies of each law; here
joint acceptance permits different finite alphabets and masses at each coordinate. -/
noncomputable def productAccept [∀ i, Fintype (A i)] (P : ∀ i, A i → ℝ)
    (T : ((i : Fin k) → A i) → Bool) := accept (fun v ↦ ∏ i, P i (v i)) T

/-- **Hardwire all but one coordinate.** Given a test on a $k$-tuple and a pivot $i$, fix the
coordinates before and after $i$ to the supplied values $w$. The resulting deterministic test
accepts its single argument precisely when the original test accepts the completed input.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.1, proof of Proposition 7.14, p. 226; the proof hardwires a prefix and suffix into the
distinguisher without increasing its circuit size; here the resulting single-coordinate test is
defined, without a cost model. -/
def wire (T : ((j : Fin k) → A j) → Bool) (i : Fin k) (w : (j : {j // j ≠ i}) → A j.1) :
    A i → Bool := fun x ↦ T ((Equiv.piSplitAt i A).symm (x,w))

/-- **Probability of a particular hardwiring.** For a pivot $i$, the earlier fixed values
are drawn from the corresponding $P_j$, and later values from $Q_j$, independently. The
weight of one deterministic fixed assignment is the product of these probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.1, proof of Proposition 7.14, p. 226; the proof samples side inputs from the two laws; here
each mixed prefix/suffix assignment gets its exact product weight for nonidentical factors. -/
noncomputable def advice (P Q : ∀ i, A i → ℝ) (i : Fin k) (w : (j : {j // j ≠ i}) → A j.1) : ℝ :=
  ∏ j, if j.1 < i then P j.1 (w j) else Q j.1 (w j)

variable [∀ i, Fintype (A i)]

private def hybrid (P Q : ∀ i, A i → ℝ) (t : ℕ) (i : Fin k) (x : A i) :=
  if i.val < t then P i x else Q i x
private abbrev Law [Fintype X] (p : X → ℝ) := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

private theorem factor (R : ∀ i, A i → ℝ) (T : ((j : Fin k) → A j) → Bool) (i : Fin k) :
    productAccept R T = ∑ w, (∏ j : {j // j ≠ i}, R j.1 (w j)) * accept (R i) (wire T i w) := by
  unfold productAccept accept
  rw [← (Equiv.piSplitAt i A).symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl; intro w _; rw [mul_sum]; apply sum_congr rfl; intro x _
  dsimp only
  rw [Fintype.prod_eq_mul_prod_compl i,
    prod_subtype ({i}ᶜ : Finset (Fin k)) (p := fun j ↦ j ≠ i) (F := inferInstance) (by simp)]
  have off (j : {j : Fin k // j ≠ i}) : (Equiv.piSplitAt i A).symm (x,w) j.1 = w j := by
    simp [Equiv.piSplitAt_symm_apply, j.property]
  simp only [off, Equiv.piSplitAt_symm_apply, ↓reduceDIte, wire]
  rw [mul_comm (R i x), mul_assoc]; congr 2

private theorem single (P Q : ∀ i, A i → ℝ) (T : ((j : Fin k) → A j) → Bool) (i : Fin k) :
    productAccept (hybrid P Q (i.val + 1)) T - productAccept (hybrid P Q i.val) T =
      ∑ w, advice P Q i w * (accept (P i) (wire T i w) - accept (Q i) (wire T i w)) := by
  rw [factor _ T i, factor (hybrid P Q i.val) T i, ← sum_sub_distrib]
  apply sum_congr rfl; intro w _
  have hm (j : {j // j ≠ i}) : j.val.val < i.val + 1 ↔ j.val < i := by
    have hne := Fin.val_ne_of_ne j.property; change _ ↔ j.val.val < i.val; omega
  have hp : hybrid P Q (i.val+1) i = P i := by funext x; simp [hybrid]
  have hq : hybrid P Q i.val i = Q i := by funext x; simp [hybrid]
  rw [hp, hq]; simp only [hybrid, hm, advice, mul_sub]; rfl

/-- **Exact signed product hybrid.** For two families of laws on finite coordinate alphabets
and a Boolean tuple test, the signed difference of acceptance probabilities is the sum over
pivots of the mixed-advice average of the signed one-coordinate gaps. The identity even holds
for arbitrary real atom tables; normalization is needed only to turn it into a gap bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.1, Proposition 7.14, pp. 225–226; the book compares adjacent iid hybrids by averaging; here
their signed gaps telescope exactly for arbitrary real factor tables, even before normalization.
-/
theorem signed_hybrid (P Q : ∀ i, A i → ℝ) (T : ((j : Fin k) → A j) → Bool) :
    productAccept P T - productAccept Q T =
      ∑ i, ∑ w, advice P Q i w * (accept (P i) (wire T i w) - accept (Q i) (wire T i w)) := by
  simp_rw [← single]
  let H (j : ℕ) := productAccept (hybrid P Q j) T
  have h := sum_range_sub H k
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ H (i+1) - H i)] at h
  have h0 : hybrid P Q 0 = Q := by funext i x; simp [hybrid]
  have hk : hybrid P Q k = P := by funext i x; simp [hybrid,i.isLt]
  simpa only [H, h0, hk] using h.symm

private theorem advice_law (P Q : ∀ i, A i → ℝ) (hp : ∀ i, Law (P i)) (hq : ∀ i, Law (Q i))
    (i : Fin k) : Law (advice P Q i) := by
  constructor
  · intro w; exact prod_nonneg fun j _ ↦ by dsimp; split <;> first | apply (hp _).1 | apply (hq _).1
  · unfold advice
    rw [← Fintype.prod_sum (fun (j : {j : Fin k // j ≠ i}) (a : A j.1) ↦
      if j.1 < i then P j.1 a else Q j.1 a)]
    apply prod_eq_one; intro j _
    by_cases h : j.1 < i <;> simp only [h, ↓reduceIte] <;> first | exact (hp _).2 | exact (hq _).2

private theorem average_bound (P Q : ∀ i, A i → ℝ) (T : ((j : Fin k) → A j) → Bool)
    (hp : ∀ i, Law (P i)) (hq : ∀ i, Law (Q i)) :
    |productAccept P T - productAccept Q T| ≤
      ∑ i, ∑ w, advice P Q i w * |accept (P i) (wire T i w) - accept (Q i) (wire T i w)| := by
  rw [signed_hybrid]; apply (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ ↦ ?_)
  apply (abs_sum_le_sum_abs ..).trans_eq; apply sum_congr rfl; intro w _
  rw [abs_mul, abs_of_nonneg ((advice_law P Q hp hq i).1 w)]

private theorem bounded (P Q : ∀ i, A i → ℝ) (T : ((j : Fin k) → A j) → Bool) (ε : Fin k → ℝ)
    (hp : ∀ i, Law (P i)) (hq : ∀ i, Law (Q i))
    (h : ∀ i w, 0 < advice P Q i w →
      |accept (P i) (wire T i w) - accept (Q i) (wire T i w)| ≤ ε i) :
    |productAccept P T - productAccept Q T| ≤ ∑ i, ε i := by
  apply (average_bound P Q T hp hq).trans (sum_le_sum fun i _ ↦ ?_)
  calc _ ≤ ∑ w, advice P Q i w * ε i := sum_le_sum fun w _ ↦ by
             by_cases hw : 0 < advice P Q i w
             · exact mul_le_mul_of_nonneg_left (h i w hw) hw.le
             · rw [le_antisymm (not_lt.mp hw) ((advice_law P Q hp hq i).1 w)]; simp
       _ = ε i := by rw [← sum_mul, (advice_law P Q hp hq i).2, one_mul]

/-- **Restricted product tests, with coordinate-specific losses.** For every coordinate $i$,
assume normalized nonnegative laws $P_i,Q_i$ and an error bound $e_i$ for a specified class
$C_i$ of tests. If every positive-mass hardwiring of the product test $T$ belongs to its
coordinate class, the product gap is at most $\sum_i e_i$. No closure under arbitrary tests,
TV-distance hypothesis, or independence between test outputs is used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.1, Proposition 7.14, pp. 225–226; the book gives loss kε for iid copies against time-t
tests. Here losses sum for different laws and budgets if positive-mass restrictions lie in the
allowed classes. -/
theorem restricted_product (P Q : ∀ i, A i → ℝ) (T : ((j : Fin k) → A j) → Bool)
    (C : ∀ i, Set (A i → Bool)) (ε : Fin k → ℝ)
    (hp : ∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) (hq : ∀ i, (∀ x, 0 ≤ Q i x) ∧ ∑ x, Q i x = 1)
    (hC : ∀ i f, f ∈ C i → |accept (P i) f - accept (Q i) f| ≤ ε i)
    (hw : ∀ i w, 0 < advice P Q i w → wire T i w ∈ C i) :
    |productAccept P T - productAccept Q T| ≤ ∑ i, ε i :=
  bounded P Q T ε hp hq fun i w h ↦ hC i _ (hw i w h)

/-- **Extract an actual deterministic witness.** For independent input coordinates with
normalized laws $P_i,Q_i$, a product test of gap exceeding $\sum_i e_i$ has a pivot $i$ and
one concrete positive-probability assignment of both its prefix and suffix such that the
hardwired test has gap exceeding $e_i$. No random advice remains in that test.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.1, proof of Proposition 7.14, p. 226; the proof fixes one hybrid and its side inputs to
retain advantage >ε; here a positive-mass hardwiring beats its own coordinate budget. -/
theorem exists_wire (P Q : ∀ i, A i → ℝ) (T : ((j : Fin k) → A j) → Bool) (ε : Fin k → ℝ)
    (hp : ∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) (hq : ∀ i, (∀ x, 0 ≤ Q i x) ∧ ∑ x, Q i x = 1)
    (hlt : ∑ i, ε i < |productAccept P T - productAccept Q T|) :
    ∃ i w, 0 < advice P Q i w ∧ ε i < |accept (P i) (wire T i w) - accept (Q i) (wire T i w)| := by
  by_contra! h; exact (not_le.mpr hlt) (bounded P Q T ε hp hq h)

/-- **Independent copies against a hardwiring-closed test.** Let $P,Q$ be finite probability
laws whose acceptance probabilities differ by at most $e$ for every test in $C$. If fixing
all coordinates but one of $T$ always yields a member of $C$, then the acceptance gap of $T$
on $k$ independent copies is at most $ke$, including $k=0$. No circuit cost is asserted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.1, Proposition 7.14, pp. 225–226; the book keeps time t and loses kε for iid copies. Here
the same gap bound assumes closure of the test class under hardwiring, with no circuit-cost
claim. -/
theorem copies [Fintype X] (p q : X → ℝ) (hp : (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1)
    (hq : (∀ x, 0 ≤ q x) ∧ ∑ x, q x = 1) (C : Set (X → Bool)) {e : ℝ}
    (h : ∀ f ∈ C, |accept p f - accept q f| ≤ e) (k : ℕ) (T : (Fin k → X) → Bool)
    (hw : ∀ i w, wire T i w ∈ C) :
    |productAccept (fun _ ↦ p) T - productAccept (fun _ ↦ q) T| ≤ k * e := by
  simpa using restricted_product (fun _ ↦ p) (fun _ ↦ q) T (fun _ ↦ C) (fun _ ↦ e)
    (fun _ ↦ hp) (fun _ ↦ hq) (fun _ ↦ h) (fun i w _ ↦ hw i w)

private theorem accept_range [Fintype X] {P : X → ℝ} (h : Law P) (f : X → Bool) :
    0 ≤ accept P f ∧ accept P f ≤ 1 := by
  constructor
  · apply sum_nonneg; intro x _; split <;> simp [h.1]
  · apply (sum_le_sum fun x _ ↦ show P x * (if f x then 1 else 0) ≤ P x by
             split <;> simp [h.1]).trans_eq h.2

/-- **Mass of hardwirings that beat the proposed budgets.** For normalized product laws,
a fixed Boolean test, and nonnegative pivot budgets $e_i$, its acceptance gap is at most
$\sum_i e_i$ plus the sum, over pivots, of the probability of fixed assignments giving gap
strictly above $e_i$. In particular, excess product advantage forces positive total mass of
witnesses; this is stronger than asserting existence of one witness. Each pivot uses its
own mixed prefix-and-suffix law, not a uniform distribution over advice strings.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.1, Proposition 7.14, pp. 225–226; the proof extracts one good hardwiring; here excess over
the summed budgets is bounded by the total mixed-law mass of violating hardwirings. -/
theorem witness_mass (P Q : ∀ i, A i → ℝ) (T : ((j : Fin k) → A j) → Bool) (ε : Fin k → ℝ)
    (hp : ∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) (hq : ∀ i, (∀ x, 0 ≤ Q i x) ∧ ∑ x, Q i x = 1)
    (he : ∀ i, 0 ≤ ε i) :
    |productAccept P T - productAccept Q T| ≤ (∑ i, ε i) +
      ∑ i, ∑ w with ε i < |accept (P i) (wire T i w) - accept (Q i) (wire T i w)|,
        advice P Q i w := by
  rw [← sum_add_distrib]; apply (average_bound P Q T hp hq).trans (sum_le_sum fun i _ ↦ ?_)
  let g w := |accept (P i) (wire T i w) - accept (Q i) (wire T i w)|
  have h1 (w) : g w ≤ 1 := by
    obtain ⟨p0,p1⟩ := accept_range (hp i) (wire T i w)
    obtain ⟨q0,q1⟩ := accept_range (hq i) (wire T i w)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hw := advice_law P Q hp hq i
  calc _ ≤ ∑ w, (advice P Q i w * ε i + if ε i < g w then advice P Q i w else 0) := by
           apply sum_le_sum; intro w _; by_cases h : ε i < g w
           · rw [ite_eq_left h]; have ha := mul_nonneg (hw.1 w) (he i)
             have hb := mul_le_mul_of_nonneg_left (h1 w) (hw.1 w)
             change advice P Q i w * g w ≤ _; linarith
           · rw [ite_eq_right h, add_zero]; exact mul_le_mul_of_nonneg_left (not_lt.mp h) (hw.1 w)
       _ = _ := by rw [sum_add_distrib, ← sum_mul, hw.2, one_mul, ← sum_filter]

end MathlibExt.Complexity.ProductTestHardwiring
