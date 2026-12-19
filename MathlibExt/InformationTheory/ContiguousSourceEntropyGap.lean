/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
public import MathlibExt.InformationTheory.FiniteEntropy

open scoped BigOperators ENNReal Topology
open Filter Real

namespace InformationTheory

noncomputable section

private abbrev Bits (n : ℕ) := Fin (n + 1) → Bool
private abbrev Letters (n : ℕ) := Fin (n + 1) → Option Bool

-- The marker component emits only `none`. The other component never emits
-- `none`. Positive blocklength makes this encoding injective.
private def encode (n : ℕ) : Option (Bits n) → Letters n
  | none => fun _ => none
  | some w => fun i => some (w i)

private lemma encode_inj (n : ℕ) : Function.Injective (encode n) := by
  intro u v h
  cases u with
  | none =>
      cases v with
      | none => rfl
      | some w => simpa [encode] using congrFun h 0
  | some z =>
      cases v with
      | none => simpa [encode] using congrFun h 0
      | some w =>
          apply congrArg some
          funext i
          exact Option.some.inj (congrFun h i)

private def size (n : ℕ) : ℝ := (2:ℝ)^(n + 1)

private lemma size_pos (n : ℕ) : 0 < size n := by
  unfold size
  positivity

private lemma bits_card (n : ℕ) : (Fintype.card (Bits n) : ℝ) = size n := by
  simp [Bits, size]

private def weight (n : ℕ) (a b : ℝ) : Option (Bits n) → ℝ
  | none => a
  | some _ => b / size n

private lemma weight_nn (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (x : Option (Bits n)) : 0 ≤ weight n a b x := by
  cases x with
  | none => exact ha
  | some _ => exact div_nonneg hb (size_pos n).le

private lemma weight_sum (n : ℕ) (a b : ℝ) :
    ∑ x, weight n a b x = a + b := by
  classical
  simp only [Fintype.sum_option, weight, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, bits_card]
  field_simp [(size_pos n).ne']

private def tagged (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : PMF (Option (Bits n)) :=
  PMF.ofFintype (fun x => ENNReal.ofReal (weight n a b x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => weight_nn n ha hb x),
      weight_sum, hab, ENNReal.ofReal_one])

private lemma tagged_real (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (x : Option (Bits n)) :
    ((tagged n a b ha hb hab) x).toReal = weight n a b x := by
  exact ENNReal.toReal_ofReal (weight_nn n ha hb x)

private lemma entropy_formula (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    shannonEntropy ((tagged n a b ha.le hb.le hab).map (encode n)) =
      (negMulLog a + negMulLog b) / log 2 + b * (n + 1 : ℕ) := by
  rw [shannonEntropy_map_of_injective _ _ (encode_inj n)]
  have hterm : size n * negMulLog (b / size n) =
      negMulLog b + b * log (size n) := by
    simp only [negMulLog_def, log_div hb.ne' (size_pos n).ne']
    field_simp [(size_pos n).ne']; ring
  have hlog : log (size n) = ((n + 1 : ℕ) : ℝ) * log 2 := by
    rw [size, log_pow]
  unfold shannonEntropy
  simp only [tagged_real, Fintype.sum_option, weight, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, bits_card, hterm, hlog]
  field_simp [(log_pos one_lt_two).ne']; ring

-- A common deterministic encoding preserves a multiplicative comparison,
-- including at outputs outside the image.
private lemma map_atom_le {S T : Type*} [Finite S] (p q : PMF S)
    (f : S → T) (C : ℝ) (h : ∀ s, (p s).toReal ≤ C * (q s).toReal) (t : T) :
    ((p.map f) t).toReal ≤ C * ((q.map f) t).toReal := by
  classical
  let _ := Fintype.ofFinite S
  have formula (r : PMF S) :
      ((r.map f) t).toReal = ∑ s, if t = f s then (r s).toReal else 0 := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun s _ => by split_ifs <;> simp [PMF.apply_ne_top])]
    exact Finset.sum_congr rfl fun s _ => by by_cases he : t = f s <;> simp [he]
  rw [formula p, formula q, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  by_cases he : t = f s
  · simpa only [ite_eq_left he] using h s
  · simp [he]

/-- **Mutual contiguity can coexist with a linear entropy gap.**
For each real $C>1$ there are two families $P_m$, $Q_m$ of probability laws on words of
length $m$ over a three-letter alphabet, one law of each family for every positive
blocklength $m$, with the following properties. For every $m$ and every set $E$ of words,
$P_m(E)\le C\,Q_m(E)$ and $Q_m(E)\le C\,P_m(E)$. For every sequence of sets $E_m$,
$P_m(E_m)\to0$ if and only if $Q_m(E_m)\to0$. For every $m$, the Shannon entropies in bits
satisfy $H(Q_m)-H(P_m)=\frac{C-1}{C+1}\,m$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024,
Part I, Exercise I.34(b), p. 181, asks for a counterexample with a nonuniform
reference and suggests a mixed source. The construction for every comparison
factor and the exact finite-block gap in bits are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem contiguous_source_entropy_gap (C : ℝ) (hC : 1 < C) :
    ∃ P Q : (n : ℕ) → PMF (Fin (n + 1) → Option Bool),
      (∀ n (E : Finset (Fin (n + 1) → Option Bool)),
        (∑ x ∈ E, (P n x).toReal) ≤ C * ∑ x ∈ E, (Q n x).toReal ∧
        (∑ x ∈ E, (Q n x).toReal) ≤ C * ∑ x ∈ E, (P n x).toReal) ∧
      (∀ E : (n : ℕ) → Finset (Fin (n + 1) → Option Bool),
        Tendsto (fun n => ∑ x ∈ E n, (P n x).toReal) atTop (𝓝 0) ↔
        Tendsto (fun n => ∑ x ∈ E n, (Q n x).toReal) atTop (𝓝 0)) ∧
      ∀ n, shannonEntropy (Q n) - shannonEntropy (P n) =
        ((C - 1)/(C + 1)) * ((n + 1 : ℕ) : ℝ) := by
  classical
  have hpos : 0 < C := zero_lt_one.trans hC
  have hd : 0 < C + 1 := by linarith
  let a := C/(C + 1)
  let b := 1/(C + 1)
  have ha : 0 < a := div_pos hpos hd
  have hb : 0 < b := one_div_pos.mpr hd
  have hab : a + b = 1 := by
    dsimp only [a, b]
    field_simp [hd.ne']
  have hba : b+a = 1 := by rw [add_comm, hab]
  have hm : a = C * b := by dsimp only [a, b]; ring
  have hsmall : b ≤ C * a := by
    calc
      b ≤ a := by rw [hm]; nlinarith only [mul_nonneg (sub_nonneg.mpr hC.le) hb.le]
      _ ≤ C * a := by nlinarith only [mul_nonneg (sub_nonneg.mpr hC.le) ha.le]
  let P := fun n => (tagged n a b ha.le hb.le hab).map (encode n)
  let Q := fun n => (tagged n b a hb.le ha.le hba).map (encode n)
  have point (n : ℕ) (x : Letters n) :
      (P n x).toReal ≤ C * (Q n x).toReal ∧ (Q n x).toReal ≤ C * (P n x).toReal := by
    have cmp (z : Option (Bits n)) :
        weight n a b z ≤ C * weight n b a z ∧ weight n b a z ≤ C * weight n a b z := by
      cases z with
      | none => exact ⟨hm.le, hsmall⟩
      | some w =>
          change b/size n ≤ C * (a/size n) ∧ a/size n ≤ C * (b/size n)
          constructor
          · simpa only [mul_div_assoc] using
              div_le_div_of_nonneg_right hsmall (size_pos n).le
          · simp only [hm, mul_div_assoc, le_refl]
    constructor
    · apply map_atom_le
      intro z
      simpa only [tagged_real] using (cmp z).1
    · apply map_atom_le
      intro z
      simpa only [tagged_real] using (cmp z).2
  have events (n : ℕ) (E : Finset (Letters n)) :
      (∑ x ∈ E, (P n x).toReal) ≤ C * ∑ x ∈ E, (Q n x).toReal ∧
      (∑ x ∈ E, (Q n x).toReal) ≤ C * ∑ x ∈ E, (P n x).toReal := by
    constructor
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => (point n x).1
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => (point n x).2
  refine ⟨P, Q, events, ?_, ?_⟩
  · intro E
    constructor
    · intro h
      apply squeeze_zero (fun n => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
        (fun n => (events n (E n)).2)
      simpa only [mul_zero] using h.const_mul C
    · intro h
      apply squeeze_zero (fun n => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
        (fun n => (events n (E n)).1)
      simpa only [mul_zero] using h.const_mul C
  · intro n
    dsimp only [P, Q]
    rw [entropy_formula n hb ha hba, entropy_formula n ha hb hab,
      add_comm (negMulLog b) (negMulLog a)]
    have hdif : a - b = (C - 1)/(C + 1) := by
      dsimp only [a, b]
      ring
    rw [← hdif]
    ring

end
end InformationTheory
