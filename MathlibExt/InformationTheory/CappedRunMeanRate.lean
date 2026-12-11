/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators Topology
open Filter

namespace InformationTheory.CappedRuns

private def bitMass (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

private def wordMass {n : ℕ} (p : ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i, bitMass p (x i)

private noncomputable def iidWordMean (p : ℝ) (n : ℕ) (f : List Bool → ℝ) : ℝ :=
  ∑ x : Fin n → Bool, wordMass p x * f (List.ofFn x)

private lemma sum_wordMass (p : ℝ) (n : ℕ) :
    ∑ x : Fin n → Bool, wordMass p x = 1 := by
  classical
  have h : ∑ b : Bool, bitMass p b = 1 := by
    rw [Fintype.sum_bool]
    simp [bitMass]
  unfold wordMass
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => bitMass p b)]
  simp only [h, Finset.prod_const_one]

private lemma wordMass_cons {n : ℕ} (p : ℝ) (b : Bool) (x : Fin n → Bool) :
    wordMass p (Fin.cons b x) = bitMass p b * wordMass p x := by
  unfold wordMass
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

private lemma mean_succ (p : ℝ) (n : ℕ) (f : List Bool → ℝ) :
    iidWordMean p (n + 1) f =
      (1-p) * iidWordMean p n (fun w => f (false :: w)) +
      p * iidWordMean p n (fun w => f (true :: w)) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
  calc
    _ = ∑ t : Bool × (Fin n → Bool),
          wordMass p (e t) * f (List.ofFn (e t)) :=
      (e.sum_comp (fun x => wordMass p x * f (List.ofFn x))).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [e, Fin.consEquiv_apply, wordMass_cons, List.ofFn_cons,
        iidWordMean, bitMass, Bool.false_eq_true, ↓reduceIte, mul_assoc, Finset.mul_sum]
      ring

private lemma mean_add (p : ℝ) (n : ℕ) (f g : List Bool → ℝ) :
    iidWordMean p n (fun w => f w + g w) =
      iidWordMean p n f + iidWordMean p n g := by
  simp only [iidWordMean, mul_add, Finset.sum_add_distrib]

private lemma mean_shift (p : ℝ) (n : ℕ) (c : ℝ) (f : List Bool → ℝ) :
    iidWordMean p n (fun w => c + f w) = c + iidWordMean p n f := by
  rw [mean_add p n (fun _ => c) f]
  have hc : iidWordMean p n (fun _ => c) = c := by
    unfold iidWordMean
    rw [← Finset.sum_mul, sum_wordMass, one_mul]
  rw [hc]

private lemma mean_scale (p : ℝ) (n : ℕ) (c : ℝ) (f : List Bool → ℝ) :
    iidWordMean p n (fun w => c * f w) = c * iidWordMean p n f := by
  unfold iidWordMean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

-- `K` is the capacity minus one. After the first bit of a new chunk
-- there are exactly `K` positions left in it.
private def opening (r : ℕ) : ℕ := if r = 0 then 1 else 0
private def nextRoom (K r : ℕ) : ℕ := if r = 0 then K else r - 1

private def chunks (K : ℕ) (b : Bool) : ℕ → List Bool → ℕ
  | _, [] => 0
  | r, x :: xs =>
      if x = b then opening r + chunks K b (nextRoom K r) xs
      else chunks K b 0 xs

private def taggedRunBits (w : List Bool) : ℕ :=
  9 * (chunks 254 false 0 w + chunks 254 true 0 w)

private noncomputable def chunkRate (K : ℕ) (a : ℝ) : ℝ :=
  a * (1-a) / (1 - a^(K+1))

private noncomputable def meanChunks (K : ℕ) (p : ℝ) (b : Bool) (n r : ℕ) : ℝ :=
  iidWordMean p n (fun w => (chunks K b r w : ℝ))

private lemma meanChunks_zero (K : ℕ) (p : ℝ) (b : Bool) (r : ℕ) :
    meanChunks K p b 0 r = 0 := by
  simp [meanChunks, iidWordMean, chunks]

private lemma meanChunks_succ (K : ℕ) (p : ℝ) (b : Bool) (n r : ℕ) :
    meanChunks K p b (n+1) r =
      (1 - bitMass p b) * meanChunks K p b n 0 +
      bitMass p b * ((opening r : ℝ) + meanChunks K p b n (nextRoom K r)) := by
  cases b <;>
    simp [meanChunks, mean_succ, chunks, bitMass, Nat.cast_add, mean_shift]; ring

-- A finite-horizon correction. It is zero at fresh starts and bounded
-- independently of the word length.
private noncomputable def correction (K : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  a * (1 - a^r) / (1 - a^(K+1))

private lemma correction_zero (K : ℕ) (a : ℝ) : correction K a 0 = 0 := by
  simp [correction]

private lemma denom_pos (K : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    0 < 1 - a^(K+1) :=
  sub_pos.mpr (pow_lt_one₀ ha ha' (Nat.succ_ne_zero K))

private lemma correction_bounds (K r : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    0 ≤ correction K a r ∧ correction K a r ≤ a / (1-a^(K+1)) := by
  have hd := denom_pos K ha ha'
  unfold correction
  constructor
  · exact div_nonneg (mul_nonneg ha (sub_nonneg.mpr (pow_le_one₀ ha ha'.le))) hd.le
  · apply div_le_div_of_nonneg_right _ hd.le
    exact mul_le_of_le_one_right ha (by linarith [pow_nonneg ha r])

private lemma balance (K r : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    a * (opening r : ℝ) + correction K a r =
      chunkRate K a + a * correction K a (nextRoom K r) := by
  have hd := (denom_pos K ha ha').ne'
  cases r with
  | zero =>
      simp only [opening, ↓reduceIte, Nat.cast_one, mul_one, correction_zero, add_zero, nextRoom]
      unfold chunkRate correction
      field_simp [hd]; simp only [pow_succ]; ring
  | succ r =>
      simp only [opening, nextRoom, Nat.succ_ne_zero, ↓reduceIte,
        Nat.succ_sub_one, Nat.cast_zero, mul_zero, zero_add]
      unfold chunkRate correction
      field_simp [hd]; simp only [pow_succ]; ring

private lemma bounds (K : ℕ) (p : ℝ) (b : Bool) {a : ℝ}
    (hab : bitMass p b = a) (ha : 0 ≤ a) (ha' : a < 1) (n : ℕ) :
    ∀ r, (n : ℝ) * chunkRate K a ≤ meanChunks K p b n r + correction K a r ∧
      meanChunks K p b n r + correction K a r ≤
        (n : ℝ) * chunkRate K a + a / (1-a^(K+1)) := by
  induction n with
  | zero =>
      intro r
      simpa only [Nat.cast_zero, zero_mul, meanChunks_zero, zero_add] using
        correction_bounds K r ha ha'
  | succ n ih =>
      intro r
      have h0 := ih 0
      simp only [correction_zero, add_zero] at h0
      have hnext := ih (nextRoom K r)
      have hc := balance K r ha ha'
      have hq : 0 ≤ 1-a := sub_nonneg.mpr ha'.le
      rw [meanChunks_succ, hab, Nat.cast_succ]
      constructor
      · nlinarith only [mul_le_mul_of_nonneg_left h0.1 hq,
          mul_le_mul_of_nonneg_left hnext.1 ha, hc]
      · nlinarith only [mul_le_mul_of_nonneg_left h0.2 hq,
          mul_le_mul_of_nonneg_left hnext.2 ha, hc]

private lemma symbol_limit (K : ℕ) (p : ℝ) (b : Bool) {a : ℝ}
    (hab : bitMass p b = a) (ha : 0 ≤ a) (ha' : a < 1) :
    Tendsto (fun n : ℕ => meanChunks K p b n 0 / (n : ℝ)) atTop
      (𝓝 (chunkRate K a)) := by
  let R := chunkRate K a
  let B := a / (1-a^(K+1))
  have hup : Tendsto (fun n : ℕ => R + B / (n : ℝ)) atTop (𝓝 R) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat B).const_add R
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ : ℕ => R) tendsto_const_nhds hup
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have h := (bounds K p b hab ha ha' n 0).1
    simp only [correction_zero, add_zero] at h
    apply (le_div_iff₀ hn').2
    simpa only [R, mul_comm] using h
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have h := (bounds K p b hab ha ha' n 0).2
    simp only [correction_zero, add_zero] at h
    calc
      _ ≤ ((n : ℝ) * R + B) / n := div_le_div_of_nonneg_right h hn'.le
      _ = R + B / n := by field_simp [hn'.ne']

/-- **Mean bit rate of tagged, capped run-length coding.**
For iid bits with
one-probability $0<p<1$, split each constant run into chunks of at most 255
bits and spend nine bits per chunk. The expected output length divided by
the input length tends to nine times the sum, for $a=p,1-p$, of
$a(1-a)/(1-a^{255})$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part II, Exercise II.6, p. 266, asks for the limiting bit rate using
nine-bit tagged chunks of lengths up to 255 at one-probability $1/128$. The formula for all
interior biases and the treatment of the final partial chunk are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem capped_run_mean_rate {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    let count := fun (b : Bool) (w : List Bool) => w.foldr (fun x (f : ℕ → ℕ) r =>
      if x = b then (if r = 0 then 1 else 0) + f (if r = 0 then 254 else r-1) else f 0)
      (fun _ => 0) 0
    let rate := fun a : ℝ => a*(1-a)/(1-a^255)
    Tendsto (fun n : ℕ => (∑ x : Fin n → Bool, (∏ i, if x i then p else 1-p) *
      (9 * ((count false (List.ofFn x) + count true (List.ofFn x) : ℕ) : ℝ))) / (n : ℝ))
      atTop (𝓝 (9*(rate (1-p) + rate p))) := by
  intro count rate
  have eq (b : Bool) (w : List Bool) : count b w = chunks 254 b 0 w := by
    have help (r : ℕ) : w.foldr (fun x (f : ℕ → ℕ) s => if x = b then
        (if s = 0 then 1 else 0) + f (if s = 0 then 254 else s-1) else f 0)
        (fun _ => 0) r = chunks 254 b r w := by
      induction w generalizing r with
      | nil => rfl
      | cons x l ih => by_cases q : x = b <;> simp [q, chunks, opening, nextRoom, ih]
    exact help 0
  simp_rw [eq]
  change Tendsto (fun n : ℕ => (∑ x : Fin n → Bool, wordMass p x *
      (9 * ((chunks 254 false 0 (List.ofFn x) + chunks 254 true 0 (List.ofFn x) : ℕ) : ℝ))) /
        (n : ℝ)) atTop (𝓝 (9*(chunkRate 254 (1-p) + chunkRate 254 p)))
  have h0 := symbol_limit 254 p false (a := 1-p) rfl
    (sub_nonneg.mpr hp'.le) (by linarith)
  have h1 := symbol_limit 254 p true (a := p) rfl hp.le hp'
  have he (n : ℕ) : iidWordMean p n (fun w => (taggedRunBits w : ℝ)) =
      9 * (meanChunks 254 p false n 0 + meanChunks 254 p true n 0) := by
    simp only [taggedRunBits, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add,
      mean_scale, mean_add, meanChunks]
  have hf : (fun n : ℕ =>
      iidWordMean p n (fun w => (taggedRunBits w : ℝ)) / (n : ℝ)) =
      (fun n : ℕ => 9 *
        (meanChunks 254 p false n 0 / (n : ℝ) +
         meanChunks 254 p true n 0 / (n : ℝ))) := by
    funext n
    rw [he]
    ring
  have toBits (n : ℕ) : (∑ x : Fin n → Bool, wordMass p x *
      (9 * ((chunks 254 false 0 (List.ofFn x) + chunks 254 true 0 (List.ofFn x) : ℕ) : ℝ))) =
      iidWordMean p n (fun w => (taggedRunBits w : ℝ)) := by simp [iidWordMean,taggedRunBits]
  simp_rw [toBits];rw [hf]
  exact (h0.add h1).const_mul 9

end InformationTheory.CappedRuns
