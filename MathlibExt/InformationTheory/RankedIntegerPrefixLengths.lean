/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.PrefixFree
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset MathlibExt.InformationTheory

private def zeros : List ℕ → ℕ
  | [] => 0
  | a :: l => if a = 0 then zeros l + 1 else 0

private lemma zeros_block (k a : ℕ) (ha : a ≠ 0) (l : List ℕ) :
    zeros (List.replicate k 0 ++ a :: l) = k := by
  induction k with
  | zero => simp [zeros, ha]
  | succ k ih => simp [List.replicate_succ, zeros, ih]

private def bits (x : ℕ) := (Nat.digits 2 x).reverse
private def frame (x : ℕ) := List.replicate (bits x).length 0 ++ bits x

private lemma count_frame (x : ℕ) (hx : x ≠ 0) (u : List ℕ) :
    zeros (frame x ++ u) = (bits x).length := by
  have nz := Nat.getLast_digit_ne_zero 2 hx
  have non : bits x ≠ [] := by
    simpa [bits] using (Nat.digits_ne_nil_iff_ne_zero.mpr hx : Nat.digits 2 x ≠ [])
  obtain ⟨a, l, h⟩ := List.exists_cons_of_ne_nil non
  have lead : a ≠ 0 := by
    have r : Nat.digits 2 x = l.reverse++ [a] := by simpa [bits] using congrArg List.reverse h
    simpa [r] using nz
  dsimp only [frame]
  rw [List.append_assoc, h]
  simpa only [List.cons_append] using zeros_block (a::l).length a lead (l++ u)

private lemma same_frame {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (u v : List ℕ)
    (e : frame x ++ u = frame y ++ v) : x = y := by
  have k := congrArg zeros e; rw [count_frame _ hx, count_frame _ hy] at k
  dsimp only [frame] at e; rw [List.append_assoc, List.append_assoc, k] at e
  replace e := List.append_cancel_left e
  have h := congrArg (List.take (bits y).length) e
  rw [← k, List.take_left, k, List.take_left] at h
  exact (Nat.digits_inj_iff (b := 2)).mp (by simpa [bits] using congrArg List.reverse h)

/-- **Finite-support case: two self-delimiting integer codes have entropy-controlled lengths.**
This is the case of `ranked_integer_prefix_lengths_infinite` for laws supported on finitely many
integers. Take a law on the positive integers $1,\ldots,N$, in decreasing or constant mass order.
For the first code put one zero before the binary expansion for each of its $k$ digits;
for the second send the first code for $k$, then the $k$ digits. Both are prefix-free and
use only digits zero and one. If $H$ denotes Shannon entropy in bits, their expected lengths
are at most $2H+2$ and $H+2\log_2(H+1)+3$, respectively. Zero-probability symbols are allowed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part II, Exercise II.18(a–e), p. 270, defines the two encodings and asks
for prefix decoding and these expected-length bounds for decreasing integer laws. The
finite-support formulation with prefix relations is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem ranked_integer_prefix_lengths (N : ℕ) (p : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i)
    (pn : ∑ i, p i = 1) (mono : Antitone p) :
    let B := fun x : ℕ => (Nat.digits 2 x).reverse
    let C := fun x : ℕ => List.replicate (B x).length 0 ++ B x
    let C' := fun x : ℕ => C (B x).length ++ B x
    let H := -∑ i, p i * logb 2 (p i)
    let L := fun (f : ℕ → List ℕ) => ∑ i, p i * ((f (i.val + 1)).length:ℝ)
    (∀ i : Fin N, ∀ d ∈ C (i.val + 1) ++ C' (i.val + 1), d < 2) ∧
      IsPrefixFree (fun i : Fin N => C (i.val + 1)) ∧
      IsPrefixFree (fun i : Fin N => C' (i.val + 1)) ∧
      L C ≤ 2 * H + 2 ∧ L C' ≤ H + 2 * logb 2 (H + 1) + 3 := by
  classical
  intro B C D H L
  let k := fun x => (bits x).length
  have length_k x (hx : x ≠ 0) : k x = Nat.log 2 x + 1 := by
    simpa [bits, k] using Nat.length_digits 2 x (by decide) hx
  have kpos x (hx : x ≠ 0) : 0 < k x := by rw [length_k x hx]; omega
  have length_c x : (C x).length = 2 * k x := by dsimp [C, B, k, bits]; simp; omega
  have length_d x : (D x).length = 2 * k (k x) + k x := by
    dsimp only [D]; rw [List.length_append, length_c]; rfl
  have kbound x (hx : x ≠ 0) : (k x:ℝ) ≤ logb 2 x + 1 := by
    rw [length_k x hx]
    push_cast
    exact add_le_add_left (by simpa only [Nat.cast_ofNat] using natLog_le_logb x 2) 1
  have rank i : (i.val + 1:ℝ) * p i ≤ 1 := by
    calc _ = ∑ _ ∈ Finset.Iic i, p i := by simp [Fin.card_Iic, nsmul_eq_mul]
         _ ≤ ∑ j ∈ Finset.Iic i, p j := sum_le_sum fun j hj => mono (mem_Iic.mp hj)
         _ ≤ ∑ j, p j := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hp j)
         _ = 1 := pn
  let E := ∑ i, p i * (k (i.val + 1):ℝ)
  have Hbound : E ≤ H + 1 := by
    have pt (i : Fin N) : p i * (k (i.val + 1):ℝ) ≤ -(p i * logb 2 (p i)) + p i := by
      rcases (hp i).eq_or_lt with hi|hi
      · simp [← hi]
      have r := (le_div_iff₀ hi).mpr (rank i)
      have logle := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
        (show 0 < (i.val:ℝ) + 1 by positivity) r
      rw [one_div, logb_inv] at logle
      have z := kbound (i.val + 1) (by omega); push_cast at z
      nlinarith [mul_le_mul_of_nonneg_left (z.trans (add_le_add_left logle 1)) hi.le]
    simpa [E, H, sum_add_distrib, sum_neg_distrib, pn] using
      sum_le_sum (s := univ) (fun i _ => pt i)
  have epos : 1 ≤ E := by
    calc (1:ℝ) = ∑ i, p i := pn.symm
         _ ≤ _ := sum_le_sum fun i _ => le_mul_of_one_le_right (hp _)
           (by exact_mod_cast kpos (i.val + 1) (by omega))
  have jb : (∑ i, p i * logb 2 (k (i.val + 1))) ≤ logb 2 E := by
    have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (s := Set.Ioi 0) (t := univ)
      (fun i _ => hp i) pn (fun i _ => show ((k (i.val + 1):ℝ)) ∈ Set.Ioi 0 by
        exact Nat.cast_pos.mpr (kpos (i.val + 1) (by omega)))
    simp only [smul_eq_mul] at h; dsimp only [logb]; simp_rw [mul_div_assoc', ← sum_div]
    exact div_le_div_of_nonneg_right h (log_pos (by norm_num)).le
  have ee := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by linarith : 0 < E) Hbound
  have alph x d (h : d∈C x) : d < 2 := by
    rcases List.mem_append.mp h with z|z
    · have := List.eq_of_mem_replicate z; omega
    · exact Nat.digits_lt_base (by decide : 1 < 2) (List.mem_reverse.mp z)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i d hd
    rcases List.mem_append.mp hd with h | h
    · exact alph _ _ h
    · rcases List.mem_append.mp h with h | h
      · exact alph _ _ h
      · exact Nat.digits_lt_base (by decide : 1 < 2) (List.mem_reverse.mp h)
  · intro i j ne ⟨tail, h⟩; apply ne; apply Fin.ext
    have := same_frame (x := i.val + 1) (y := j.val + 1) (by omega) (by omega) tail []
      (by simpa [frame, bits, C, B] using h)
    omega
  · intro i j ne ⟨tail, h⟩; apply ne; apply Fin.ext
    let x := i.val + 1; let y := j.val + 1
    change (frame (k x)++ bits x)++ tail = frame (k y)++ bits y at h
    rw [List.append_assoc] at h
    have z := same_frame (kpos x (by dsimp [x]; omega)).ne' (kpos y (by dsimp [y]; omega)).ne' _ _ h
    rw [z] at h
    replace h := List.append_cancel_left h
    have t := congrArg (List.take (k x)) h
    rw [show k x = (bits x).length from rfl, List.take_left] at t
    change bits x = List.take (k x) (bits y) at t
    rw [z, show k y = (bits y).length from rfl, List.take_length] at t
    have e := (Nat.digits_inj_iff (b := 2)).mp (by simpa [bits] using congrArg List.reverse t)
    dsimp [x, y] at e
    omega
  · dsimp [L]
    simp_rw [length_c, Nat.cast_mul, Nat.cast_ofNat, mul_left_comm (p _) 2, ← mul_sum]
    linarith
  · have z := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (kbound (k (i.val + 1)) (kpos _ (by omega)).ne') (hp i)
    simp only [mul_add, mul_one, sum_add_distrib, pn] at z
    dsimp only [L]
    simp_rw [length_d, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add,
      mul_left_comm (p _) 2, sum_add_distrib, ← mul_sum]
    change 2 * _ + E ≤ _
    linarith

/-- **Self-delimiting integer codes have entropy-controlled lengths on all positive integers.**
Let $p_n$ be the mass of the positive integer $n+1$, for $n\ge0$: nonnegative, summing to one,
nonincreasing in $n$, and with $\sum_n p_n\log_2 p_n$ summable. For the first code put one zero
before the binary expansion for each of its $k$ digits; for the second send the first code for
$k$, then the $k$ digits. Both codes use only digits zero and one and are prefix-free on the
positive integers. Let $H=-\sum_n p_n\log_2 p_n$ be the entropy in bits. For each code, the
series of $p_n$ times the length of the codeword of $n+1$ is summable; the two sums (expected
lengths) are at most $2H+2$ and $H+2\log_2(H+1)+3$, respectively. Zero-probability symbols are
allowed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part II, Exercise II.18(a–e), p. 270, defines the two encodings and asks
for prefix decoding and these expected-length bounds for decreasing integer laws. The
formulation with summable entropy and prefix relations is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem ranked_integer_prefix_lengths_infinite (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n)
    (pn : HasSum p 1) (mono : Antitone p) (hent : Summable fun n => p n * logb 2 (p n)) :
    let B := fun x : ℕ => (Nat.digits 2 x).reverse
    let C := fun x : ℕ => List.replicate (B x).length 0 ++ B x
    let C' := fun x : ℕ => C (B x).length ++ B x
    let H := -∑' n, p n * logb 2 (p n)
    (∀ n : ℕ, ∀ d ∈ C (n + 1) ++ C' (n + 1), d < 2) ∧
      IsPrefixFree (fun n : ℕ => C (n + 1)) ∧
      IsPrefixFree (fun n : ℕ => C' (n + 1)) ∧
      Summable (fun n => p n * ((C (n + 1)).length:ℝ)) ∧
      Summable (fun n => p n * ((C' (n + 1)).length:ℝ)) ∧
      ∑' n, p n * ((C (n + 1)).length:ℝ) ≤ 2 * H + 2 ∧
      ∑' n, p n * ((C' (n + 1)).length:ℝ) ≤ H + 2 * logb 2 (H + 1) + 3 := by
  classical
  intro B C D H
  let k := fun x => (bits x).length
  have length_k x (hx : x ≠ 0) : k x = Nat.log 2 x + 1 := by
    simpa [bits, k] using Nat.length_digits 2 x (by decide) hx
  have kpos x (hx : x ≠ 0) : 0 < k x := by rw [length_k x hx]; omega
  have length_c x : (C x).length = 2 * k x := by dsimp [C, B, k, bits]; simp; omega
  have length_d x : (D x).length = 2 * k (k x) + k x := by
    dsimp only [D]; rw [List.length_append, length_c]; rfl
  have kbound x (hx : x ≠ 0) : (k x:ℝ) ≤ logb 2 x + 1 := by
    rw [length_k x hx]
    push_cast
    exact add_le_add_left (by simpa only [Nat.cast_ofNat] using natLog_le_logb x 2) 1
  have rank (n : ℕ) : ((n:ℝ) + 1) * p n ≤ 1 := by
    calc _ = ∑ _ ∈ range (n + 1), p n := by simp [nsmul_eq_mul]
         _ ≤ ∑ i ∈ range (n + 1), p i :=
           sum_le_sum fun i hi => mono (Nat.lt_succ_iff.mp (mem_range.mp hi))
         _ ≤ 1 := sum_le_hasSum _ (fun i _ => hp i) pn
  let q := fun n : ℕ => p n * (k (n + 1):ℝ)
  have pt (n : ℕ) : q n ≤ -(p n * logb 2 (p n)) + p n := by
    rcases (hp n).eq_or_lt with hi|hi
    · simp [q, ← hi]
    have r := (le_div_iff₀ hi).mpr (rank n)
    have logle := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
      (show 0 < (n:ℝ) + 1 by positivity) r
    rw [one_div, logb_inv] at logle
    have z := kbound (n + 1) (by omega); push_cast at z
    nlinarith [mul_le_mul_of_nonneg_left (z.trans (add_le_add_left logle 1)) hi.le]
  have q0 (n : ℕ) : 0 ≤ q n := mul_nonneg (hp n) (Nat.cast_nonneg _)
  have qs : Summable q := Summable.of_nonneg_of_le q0 pt (hent.neg.add pn.summable)
  let E := ∑' n, q n
  have Hbound : E ≤ H + 1 := by
    have h := qs.tsum_le_tsum pt (hent.neg.add pn.summable)
    rwa [(hent.neg).tsum_add pn.summable, tsum_neg, pn.tsum_eq] at h
  have epos : 1 ≤ E := by
    have h := pn.summable.tsum_le_tsum (fun n => le_mul_of_one_le_right (hp n)
      (by exact_mod_cast kpos (n + 1) (by omega))) qs
    rwa [pn.tsum_eq] at h
  have alph x d (h : d∈C x) : d < 2 := by
    rcases List.mem_append.mp h with z|z
    · have := List.eq_of_mem_replicate z; omega
    · exact Nat.digits_lt_base (by decide : 1 < 2) (List.mem_reverse.mp z)
  have lc (n : ℕ) : p n * ((C (n + 1)).length:ℝ) = 2 * q n := by
    rw [length_c]; push_cast; ring
  let c0 := 2 * logb 2 E - 2 / log 2 + 2
  let c1 := 2 / (E * log 2) + 1
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have dpt (n : ℕ) : p n * ((D (n + 1)).length:ℝ) ≤ c0 * p n + c1 * q n := by
    have kn := kpos (n + 1) (by omega)
    have y0 : (0:ℝ) < k (n + 1) := by exact_mod_cast kn
    have kk := kbound (k (n + 1)) kn.ne'
    have tl := log_le_sub_one_of_pos (div_pos y0 (by linarith : (0:ℝ) < E))
    rw [log_div y0.ne' (by linarith)] at tl
    have lb : logb 2 (k (n + 1)) ≤ logb 2 E + ((k (n + 1)) / E - 1) / log 2 := by
      dsimp only [logb]; rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) l2.le
    have b : ((D (n + 1)).length:ℝ) ≤ c0 + c1 * k (n + 1) := by
      rw [length_d]; push_cast
      have e : c0 + c1 * k (n + 1) =
          2 * (logb 2 E + ((k (n + 1)) / E - 1) / log 2 + 1) + k (n + 1) := by
        dsimp only [c0, c1]; field_simp; ring
      rw [e]; linarith
    calc _ ≤ p n * (c0 + c1 * k (n + 1)) := mul_le_mul_of_nonneg_left b (hp n)
         _ = _ := by dsimp only [q]; ring
  have gs : Summable fun n => c0 * p n + c1 * q n :=
    (pn.summable.mul_left c0).add (qs.mul_left c1)
  have ds : Summable fun n => p n * ((D (n + 1)).length:ℝ) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hp n) (Nat.cast_nonneg _)) dpt gs
  have ee := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by linarith : 0 < E) Hbound
  refine ⟨?_, ?_, ?_, ?_, ds, ?_, ?_⟩
  · intro n d hd
    rcases List.mem_append.mp hd with h | h
    · exact alph _ _ h
    · rcases List.mem_append.mp h with h | h
      · exact alph _ _ h
      · exact Nat.digits_lt_base (by decide : 1 < 2) (List.mem_reverse.mp h)
  · intro i j ne ⟨tail, h⟩; apply ne
    have := same_frame (x := i + 1) (y := j + 1) (by omega) (by omega) tail []
      (by simpa [frame, bits, C, B] using h)
    omega
  · intro i j ne ⟨tail, h⟩; apply ne
    let x := i + 1; let y := j + 1
    change (frame (k x)++ bits x)++ tail = frame (k y)++ bits y at h
    rw [List.append_assoc] at h
    have z := same_frame (kpos x (by dsimp [x]; omega)).ne' (kpos y (by dsimp [y]; omega)).ne'
      _ _ h
    rw [z] at h
    replace h := List.append_cancel_left h
    have t := congrArg (List.take (k x)) h
    rw [show k x = (bits x).length from rfl, List.take_left] at t
    change bits x = List.take (k x) (bits y) at t
    rw [z, show k y = (bits y).length from rfl, List.take_length] at t
    have e := (Nat.digits_inj_iff (b := 2)).mp (by simpa [bits] using congrArg List.reverse t)
    dsimp [x, y] at e
    omega
  · simp_rw [lc]; exact qs.mul_left 2
  · simp_rw [lc]; rw [tsum_mul_left]; change 2 * E ≤ _; linarith
  · have h := ds.tsum_le_tsum dpt gs
    rw [(pn.summable.mul_left c0).tsum_add (qs.mul_left c1), tsum_mul_left, tsum_mul_left,
      pn.tsum_eq] at h
    change _ ≤ c0 * 1 + c1 * E at h
    have e : c0 * 1 + c1 * E = 2 * logb 2 E + 2 + E := by
      dsimp only [c0, c1]; field_simp; ring
    linarith

end InformationTheory
