/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The Krichevsky–Trofimov mass of a binary count

The Krichevsky–Trofimov mass of $s$ successes and $f$ failures,
$\mathrm{kt}(s, f) = \prod_{i < s} (i + \tfrac12) \prod_{j < f} (j + \tfrac12) / (s + f)!$,
and its uniform comparison with the Bernoulli likelihoods.

## Main statements

* `MathlibExt.Probability.Statistics.ktMass`: the mass.
* `MathlibExt.Probability.Statistics.ktMass_succ_add`: the one-step consistency relation.
* `MathlibExt.Probability.Statistics.bernoulliLikelihood_le_ktMass`: for $p \in [0, 1]$ and
  $n = s + f \ge 1$, $p^s (1 - p)^f \le 2 \sqrt{n} \, \mathrm{kt}(s, f)$.

## References

* R. E. Krichevsky and V. K. Trofimov, *The Performance of Universal Encoding*,
  [publisher record](https://ieeexplore.ieee.org/document/1056331),
  IEEE Trans. Inform. Theory 27, 199–207 (1981). Willems, Shtarkov and Tjalkens attribute the
  binary sequence estimator to this paper in §V (p. 656, reference [5]).
* F. M. J. Willems, Y. M. Shtarkov and T. J. Tjalkens, *The Context-Tree Weighting Method:
  Basic Properties*, IEEE Trans. Inform. Theory 41(3), 653–664 (1995), DOI 10.1109/18.382012,
  [authors’ university copy](https://pure.tue.nl/ws/files/1383848/Metis122608.pdf), §V,
  Definition 4, (8), and Lemma 1, p. 656.
* A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*, 29th Annual
  Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research 49 (2016),
  pp. 998–1027, <https://proceedings.mlr.press/v49/garivier16a.pdf>, §4, Lemma 11 (PDF pp. 10–11
  of 30).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics

/-- **Krichevsky–Trofimov mass.** For natural numbers $s$ and $f$, the real number
$\mathrm{kt}(s, f) = \prod_{i < s} (i + \tfrac12) \cdot \prod_{j < f} (j + \tfrac12) / (s + f)!$,
with empty products equal to $1$.

Source: F. M. J. Willems, Y. M. Shtarkov and T. J. Tjalkens, *The Context-Tree Weighting
Method: Basic Properties*, IEEE Trans. Inform. Theory 41(3), 653–664 (1995), DOI 10.1109/18.382012,
[authors’ university copy](https://pure.tue.nl/ws/files/1383848/Metis122608.pdf), §V, p. 656,
Definition 4, (8), and Lemma 1(1), (9). The authors attribute the estimator to Krichevsky and
Trofimov (1981). The product here is the mass of one particular sequence, with $s$ ones and
$f$ zeros; the source writes the zero count first. -/
noncomputable def ktMass (s f : ℕ) : ℝ :=
  (∏ i ∈ Finset.range s, ((i : ℝ) + 1 / 2)) * (∏ j ∈ Finset.range f, ((j : ℝ) + 1 / 2)) /
    ((s + f).factorial : ℝ)

private lemma kt_halfProd_pos (k : ℕ) : 0 < ∏ i ∈ Finset.range k, ((i : ℝ) + 1 / 2) :=
  Finset.prod_pos fun _ _ => by positivity

/-- **Mass of the empty binary sequence.** The Krichevsky–Trofimov mass is one when both the
success count and the failure count are zero: $\mathrm{kt}(0, 0) = 1$.

Source: F. M. J. Willems, Y. M. Shtarkov and T. J. Tjalkens, *The Context-Tree Weighting
Method: Basic Properties*, IEEE Trans. Inform. Theory 41(3), 653–664 (1995), DOI 10.1109/18.382012,
[authors’ university copy](https://pure.tue.nl/ws/files/1383848/Metis122608.pdf), §V, p. 656,
Lemma 1(1), which gives $P_e(0,0)=1$ as the initial value of the sequential estimator. -/
theorem ktMass_zero_zero : ktMass 0 0 = 1 := by
  simp [ktMass]

/-- **Positive mass of each binary sequence.** For all natural numbers $s$ and $f$, the
Krichevsky–Trofimov mass of an individual sequence with $s$ successes and $f$ failures is positive:
$\mathrm{kt}(s, f) > 0$.

Source: F. M. J. Willems, Y. M. Shtarkov and T. J. Tjalkens, *The Context-Tree Weighting
Method: Basic Properties*, IEEE Trans. Inform. Theory 41(3), 653–664 (1995), DOI 10.1109/18.382012,
[authors’ university copy](https://pure.tue.nl/ws/files/1383848/Metis122608.pdf), §V, p. 656,
Definition 4, (8), and Lemma 1(1)–(2). The lower bound in part 2 is for nonempty sequences;
part 1 supplies the empty-sequence case. -/
theorem ktMass_pos (s f : ℕ) : 0 < ktMass s f :=
  div_pos (mul_pos (kt_halfProd_pos s) (kt_halfProd_pos f))
    (Nat.cast_pos.2 (Nat.factorial_pos _))

/-- **Consistency of the Krichevsky–Trofimov mass.** For all natural numbers $s$ and $f$,
$\mathrm{kt}(s + 1, f) + \mathrm{kt}(s, f + 1) = \mathrm{kt}(s, f)$.

Source: F. M. J. Willems, Y. M. Shtarkov and T. J. Tjalkens, *The Context-Tree Weighting
Method: Basic Properties*, IEEE Trans. Inform. Theory 41(3), 653–664 (1995), DOI 10.1109/18.382012,
[authors’ university copy](https://pure.tue.nl/ws/files/1383848/Metis122608.pdf), §V, p. 656,
Lemma 1(1), (9). This is the sum of the two one-symbol extension probabilities in the source's
sequential update, with one-count and zero-count arguments in that order. -/
theorem ktMass_succ_add (s f : ℕ) : ktMass (s + 1) f + ktMass s (f + 1) = ktMass s f := by
  have hs := kt_halfProd_pos s
  have hf := kt_halfProd_pos f
  have hfac : (0 : ℝ) < ((s + f).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  unfold ktMass
  rw [show s + 1 + f = (s + f) + 1 by ring, show s + (f + 1) = (s + f) + 1 by ring,
    Nat.factorial_succ, Finset.prod_range_succ, Finset.prod_range_succ]
  push_cast
  field_simp
  ring_nf

private lemma ktMass_succ_zero (n : ℕ) :
    ktMass (n + 1) 0 = ktMass n 0 * (((n : ℝ) + 1 / 2) / ((n : ℝ) + 1)) := by
  have hn := kt_halfProd_pos n
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  simp only [ktMass, Finset.range_zero, Finset.prod_empty, mul_one, add_zero]
  rw [Nat.factorial_succ, Finset.prod_range_succ]
  push_cast
  field_simp
  ring_nf

private lemma one_le_four_mul_ktMass_zero_sq (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ 4 * (n : ℝ) * ktMass n 0 ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [ktMass]
  | succ n hn ih =>
    rw [ktMass_succ_zero]
    set u := ktMass n 0
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have key : (n : ℝ) + 1 ≤ 4 * u ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ n), sq_nonneg u]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have e : 4 * ((n + 1 : ℕ) : ℝ) * (u * (((n : ℝ) + 1 / 2) / ((n : ℝ) + 1))) ^ 2
        = 4 * u ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 / ((n : ℝ) + 1) := by
      push_cast
      field_simp
    rw [e, le_div_iff₀ hpos]
    linarith

private lemma one_le_two_sqrt_mul_ktMass_zero (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ 2 * Real.sqrt n * ktMass n 0 := by
  have h := one_le_four_mul_ktMass_zero_sq n hn
  have hsq : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hx : 0 ≤ 2 * Real.sqrt n * ktMass n 0 :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (ktMass_pos n 0).le
  have hx2 : (2 * Real.sqrt n * ktMass n 0) ^ 2 = 4 * (n : ℝ) * ktMass n 0 ^ 2 := by
    rw [mul_pow, mul_pow, hsq]
    ring
  nlinarith

-- The increment of `log (∏ i < n, (i + 1/2)) - n log n + n` from `n` to `n + 1`.
private noncomputable def ktGap (x : ℝ) : ℝ :=
  Real.log (x + 1 / 2) - (x + 1) * Real.log (x + 1) + x * Real.log x + 1

private lemma hasDerivAt_ktGap {x : ℝ} (hx : 0 < x) :
    HasDerivAt ktGap (1 / (x + 1 / 2) - (Real.log (x + 1) - Real.log x)) x := by
  have hx1 : x + 1 / 2 ≠ 0 := ne_of_gt (by linarith)
  have hx2 : x + 1 ≠ 0 := ne_of_gt (by linarith)
  have h1 := ((hasDerivAt_id' x).add_const (1 / 2 : ℝ)).log hx1
  have h2 := ((hasDerivAt_id' x).add_const (1 : ℝ)).mul
    (((hasDerivAt_id' x).add_const (1 : ℝ)).log hx2)
  have h3 := (hasDerivAt_id' x).mul ((hasDerivAt_id' x).log hx.ne')
  have h := ((h1.sub h2).add h3).add_const (1 : ℝ)
  refine h.congr_deriv ?_
  rw [mul_one_div_cancel hx2, mul_one_div_cancel hx.ne']
  ring

private lemma ktGap_antitoneOn : AntitoneOn ktGap (Set.Ici 1) := by
  have hpos : ∀ x ∈ Set.Ici (1 : ℝ), 0 < x := fun x hx => by
    have := Set.mem_Ici.1 hx
    linarith
  refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
    (fun x hx => (hasDerivAt_ktGap (hpos x hx)).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ici]
    exact fun x hx => (hasDerivAt_ktGap (by have := Set.mem_Ioi.1 hx; linarith)).differentiableAt
      |>.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx
    have hx0 : 0 < x := by
      have := Set.mem_Ioi.1 hx
      linarith
    rw [(hasDerivAt_ktGap hx0).deriv]
    have hq : 0 < 1 / (2 * x + 1) := div_pos one_pos (by linarith)
    have h0 := le_hasSum (Real.hasSum_log_one_add_inv hx0) 0 fun j _ =>
      mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (pow_nonneg hq.le _)
    have hx1 : x + 1 / 2 ≠ 0 := ne_of_gt (by linarith)
    have hx3 : 2 * x + 1 ≠ 0 := ne_of_gt (by linarith)
    have e : Real.log (1 + x⁻¹) = Real.log (x + 1) - Real.log x := by
      rw [show 1 + x⁻¹ = (x + 1) / x by field_simp, Real.log_div (ne_of_gt (by linarith))
        hx0.ne']
    have e0 : 1 / (x + 1 / 2)
        = (2 : ℝ) * (1 / (2 * ((0 : ℕ) : ℝ) + 1)) * (1 / (2 * x + 1)) ^ (2 * 0 + 1) := by
      simp only [Nat.cast_zero, mul_zero, zero_add, div_one, mul_one, pow_one]
      field_simp
    have h0' : 1 / (x + 1 / 2) ≤ Real.log (1 + x⁻¹) := e0.le.trans h0
    rw [e] at h0'
    linarith

private lemma ktGap_nat_antitone : Antitone fun n : ℕ => ktGap n := by
  refine antitone_nat_of_succ_le fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h32 : Real.log (3 / 2) ≤ Real.log 2 := Real.log_le_log (by norm_num) (by norm_num)
    have hhalf : Real.log (1 / 2) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    norm_num [ktGap] at h32 hhalf ⊢
    linarith
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have := ktGap_antitoneOn (Set.mem_Ici.2 hn') (Set.mem_Ici.2 (by linarith : (1 : ℝ) ≤ n + 1))
      (by linarith)
    push_cast
    exact this

private lemma log_halfProd_eq_sum (n : ℕ) :
    Real.log (∏ i ∈ Finset.range n, ((i : ℝ) + 1 / 2)) - n * Real.log n + n
      = ∑ k ∈ Finset.range n, ktGap k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Real.log_mul (kt_halfProd_pos n).ne' (by positivity),
      Finset.sum_range_succ, ← ih]
    simp only [ktGap]
    push_cast
    ring

private lemma log_halfProd_subadd (s f : ℕ) :
    Real.log (∏ i ∈ Finset.range (s + f), ((i : ℝ) + 1 / 2))
        - ((s + f : ℕ) : ℝ) * Real.log ((s + f : ℕ) : ℝ)
      ≤ (Real.log (∏ i ∈ Finset.range s, ((i : ℝ) + 1 / 2)) - s * Real.log s)
        + (Real.log (∏ j ∈ Finset.range f, ((j : ℝ) + 1 / 2)) - f * Real.log f) := by
  have hn := log_halfProd_eq_sum (s + f)
  have hs := log_halfProd_eq_sum s
  have hf := log_halfProd_eq_sum f
  have hsplit : ∑ k ∈ Finset.range (s + f), ktGap k
      ≤ ∑ k ∈ Finset.range f, ktGap k + ∑ k ∈ Finset.range s, ktGap k := by
    rw [add_comm s f, Finset.sum_range_add]
    gcongr with k hk
    exact ktGap_nat_antitone (Nat.le_add_left k f)
  have hc : ((s + f : ℕ) : ℝ) = (s : ℝ) + f := Nat.cast_add s f
  linarith

private lemma halfProd_mul_pow_le (s f : ℕ) :
    (∏ i ∈ Finset.range (s + f), ((i : ℝ) + 1 / 2)) * ((s : ℝ) ^ s * (f : ℝ) ^ f)
      ≤ ((s + f : ℕ) : ℝ) ^ (s + f)
        * ((∏ i ∈ Finset.range s, ((i : ℝ) + 1 / 2)) * (∏ j ∈ Finset.range f, ((j : ℝ) + 1 / 2)))
        := by
  have hpow : ∀ k : ℕ, 0 < (k : ℝ) ^ k := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact pow_pos (Nat.cast_pos.2 hk) k
  have hA := kt_halfProd_pos (s + f)
  have hAs := kt_halfProd_pos s
  have hAf := kt_halfProd_pos f
  have hL : 0 < (∏ i ∈ Finset.range (s + f), ((i : ℝ) + 1 / 2)) * ((s : ℝ) ^ s * (f : ℝ) ^ f) :=
    mul_pos hA (mul_pos (hpow s) (hpow f))
  have hR : 0 < ((s + f : ℕ) : ℝ) ^ (s + f)
      * ((∏ i ∈ Finset.range s, ((i : ℝ) + 1 / 2)) * (∏ j ∈ Finset.range f, ((j : ℝ) + 1 / 2))) :=
    mul_pos (hpow (s + f)) (mul_pos hAs hAf)
  rw [← Real.log_le_log_iff hL hR, Real.log_mul hA.ne' (mul_pos (hpow s) (hpow f)).ne',
    Real.log_mul (hpow s).ne' (hpow f).ne', Real.log_mul (hpow (s + f)).ne'
      (mul_pos hAs hAf).ne', Real.log_mul hAs.ne' hAf.ne', Real.log_pow, Real.log_pow,
    Real.log_pow]
  have := log_halfProd_subadd s f
  linarith

private lemma bernoulli_mul_pow_le {p : ℝ} (hp : p ∈ Set.Icc 0 1) (s f : ℕ) :
    p ^ s * (1 - p) ^ f * ((s + f : ℕ) : ℝ) ^ (s + f) ≤ (s : ℝ) ^ s * (f : ℝ) ^ f := by
  obtain ⟨hp0, hp1⟩ := hp
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp only [pow_zero, one_mul, zero_add, Nat.cast_zero]
    exact mul_le_of_le_one_left (pow_nonneg (Nat.cast_nonneg f) f)
      (pow_le_one₀ (by linarith) (by linarith))
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · simp only [pow_zero, mul_one, add_zero, Nat.cast_zero]
    exact mul_le_of_le_one_left (pow_nonneg (Nat.cast_nonneg s) s) (pow_le_one₀ hp0 hp1)
  have hS : (0 : ℝ) < s := by exact_mod_cast hs
  have hF : (0 : ℝ) < f := by exact_mod_cast hf
  have hR : 0 < (s : ℝ) ^ s * (f : ℝ) ^ f := mul_pos (pow_pos hS s) (pow_pos hF f)
  rcases hp0.lt_or_eq with hp0 | rfl
  swap
  · rw [zero_pow hs.ne']
    simp only [zero_mul]
    exact hR.le
  rcases hp1.lt_or_eq with hp1 | rfl
  swap
  · rw [sub_self, zero_pow hf.ne']
    simp only [mul_zero, zero_mul]
    exact hR.le
  rw [Nat.cast_add]
  have hNpos : (0 : ℝ) < s + f := by linarith
  have hq : 0 < 1 - p := by linarith
  have hps := pow_pos hp0 s
  have hqf := pow_pos hq f
  have hNf := pow_pos hNpos (s + f)
  have hL : 0 < p ^ s * (1 - p) ^ f * ((s : ℝ) + f) ^ (s + f) := mul_pos (mul_pos hps hqf) hNf
  rw [← Real.log_le_log_iff hL hR, Real.log_mul (mul_pos hps hqf).ne' hNf.ne',
    Real.log_mul hps.ne' hqf.ne', Real.log_mul (pow_pos hS s).ne' (pow_pos hF f).ne',
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  have hpN : 0 < p * (s + f) := mul_pos hp0 hNpos
  have hqN : 0 < (1 - p) * (s + f) := mul_pos hq hNpos
  have h1 := Real.log_le_sub_one_of_pos (div_pos hpN hS)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hqN hF)
  rw [Real.log_div hpN.ne' hS.ne', Real.log_mul hp0.ne' hNpos.ne'] at h1
  rw [Real.log_div hqN.ne' hF.ne', Real.log_mul hq.ne' hNpos.ne'] at h2
  have e1 : (s : ℝ) * (p * (s + f) / s - 1) = p * (s + f) - s := by
    field_simp
  have e2 : (f : ℝ) * ((1 - p) * (s + f) / f - 1) = (1 - p) * (s + f) - f := by
    field_simp
  have k1 := mul_le_mul_of_nonneg_left h1 hS.le
  have k2 := mul_le_mul_of_nonneg_left h2 hF.le
  rw [e1] at k1
  rw [e2] at k2
  push_cast
  nlinarith

/-- **Krichevsky–Trofimov bound on the Bernoulli likelihoods.** For $p \in [0, 1]$ and natural
numbers $s, f$ with $n = s + f \ge 1$,
$p^s (1 - p)^f \le 2 \sqrt{n} \, \mathrm{kt}(s, f)$, where
$\mathrm{kt}(s, f) = \prod_{i < s} (i + \tfrac12) \cdot \prod_{j < f} (j + \tfrac12) / n!$ and
$0^0 = 1$.

Source: F. M. J. Willems, Y. M. Shtarkov and T. J. Tjalkens, *The Context-Tree Weighting
Method: Basic Properties*, IEEE Trans. Inform. Theory 41(3), 653–664 (1995), DOI 10.1109/18.382012,
[authors’ university copy](https://pure.tue.nl/ws/files/1383848/Metis122608.pdf), §V, p. 656,
Lemma 1(2), the lower bound on the KT probability for a sequence of positive length.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027 (2016),
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §4, Lemma 11
(PDF pp. 10–11 of 30, inequality on p. 11). They state the likelihood-ratio bound uniformly
in the Bernoulli mean and the binary sequence, attributing it to Willems, Shtarkov and
Tjalkens. Here $n=s+f\ge 1$ as in the latter authors' Lemma 1(2). -/
theorem bernoulliLikelihood_le_ktMass {p : ℝ} (hp : p ∈ Set.Icc 0 1) (s f : ℕ) (hn : 0 < s + f) :
    p ^ s * (1 - p) ^ f ≤ 2 * Real.sqrt (s + f : ℕ) * ktMass s f := by
  have hA := kt_halfProd_pos (s + f)
  have hN : 0 < ((s + f : ℕ) : ℝ) ^ (s + f) := pow_pos (Nat.cast_pos.2 hn) _
  have hL0 : 0 ≤ p ^ s * (1 - p) ^ f :=
    mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (by linarith [hp.2]) _)
  have h1 := bernoulli_mul_pow_le hp s f
  have h2 := halfProd_mul_pow_le s f
  have h3 := one_le_two_sqrt_mul_ktMass_zero (s + f) hn
  have hkt0 : ktMass (s + f) 0
      = (∏ i ∈ Finset.range (s + f), ((i : ℝ) + 1 / 2)) / ((s + f).factorial : ℝ) := by
    simp [ktMass]
  rw [hkt0] at h3
  have hLA : p ^ s * (1 - p) ^ f * (∏ i ∈ Finset.range (s + f), ((i : ℝ) + 1 / 2))
      ≤ (∏ i ∈ Finset.range s, ((i : ℝ) + 1 / 2)) * (∏ j ∈ Finset.range f, ((j : ℝ) + 1 / 2)) := by
    refine le_of_mul_le_mul_right ?_ hN
    calc p ^ s * (1 - p) ^ f * (∏ i ∈ Finset.range (s + f), ((i : ℝ) + 1 / 2))
          * ((s + f : ℕ) : ℝ) ^ (s + f)
        = (∏ i ∈ Finset.range (s + f), ((i : ℝ) + 1 / 2))
          * (p ^ s * (1 - p) ^ f * ((s + f : ℕ) : ℝ) ^ (s + f)) := by ring
      _ ≤ (∏ i ∈ Finset.range (s + f), ((i : ℝ) + 1 / 2)) * ((s : ℝ) ^ s * (f : ℝ) ^ f) :=
          mul_le_mul_of_nonneg_left h1 hA.le
      _ ≤ _ := h2
      _ = _ := by ring
  unfold ktMass
  calc p ^ s * (1 - p) ^ f
      ≤ p ^ s * (1 - p) ^ f * (2 * Real.sqrt (s + f : ℕ)
          * ((∏ i ∈ Finset.range (s + f), ((i : ℝ) + 1 / 2)) / ((s + f).factorial : ℝ))) :=
        le_mul_of_one_le_right hL0 h3
    _ = 2 * Real.sqrt (s + f : ℕ)
          * (p ^ s * (1 - p) ^ f * (∏ i ∈ Finset.range (s + f), ((i : ℝ) + 1 / 2)))
          / ((s + f).factorial : ℝ) := by ring
    _ ≤ 2 * Real.sqrt (s + f : ℕ)
          * ((∏ i ∈ Finset.range s, ((i : ℝ) + 1 / 2)) * (∏ j ∈ Finset.range f, ((j : ℝ) + 1 / 2)))
          / ((s + f).factorial : ℝ) := by gcongr
    _ = _ := by ring

end MathlibExt.Probability.Statistics
