/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.HammingBall
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import MathlibExt.InformationTheory.HammingBallVolume

/-!
# The received-word law biases Hamming centers by their list sizes

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §23.7, Exercise 23.15(1)–(7), p. 449.
-/

public section

namespace MathlibExt.Combinatorics.Coding.ListDecoding

open Finset Real
open scoped ENNReal

private noncomputable def uniformOn {X : Type*} [DecidableEq X] (S : Finset X) (hS : S.Nonempty) :
    PMF X := PMF.ofFinset (fun x ↦ if x ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0) S (by
  simp +contextual only [ite_eq_left, sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast hS.card_pos.ne') (ENNReal.natCast_ne_top _))
  (fun x hx ↦ by simp [hx])

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

/-- **Received-word distribution under uniform bounded noise.**
Let $C$ be a nonempty finite code of length $n$ over a finite alphabet with decidable equality,
and let $r$ be a natural radius. Choose a codeword uniformly, then choose the received word
uniformly from its closed Hamming ball of radius $r$. This probability mass function uses no
addition or subtraction on the alphabet.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §23.7, Exercise 23.15(1)–(5), p. 449. -/
noncomputable def receivedCenter (C : Finset (Fin n → α)) (hC : C.Nonempty) (r : ℕ) :
    PMF (Fin n → α) :=
  (uniformOn C hC).bind fun c ↦ uniformOn (Hamming.ball c r) ⟨c, by simp⟩

private abbrev vol (q n r : ℕ) := ∑ j ∈ range (r + 1), n.choose j * (q - 1) ^ j

private lemma ball_size (y : Fin n → α) (r : ℕ) :
    (Hamming.ball y r).card = vol (Fintype.card α) n r := by simp [vol]

/-- **Point masses and the uniform-center mean list size.**
For a nonempty code $C$ of $M$ length-$n$ words over a finite alphabet of size $q$ with decidable
equality, let $r$ be a natural radius. Write $L(y)$ for the number of codewords at Hamming
distance at most $r$ from $y$, and $V$ for the common radius-$r$ ball volume. Then the sum of
$L(y)$ over all $q^n$ words is $MV$, so the mean under uniform centers is $MV/q^n$. Under
uniform codeword transmission followed by a uniform choice from that ball, the point mass at
$y$ is instead $L(y)/(MV)$. In the volume formula the natural difference $q-1$ is clipped at
zero; this also covers the empty alphabet at length zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §23.7, Exercise 23.15(1)–(5), p. 449, asks for ball degrees, their
uniform-center mean, and sampling a uniform edge at radius $(1-\varepsilon)d$. Here those
counts give the exact received-word PMF $L(y)/(MV)$ at any natural radius. -/
theorem receivedCenter_mass (C : Finset (Fin n → α)) (hC : C.Nonempty) (r : ℕ) :
    let q := Fintype.card α
    let V := ∑ j ∈ range (r + 1), n.choose j * (q - 1) ^ j
    let L (y : Fin n → α) := #{c ∈ C | hammingDist y c ≤ r}
    (∑ y, L y) = C.card * V ∧ ∀ y, receivedCenter C hC r y = L y / (C.card * V : ℝ≥0∞) := by
  intro q V L
  constructor
  · simp_rw [L, card_filter]
    rw [sum_comm]
    apply sum_const_nat
    intro c _
    simpa only [sum_boole, Nat.cast_id, hammingDist_comm _ c] using
      (show (∑ y : Fin n → α, if hammingDist c y ≤ r then 1 else 0) = V by
        rw [sum_boole, Nat.cast_id]; exact ball_size c r)
  · intro y
    have hV : 0 < V := lt_of_lt_of_eq (card_pos.mpr ⟨y, Hamming.mem_ball.mpr (by simp)⟩)
      (ball_size y r)
    apply (ENNReal.toReal_eq_toReal_iff' ((receivedCenter C hC r).apply_ne_top _)
      (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
        (mul_ne_zero (by exact_mod_cast hC.card_pos.ne') (by exact_mod_cast hV.ne')))).mp
    rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast]
    let ball (c : Fin n → α) := uniformOn (Hamming.ball c r) ⟨c, by simp⟩
    rw [receivedCenter, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ ↦
      ENNReal.mul_ne_top ((uniformOn C hC).apply_ne_top a) ((ball a).apply_ne_top y))]
    simp only [ENNReal.toReal_mul, uniformOn, PMF.ofFinset_apply]
    calc _ = ∑ c, if c ∈ C then (if hammingDist y c ≤ r then (C.card * V : ℝ)⁻¹ else 0) else 0 := by
           apply sum_congr rfl
           intro c _
           simp only [ball, uniformOn, PMF.ofFinset_apply, Hamming.mem_ball, hammingDist_comm c y,
             show (Hamming.ball c r).card = V from ball_size c r]
           by_cases hc : c ∈ C <;> by_cases hd : hammingDist y c ≤ r <;> simp [hc, hd, mul_comm]
         _ = ∑ c ∈ C, if hammingDist y c ≤ r then (C.card * V : ℝ)⁻¹ else 0 := by
           rw [sum_ite_mem, univ_inter]
         _ = _ := by rw [sum_ite]; simp [L, div_eq_mul_inv]

private lemma event_le (C : Finset (Fin n → α)) (hC : C.Nonempty) (r : ℕ) (S : Set (Fin n → α))
    (γ : ℝ) (hγ : 0 ≤ γ) (hS : ∀ y ∈ S, (#{c ∈ C | hammingDist y c ≤ r} : ℝ) ≤
      γ * ((C.card : ℝ) * vol (Fintype.card α) n r / (Fintype.card α : ℝ) ^ n)) :
    ((receivedCenter C hC r).toOuterMeasure S).toReal ≤ γ := by
  classical
  set Q : ℝ := (Fintype.card α : ℝ) ^ n
  set W : ℝ := C.card * (vol (Fintype.card α) n r : ℝ)
  obtain ⟨x, hx⟩ := hC
  have hQ : 0 < Q := by
    have : Nonempty (Fin n → α) := ⟨x⟩
    simpa [Q, Fintype.card_fun] using (show (0 : ℝ) < Fintype.card (Fin n → α) by positivity)
  have hV : 0 < vol (Fintype.card α) n r := (ball_size x r) ▸ card_pos.mpr ⟨x, by simp⟩
  have hW : 0 < W := mul_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨x, hx⟩)) (Nat.cast_pos.mpr hV)
  have hs : (S.toFinset.card : ℝ) ≤ Q := by
    have h := card_le_univ S.toFinset
    simpa [Q, Fintype.card_fun] using (Nat.cast_le (α := ℝ)).mpr h
  rw [← Set.coe_toFinset S, PMF.toOuterMeasure_apply_finset, ENNReal.toReal_sum
    (fun a _ ↦ (receivedCenter C ⟨x, hx⟩ r).apply_ne_top a)]
  calc _ ≤ ∑ _ ∈ S.toFinset, γ / Q := by
           refine sum_le_sum fun y hy ↦ ?_
           rw [(receivedCenter_mass C ⟨x, hx⟩ r).2, ENNReal.toReal_div, ENNReal.toReal_mul]
           simp only [ENNReal.toReal_natCast]
           apply (div_le_iff₀ hW).mpr
           simpa only [W, Q, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
             hS y (Set.mem_toFinset.mp hy)
       _ ≤ γ := by
         rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hQ]
         nlinarith [mul_le_mul_of_nonneg_right hs hγ]

/-- **Small-list probability under noisy transmission.**
For a nonempty length-$n$ code $C$ of size $M$ over a finite alphabet with decidable equality,
use uniform codeword transmission followed by a uniform radius-$r$ ball draw for a natural $r$.
Let $q$ be the alphabet size, $V$ the volume of that ball, and $\mu=MV/q^n$ the mean list size
for a *uniform* center. For any real $\gamma\ge0$, the probability that the received word has
at most $\gamma\mu$ nearby codewords is at most $\gamma$. No uniform-center tail claim is made.
The binomial sum for $V$ uses $\max(q-1,0)$, with the usual value one for a zeroth power.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §23.7, Exercise 23.15(5)–(6), p. 449. -/
theorem receivedCenter_small_list (C : Finset (Fin n → α)) (hC : C.Nonempty) (r : ℕ)
    (γ : ℝ) (hγ : 0 ≤ γ) :
    let q := Fintype.card α
    let V := ∑ j ∈ range (r + 1), n.choose j * (q - 1) ^ j
    let μ := C.card * V / (q : ℝ) ^ n
    ((receivedCenter C hC r).toOuterMeasure
      {y | (#{c ∈ C | hammingDist y c ≤ r} : ℝ) ≤ γ * μ}).toReal ≤ γ := by
  exact event_le C hC r _ γ hγ fun _ hy ↦ hy

/-- **Exponentially large lists with exponentially high transmission probability.**
Let $q\ge2$ be the size of a finite alphabet with decidable equality, fix a reference radius
$0<\delta\le1-1/q$, and let $\varepsilon>c>0$ be real numbers in natural logarithm units.
For every sufficiently large length $n$, consider a nonempty code $C$ whose log size is at
least $n(\log q-H(\delta)+\varepsilon)$, where $H$ is $q$-ary entropy in nats. There is a
fixed $0<\rho<\delta$, independent of $n$ and $C$, at which uniform codeword transmission and
uniform closed-ball noise of radius $\lfloor\rho n\rfloor$ yield at most $\exp((\varepsilon-c)n/3)$
candidates with probability at most $\exp(-cn)$. The reference value $\delta$ need not be the
code's relative distance.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §23.7, Exercise 23.15(7), p. 449, asks for exponentially many
candidates except with exponentially small probability beyond the GV bound at the code’s
relative distance. Using Proposition 3.3.3(ii), here the reference radius need not equal that
distance; the rate slack and exponents are in nats, and the smaller radius is fixed
independently of the code. -/
theorem receivedCenter_above_capacity (α : Type*) [Fintype α] [DecidableEq α]
    (hq : 2 ≤ Fintype.card α) {δ ε c : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 - 1 / (Fintype.card α : ℝ))
    (hc : 0 < c) (hgap : c < ε) :
    let q := Fintype.card α
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (C : Finset (Fin n → α)) (hC : C.Nonempty),
      exp (n * (log q - qaryEntropy q δ + ε)) ≤ C.card →
      let r := ⌊ρ * n⌋₊
      ((receivedCenter C hC r).toOuterMeasure
        {y | (#{x ∈ C | hammingDist y x ≤ r} : ℝ) ≤ exp (((ε - c) / 3) * n)}).toReal ≤
        exp (-c * n) ∧ exp (-c * n) < 1 := by
  intro q
  let η := (ε - c) / 3
  have hη : 0 < η := by dsimp [η]; linarith
  have hcont := (Real.qaryEntropy_continuous (q := q)).continuousAt (x := δ)
  have hnear := hcont.tendsto.eventually_const_lt (show qaryEntropy q δ - η < _ by linarith)
  obtain ⟨ρ, hρδ, hρ, hH⟩ := ((lt_mem_nhds hδ).and hnear).exists_lt
  have hρ1 : ρ ≤ 1 := by
    have hnn : 0 ≤ 1 / (Fintype.card α : ℝ) := by positivity
    linarith
  obtain ⟨N, hN⟩ := MathlibExt.InformationTheory.HammingBallVolume.sum_choose_mul_pow_ge_exp
    hq hρ.le hρ1 hη
  refine ⟨ρ, hρ, hρδ, max 1 N, ?_⟩
  intro n hn C hC hM r
  have hn₀ : 0 < n := (le_max_left 1 N).trans hn
  refine ⟨?_, exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) (by positivity))⟩
  have hV : exp (n * qaryEntropy q ρ - η * n) ≤ (vol q n r : ℝ) :=
    hN n ((le_max_right 1 N).trans hn)
  have hprod := mul_le_mul hM hV (exp_pos _).le (Nat.cast_nonneg _)
  rw [← exp_add] at hprod
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hQ : (q : ℝ) ^ n = exp (n * log q) := by rw [exp_nat_mul, exp_log hqR]
  have hlarge : exp (η * n) ≤ exp (-c * n) * (C.card * (vol q n r : ℝ) / (q : ℝ) ^ n) := by
    rw [mul_div_assoc', le_div_iff₀ (pow_pos hqR _), hQ, ← exp_add]
    apply le_trans _ (mul_le_mul_of_nonneg_left hprod (exp_pos _).le)
    rw [← exp_add, exp_le_exp]
    have h := mul_le_mul_of_nonneg_right hH.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    dsimp only [η] at h ⊢
    linarith
  apply event_le C hC r _ _ (exp_pos _).le
  intro y hy
  exact le_trans hy hlarge

end MathlibExt.Combinatorics.Coding.ListDecoding
