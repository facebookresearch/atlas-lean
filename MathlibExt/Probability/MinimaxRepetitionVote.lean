/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Exact minimax error of binary majority under independent symmetric noise

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Proposition 2.22, p. 23. Vadhan proves an equivalence of error regimes for BPP using
repetition and a concentration bound. The exact minimax value and finite limits on amplification
in the symmetric model are proved here; they do not lower-bound arbitrary BPP algorithms.
-/

@[expose] public section
namespace ProbabilityTheory.MinimaxRepetitionVote
open Finset

/-- **Probability of a specified transcript under the false label.** In $n$ independent
binary trials each reporting the wrong label with probability $p$, let $S$ be the set of
positions reporting true. The probability of this particular $S$ is $p^{|S|}(1-p)^{n-|S|}$.
Under the true label the same transcript has the false-label probability of its complement.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Proposition 2.22, p. 23, amplifies decisions by independent repetitions. The symmetric
transcript model and its exact weights are specified here. -/
def mass {n : ℕ} (p : ℝ) (S : Finset (Fin n)) := p ^ S.card * (1-p) ^ (n-S.card)

private lemma counts {n : ℕ} (f : ℕ → ℝ) : (∑ S : Finset (Fin n), f S.card) =
    ∑ k ∈ range (n+1), (n.choose k : ℝ) * f k := by
  simpa [nsmul_eq_mul] using sum_powerset_apply_card f (x := (univ : Finset (Fin n)))

private lemma total (n : ℕ) (p : ℝ) : (∑ S : Finset (Fin n), mass p S) = 1 := by
  unfold mass; rw [counts (n := n) (fun k ↦ p^k * (1-p)^(n-k))]
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    (add_pow p (1-p) n).symm

private def flip (n : ℕ) : Finset (Fin n) ≃ Finset (Fin n) :=
  ⟨fun S ↦ Sᶜ,fun S ↦ Sᶜ,compl_compl,compl_compl⟩

/-- **Fair-tie majority.** For a set of true answers among $n$ binary reports, return the
probability of deciding true: zero below half, one above half, and one half on a tie. The
empty transcript is a tie as well. This rule models an independent fair tie coin.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Proposition 2.22, p. 23, uses majority for amplification. The symmetric tie convention for
the minimax statement is fixed here. -/
noncomputable def majority {n : ℕ} (S : Finset (Fin n)) : ℝ :=
  if 2 * S.card < n then 0 else if n < 2 * S.card then 1 else 1/2

/-- **Two conditional decision errors.** A randomized rule $D$ specifies its probability of
answering true on each complete transcript of $n$ reports. The two components are its error
probabilities given a false and a true label, respectively, for symmetric flip rate $p$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Proposition 2.22, p. 23, treats both decision errors. These two finite sums are defined
here. -/
def errors {n : ℕ} (p : ℝ) (D : Finset (Fin n) → ℝ) : ℝ × ℝ :=
  (∑ S, mass p S * D S, ∑ S, mass p Sᶜ * (1 - D S))

/-- **Half the common mass of the two transcript laws.** Sum the lesser likelihood at each
of the finitely many transcripts, then divide by two. For $0\le p\le1/2$ the result is the
least possible worst-label error in the symmetric experiment.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Proposition 2.22, p. 23, gives asymptotic amplification. This exact common-mass value is
defined and justified here. -/
noncomputable def risk (n : ℕ) (p : ℝ) := (∑ S : Finset (Fin n), min (mass p S) (mass p Sᶜ)) / 2

private lemma swapped {n : ℕ} (p : ℝ) (S : Finset (Fin n)) :
    mass p Sᶜ = p^(n-S.card) * (1-p)^S.card := by
  have h : S.card ≤ n := card_le_univ S |>.trans_eq (Fintype.card_fin n)
  simp [mass,card_compl,Nat.sub_sub_self h]

private lemma ordered {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1 - p) {a b : ℕ} (h : a ≤ b) :
    p^b*(1-p)^a ≤ p^a*(1-p)^b := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
  have hh := pow_le_pow_left₀ hp hq c
  have nn : 0 ≤ p^a*(1-p)^a := mul_nonneg (pow_nonneg hp _) (pow_nonneg (hp.trans hq) _)
  simpa only [pow_add, mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_left hh nn

private lemma reflected {n : ℕ} (S : Finset (Fin n)) : majority Sᶜ = 1 - majority S := by
  have := card_le_univ S; simp only [Fintype.card_fin] at this
  simp only [majority, card_compl,Fintype.card_fin]; split_ifs <;> first | omega | norm_num

/-- **Majority attains the exact minimax value.** Suppose $n$ independent binary reports have
common flip probability $0\le p\le1/2$ under either label. Majority with a fair coin on ties
has the same error for both labels, equal to half the common mass. Any randomized rule on the
entire ordered transcript has worst conditional error at least this large. The bound assumes
no access to the true label other than through the reports.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Proposition 2.22, p. 23, uses majority and a concentration upper bound. The exact minimax
theorem for this symmetric experiment is proved here. -/
theorem minimax (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (half : p ≤ 1 / 2) :
    errors (n := n) p majority = (risk n p,risk n p) ∧
    ∀ D : Finset (Fin n) → ℝ, (∀ S, D S ∈ Set.Icc (0 : ℝ) 1) →
      risk n p ≤ max (errors p D).1 (errors p D).2 := by
  have cost (S : Finset (Fin n)) : mass p S * majority S + mass p Sᶜ * (1 - majority S) =
      min (mass p S) (mass p Sᶜ) := by
    have hc : S.card ≤ n := (card_le_univ S).trans_eq (Fintype.card_fin n)
    rw [swapped]; simp only [mass,majority]; split_ifs with h k
    · rw [min_eq_right (ordered hp (by linarith) (by omega))]; ring
    · rw [min_eq_left (ordered hp (by linarith) (by omega))]; ring
    · have eq : n-S.card = S.card := by omega
      rw [eq,min_self]; ring
  have eq : (errors (n := n) p majority).1 = (errors (n := n) p majority).2 := by
    have H := (flip n).sum_comp (fun S ↦ mass p S * majority S)
    simpa only [flip,Equiv.coe_fn_mk,reflected,errors] using H.symm
  have sumE : (errors (n := n) p majority).1 + (errors (n := n) p majority).2 = 2 * risk n p := by
    dsimp only [errors]; rw [← sum_add_distrib]; simp_rw [cost]; dsimp [risk]; ring
  refine ⟨Prod.ext (by linarith) (by linarith),?_⟩
  intro D prob
  have lo (S : Finset (Fin n)) : min (mass p S) (mass p Sᶜ) ≤
      mass p S * D S + mass p Sᶜ * (1-D S) := by
    have a := mul_le_mul_of_nonneg_right (min_le_left (mass p S) (mass p Sᶜ)) (prob S).1
    have b := mul_le_mul_of_nonneg_right (min_le_right (mass p S) (mass p Sᶜ))
      (sub_nonneg.mpr (prob S).2)
    linarith only [a,b]
  have H := sum_le_sum (s := univ) (fun S _ ↦ lo S)
  rw [sum_add_distrib] at H
  change _ ≤ (errors p D).1 + (errors p D).2 at H
  dsimp only [risk]; linarith [le_max_left (errors p D).1 (errors p D).2,
    le_max_right (errors p D).1 (errors p D).2]

/-- **Binomial tail with half weight on the tie.** At flip rate $0\le p\le1/2$, sum the
binomial masses for strictly more than $n/2$ errors and half the mass of an exact tie.
This equals the minimax error, including zero repetitions and degenerate flip probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Proposition 2.22, p. 23, proves amplification using a tail inequality. This exact finite
formula and tie contribution are derived here. -/
theorem binomial (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (half : p ≤ 1 / 2) :
    risk n p = ∑ k ∈ range (n+1), (n.choose k : ℝ) * (p^k * (1-p)^(n-k) *
      (if 2*k<n then 0 else if n<2*k then 1 else 1/2)) := by
  have eq := congrArg Prod.fst (minimax n hp half).1
  exact eq.symm.trans (counts (n := n) (fun k ↦ p^k * (1-p)^(n-k) *
    (if 2*k<n then 0 else if n<2*k then 1 else 1/2)))


private lemma prod_law {n : ℕ} (p : ℝ) (S : Finset (Fin n)) :
    mass p S * mass p Sᶜ = (p*(1-p))^n := by
  have h : S.card ≤ n := (card_le_univ S).trans_eq (Fintype.card_fin n)
  have eq : S.card + (n-S.card) = n := by omega
  rw [swapped, mass, mul_pow]
  calc _ = (p^S.card * p^(n-S.card)) * ((1-p)^S.card * (1-p)^(n-S.card)) := by ring
       _ = _ := by rw [← pow_add, ← pow_add, eq]

/-- **Two-sided bounds from the overlap of the transcript laws.** For $n$ independent binary
reports at a symmetric flip rate $0\le p\le1/2$, put $R$ for the minimax error. Then
$(4p(1-p))^n\le4R(1-R)$ and $2R\le(2\sqrt{p(1-p)})^n$. The first inequality rules out
arbitrarily reliable decisions from a fixed number of nearly fair reports; the second gives
a finite exponential upper bound without rounding the majority threshold.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Proposition 2.22, p. 23, uses concentration to amplify success. The two-sided transcript
comparison and both constants here are derived for symmetric noise. -/
theorem overlap_bounds (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (half : p ≤ 1 / 2) :
    (4*p*(1-p))^n ≤ 4*risk n p*(1-risk n p) ∧
    2*risk n p ≤ (2*Real.sqrt (p*(1-p)))^n := by
  let lo (S : Finset (Fin n)) := min (mass p S) (mass p Sᶜ)
  let hi (S : Finset (Fin n)) := max (mass p S) (mass p Sᶜ)
  have hq : 0 ≤ 1-p := by linarith
  have hn (S : Finset (Fin n)) : 0 ≤ mass p S := mul_nonneg (pow_nonneg hp _) (pow_nonneg hq _)
  have low S : 0 ≤ lo S := le_min (hn S) (hn Sᶜ)
  have high S : 0 ≤ hi S := (hn S).trans (le_max_left ..)
  have L : ∑ S, lo S = 2 * risk n p := by dsimp [risk,lo]; ring
  have both : (∑ S, lo S) + (∑ S, hi S) = 2 := by
    rw [← sum_add_distrib]; simp only [lo,hi,min_add_max,sum_add_distrib,total]
    have H := (flip n).sum_comp (mass p); change (∑ S : Finset (Fin n), mass p Sᶜ) = _ at H
    rw [H,total]; norm_num
  have H : (∑ S, hi S) = 2 - 2*risk n p := by linarith
  let a := Real.sqrt (p*(1-p))
  have ha : a^2 = p*(1-p) := Real.sq_sqrt (mul_nonneg hp hq)
  have constant (S : Finset (Fin n)) : Real.sqrt (lo S) * Real.sqrt (hi S) = a^n := by
    rw [← Real.sqrt_mul (low S),show lo S * hi S = _ from min_mul_max _ _,prod_law]
    rw [← ha, ← pow_mul, Nat.mul_comm, pow_mul]
    exact Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)
  have K : (∑ S : Finset (Fin n), Real.sqrt (lo S)*Real.sqrt (hi S)) = (2*a)^n := by
    simp_rw [constant]; simp [mul_pow]
  have CS := sum_mul_sq_le_sq_mul_sq (univ : Finset (Finset (Fin n)))
    (fun S ↦ Real.sqrt (lo S)) (fun S ↦ Real.sqrt (hi S))
  simp only [K,Real.sq_sqrt (low _),Real.sq_sqrt (high _),L,H] at CS
  refine ⟨?_,?_⟩
  · have poweq : ((2*a)^n)^2 = (4*p*(1-p))^n := by
      rw [← pow_mul,Nat.mul_comm,pow_mul,mul_pow,ha]; ring
    rw [poweq] at CS; linarith
  · rw [← L,← K]; apply sum_le_sum; intro S _
    calc lo S = Real.sqrt (lo S) * Real.sqrt (lo S) := (Real.mul_self_sqrt (low S)).symm
         _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt min_le_max) (Real.sqrt_nonneg _)

/-- **Necessary repetitions for one-third error.** Suppose each report is independently
correct with probability $1/2+g$, where $0\le g\le1/2$. If a randomized decision based on
$n$ such binary reports errs with probability at most one third under each hidden label,
then $36ng^2\ge1$. This lower bound concerns black-box decisions using just the reports,
not algorithms with additional access to the original input.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Proposition 2.22, p. 23, gives a sufficiency argument for weak two-sided bias. The converse
for this restricted repetition experiment is proved here. -/
theorem necessary (n : ℕ) {g : ℝ} (hg : 0 ≤ g) (half : g ≤ 1 / 2) (D : Finset (Fin n) → ℝ)
    (prob : ∀ S, D S ∈ Set.Icc (0 : ℝ) 1)
    (ok : max (errors (1 / 2 - g) D).1 (errors (1 / 2 - g) D).2 ≤ 1 / 3) :
    1 ≤ 36 * n * g ^ 2 := by
  let p := 1/2-g
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hi : p ≤ 1/2 := by dsimp [p]; linarith
  have hr : risk n p ≤ 1/3 := ((minimax n hp hi).2 D prob).trans ok
  have C := (overlap_bounds n hp hi).1
  rw [show 4*p*(1-p) = 1 + -(4*g^2) by dsimp [p]; ring] at C
  have B := one_add_mul_le_pow (a := -(4*g^2))
    (by nlinarith [mul_nonneg hg (sub_nonneg.mpr half)]) n
  nlinarith only [B.trans C, mul_nonneg (sub_nonneg.mpr hr) (by linarith : 0 ≤ 2/3-risk n p)]

end ProbabilityTheory.MinimaxRepetitionVote
