/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# Guessing a message with specified marginal distributions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(1),(5), p. 206. The exercise asks about prediction for a given joint law and
requests an example with an entropy gap. The sharp fixed-marginal optimization, attainment, and
exact one-bit bounds are proved here.
-/

@[expose] public section
namespace InformationTheory.FixedMarginalGuessing
open Finset
variable {A B : Type*} [Fintype A] [Fintype B]

/-- **Tables with prescribed marginals.** For finite observation and message sets, a coupling
is a nonnegative joint mass table with the specified row and column sums. Total mass need not
be one; when the two margins are probability laws, every coupling is a joint law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(5), p. 206, asks for correlated bit strings with specified entropy properties;
this fixed-marginal framework is defined here. -/
structure Couples (p : A → ℝ) (q : B → ℝ) (t : A → B → ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ t a b
  rows : ∀ a, ∑ b, t a b = p a
  cols : ∀ b, ∑ a, t a b = q b

/-- **Mass assigned to each prediction.** A deterministic predictor from finite observations
to messages assigns each observation's full marginal mass to its one predicted message.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(1),(5), p. 206, asks about guessing; the predicted marginal is used here to
vary the coupling while retaining the two marginal laws. -/
def bucket [DecidableEq B] (g : A → B) (p : A → ℝ) (b : B) : ℝ :=
  ∑ a, if g a = b then p a else 0

private lemma split_sum [DecidableEq B] (g : A → B) (f : A → ℝ) : ∑ b, bucket g f b = ∑ a, f a := by
  unfold bucket; rw [sum_comm]; simp

private lemma atom_le {J : Type*} [Fintype J] {f : J → ℝ} (hf : ∀ j, 0 ≤ f j) (j : J) :
    f j ≤ ∑ i, f i := single_le_sum (fun i _ ↦ hf i) (mem_univ j)

private lemma fill (p : A → ℝ) (q : B → ℝ) (s : A → B → ℝ) (hn : ∀ a b, 0 ≤ s a b)
    (hr : ∀ a, ∑ b, s a b ≤ p a) (hc : ∀ b, ∑ a, s a b ≤ q b) (mass : ∑ a, p a = ∑ b, q b) :
    ∃ t, Couples p q t ∧ ∀ a b, s a b ≤ t a b := by
  let r a := p a - ∑ b, s a b
  let c b := q b - ∑ a, s a b
  let d := ∑ a, r a
  have rn a : 0 ≤ r a := sub_nonneg.mpr (hr a)
  have cn b : 0 ≤ c b := sub_nonneg.mpr (hc b)
  have eq : ∑ b, c b = d := by simp only [c,d,r,sum_sub_distrib]; rw [mass,sum_comm (f := s)]
  have dn : 0 ≤ d := sum_nonneg (fun a _ ↦ rn a)
  by_cases hz : d = 0
  · refine ⟨s,⟨hn,fun a ↦ ?_,fun b ↦ ?_⟩,fun _ _ ↦ le_rfl⟩
    · have u : r a ≤ d := atom_le rn a; dsimp only [r] at u; linarith [hr a]
    · have u := atom_le cn b; rw [eq] at u; dsimp only [c] at u; linarith [hc b]
  · let t a b := s a b + r a * c b / d
    refine ⟨t,⟨fun a b ↦ add_nonneg (hn a b) (div_nonneg (mul_nonneg (rn a) (cn b)) dn),?_,?_⟩,
      fun a b ↦ le_add_of_nonneg_right (div_nonneg (mul_nonneg (rn a) (cn b)) dn)⟩
    · intro a; simp only [t,sum_add_distrib,← sum_div,← mul_sum,eq,mul_div_cancel_right₀ _ hz,r]
      ring
    · intro b; simp only [t,sum_add_distrib,← sum_div,← sum_mul]; change _ + d * c b / d = _
      rw [mul_comm d,mul_div_cancel_right₀ _ hz]; dsimp [c]; ring

/-- **Sharp success bound for a prescribed predictor and two marginals.** Fix nonnegative
weights on finite sets of observations and messages, of equal total mass. Over all joint
tables with these margins, the largest success mass of a given predictor is the sum, over
messages, of the smaller of the predicted and the actual marginal masses. The bound is
attained by a table, even with zero-mass rows or columns.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(1),(5), p. 206, concerns predicting under a specified joint law and asks for an
example. This optimization over couplings is proved here. -/
theorem fixed [DecidableEq B] (p : A → ℝ) (q : B → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b)
    (mass : ∑ a, p a = ∑ b, q b) (g : A → B) :
    let bound := ∑ b, min (bucket g p b) (q b)
    (∀ t, Couples p q t → (∑ a, t a (g a)) ≤ bound) ∧
    ∃ t, Couples p q t ∧ (∑ a, t a (g a)) = bound := by
  intro bound
  have upper (t : A → B → ℝ) (ht : Couples p q t) : (∑ a, t a (g a)) ≤ bound := by
    rw [← split_sum g (fun a ↦ t a (g a))]; apply sum_le_sum; intro b _
    apply le_min
    · apply sum_le_sum; intro a _; split <;> rename_i hh
      · exact (atom_le (ht.nonneg a) (g a)).trans_eq (ht.rows a)
      · simp
    · rw [← ht.cols b]; apply sum_le_sum; intro a _
      by_cases h : g a = b <;> simp [h,ht.nonneg]
  refine ⟨upper,?_⟩
  let v := bucket g p
  have vn b : 0 ≤ v b := sum_nonneg fun a _ ↦ by split <;> simp [hp]
  let h b := min (v b) (q b) / v b
  have hn b : 0 ≤ h b := div_nonneg (le_min (vn b) (hq b)) (vn b)
  have hle b : h b ≤ 1 := by
    by_cases z : v b = 0
    · simp [h,z]
    · exact (div_le_one (lt_of_le_of_ne (vn b) (Ne.symm z))).mpr (min_le_left ..)
  let s a b := if g a = b then p a * h b else 0
  have sn a b : 0 ≤ s a b := by dsimp [s]; split <;> positivity [hp a,hn b]
  have row a : (∑ b, s a b) ≤ p a := by
    simpa [s] using mul_le_of_le_one_right (hp a) (hle (g a))
  have col b : (∑ a, s a b) = min (v b) (q b) := by
    have eq : (∑ a, s a b) = v b * h b := by simp only [v,bucket,sum_mul,ite_mul,zero_mul,s]
    rw [eq]; by_cases z : v b = 0
    · simp [z,hq]
    · dsimp [h]; field_simp
  obtain ⟨t,ht,dom⟩ := fill p q s sn row (fun b ↦ (col b).le.trans (min_le_right ..)) mass
  refine ⟨t,ht,le_antisymm (upper t ht) ?_⟩
  have hsum : (∑ a, s a (g a)) = bound := by
    change _ = ∑ b, min (v b) (q b); simp_rw [← col]; rw [sum_comm]
    apply sum_congr rfl; intro a _; simp [s]
  exact hsum ▸ sum_le_sum (fun a _ ↦ dom a (g a))

/-- **Perfect guessing is a partition of the observation masses.** For finite observation
and message alphabets with nonnegative probability laws, some joint table with those margins
makes a specified predictor always right if and only if the predictor's fibers have exactly
the required message masses. In particular, a uniform target needs equal-mass fibers, not
merely a sufficiently large number of observations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(5), p. 206, asks for correlated sources; this partition criterion for perfect
guessing at fixed margins is proved here. -/
theorem perfect [DecidableEq B] (p : A → ℝ) (q : B → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b)
    (pn : ∑ a, p a = 1) (qn : ∑ b, q b = 1) (g : A → B) :
    (∃ t, Couples p q t ∧ ∑ a, t a (g a) = 1) ↔ ∀ b, bucket g p b = q b := by
  obtain ⟨ub,att⟩ := fixed p q hp hq (pn.trans qn.symm) g
  constructor
  · rintro ⟨t,ht,h⟩; have H := ub t ht; rw [h] at H
    have h₁ := sum_le_sum (s := (univ : Finset B)) (fun b _ ↦ min_le_left (bucket g p b) (q b))
    have h₂ := sum_le_sum (s := (univ : Finset B)) (fun b _ ↦ min_le_right (bucket g p b) (q b))
    rw [split_sum,pn] at h₁
    have eq : (∑ b, min (bucket g p b) (q b)) = 1 := by linarith
    have equal {f : B → ℝ} (hs : ∑ b, f b = 1) (dom : ∀ b, min (bucket g p b) (q b) ≤ f b) (b : B) :
        min (bucket g p b) (q b) = f b := by
      have z : ∑ b, (f b - min (bucket g p b) (q b)) = 0 := by rw [sum_sub_distrib,eq,hs]; ring
      have e := (sum_eq_zero_iff_of_nonneg (fun b _ ↦ sub_nonneg.mpr (dom b))).mp z b (mem_univ _)
      linarith
    intro b
    exact (equal ((split_sum g p).trans pn) (fun _ ↦ min_le_left ..) b).symm.trans
      (equal qn (fun _ ↦ min_le_right ..) b)
  · intro h; obtain ⟨t,ht,eq⟩ := att; refine ⟨t,ht,?_⟩; simpa only [h,min_self,qn] using eq


/-- **Optimize the predictor and the coupling together.** For finite observation and message
sets, with a nonempty message set and normalized nonnegative marginals, the smallest failure
probability equals the least total variation distance from the message law to a predicted
marginal. Both the predictor and a joint law attaining that minimum exist. This changes
which joint table is used, not the two marginal distributions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(1),(5), p. 206, asks about guessing and correlated sources. The minimum over
all maps and couplings is established here. -/
theorem optimal [Nonempty B] [DecidableEq B] (p : A → ℝ) (q : B → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hq : ∀ b, 0 ≤ q b) (pn : ∑ a, p a = 1) (qn : ∑ b, q b = 1) :
    let tv (g : A → B) := (∑ b, |bucket g p b - q b|) / 2
    ∃ g t, Couples p q t ∧ (∑ a, t a (g a)) = 1 - tv g ∧
      (∀ f, tv g ≤ tv f) ∧ ∀ (f : A → B) u, Couples p q u → (∑ a, u a (f a)) ≤ ∑ a, t a (g a) := by
  classical
  intro tv
  have formula (g : A → B) : (∑ b, min (bucket g p b) (q b)) = 1 - tv g := by
    have h (b : B) : 2 * min (bucket g p b) (q b) = bucket g p b + q b - |bucket g p b - q b| := by
      rcases le_total (bucket g p b) (q b) with le | le
      · rw [min_eq_left le, abs_of_nonpos (sub_nonpos.mpr le)]; ring
      · rw [min_eq_right le, abs_of_nonneg (sub_nonneg.mpr le)]; ring
    have H := sum_congr (s₁ := (univ : Finset B)) rfl (fun b _ ↦ h b)
    rw [← mul_sum,sum_sub_distrib,sum_add_distrib,split_sum,pn,qn] at H
    dsimp [tv]; linarith
  obtain ⟨g,_,hg⟩ := (univ : Finset (A → B)).exists_min_image tv univ_nonempty
  obtain ⟨t,ht,H⟩ := (fixed p q hp hq (pn.trans qn.symm) g).2
  rw [formula] at H
  refine ⟨g,t,ht,H,fun f ↦ hg f (mem_univ f),fun f u hu ↦ ?_⟩
  have U := (fixed p q hp hq (pn.trans qn.symm) f).1 u hu
  rw [formula] at U; rw [H]; linarith [hg f (mem_univ f)]

/-- **A uniform message that is easy to guess despite a concentrated observation.** On a
finite message alphabet of size $M>0$, let the observation report the true symbol with
probability $1-r$ and a fixed default symbol otherwise, for $0\le r\le1$. The largest
observation atom is $r+(1-r)/M$. Reporting the observation itself achieves the optimal
guess probability $1-r+r/M$, with ties permitted in the default row.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(5), p. 206, asks for a separation on bit strings. The construction on an
arbitrary alphabet and its exact probabilities are proved here. -/
theorem reveal (z : B) {r : ℝ} (hr : 0 ≤ r) (hR : r ≤ 1) :
    let M := (Fintype.card B : ℝ)
    ∃ p : B → ℝ, ∃ t, Couples p (fun _ : B ↦ 1 / M) t ∧
      p z = r + (1-r)/M ∧ (∀ x, p x ≤ p z) ∧
      (∑ x, t x x) = 1-r+r/M ∧ ∀ g : B → B, (∑ x, t x (g x)) ≤ ∑ x, t x x := by
  classical
  let : Nonempty B := ⟨z⟩
  intro M
  have hM : M ≠ 0 := by dsimp [M]; positivity
  let t (x y : B) := ((if x = y then 1-r else 0) + (if x = z then r else 0)) / M
  let p (x : B) := (1-r)/M + (if x = z then r else 0)
  refine ⟨p,t,⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro x y; dsimp [t]; apply div_nonneg _ (by dsimp [M]; positivity)
    split_ifs <;> linarith
  · intro x; dsimp [t,p]; rw [← sum_div,sum_add_distrib]
    by_cases h : x = z <;> simp [h,M]; field_simp
  · intro y; simp [t,← sum_div,sum_add_distrib]
  · simp [p,add_comm]
  · intro x; by_cases hx : x = z <;> simp [p,hx,hr]
  · simp [t,← sum_div,sum_add_distrib,M]; field_simp
  · intro g; apply sum_le_sum; intro x _
    apply div_le_div_of_nonneg_right _ (by dsimp [M]; positivity)
    simp only [ite_true, add_le_add_iff_right]; split <;> linarith

/-- **An entropy gap on two equal-length binary words.** For every natural $n$ there is a
joint law on two $n$-bit words with the message uniform (min-entropy $n$ bits). Both the
largest observation mass and the optimal single-guess success probability equal
$(1+2^{-n})/2$. Consequently observation min-entropy and average conditional message
min-entropy are each at most one bit; logarithms are base two.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(5), p. 206, asks for the asymptotic example. These equal probabilities and the
one-bit bounds for every length are established here. -/
theorem bits (n : ℕ) :
    let M := (2 : ℝ)^n
    let peak := (1 + 1 / M) / 2
    ∃ (p : (Fin n → Bool) → ℝ) (t : (Fin n → Bool) → (Fin n → Bool) → ℝ),
      Couples p (fun _ : Fin n → Bool ↦ 1 / M) t ∧
      p (fun _ ↦ false) = peak ∧ (∀ x, p x ≤ peak) ∧
      (∑ x, t x x) = peak ∧ (∀ g : (Fin n → Bool) → (Fin n → Bool), (∑ x, t x (g x)) ≤ peak) ∧
      Real.logb 2 M = n ∧ Real.logb 2 (1 / peak) ≤ 1 := by
  intro M peak
  obtain ⟨p,t,ht,hz,hx,hd,hg⟩ :=
    reveal (fun _ : Fin n ↦ false) (r := 1/2) (by norm_num) (by norm_num)
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at *
  have hz' : p (fun _ ↦ false) = peak := by rw [hz]; dsimp [peak,M]; ring
  have hd' : (∑ x, t x x) = peak := by rw [hd]; dsimp [peak,M]; ring
  refine ⟨p,t,ht,hz',fun x ↦ (hx x).trans_eq hz',hd',fun g ↦ (hg g).trans_eq hd',?_,?_⟩
  · simp [M,Real.logb_pow,Real.logb_self_eq_one]
  · have half : 1/2 ≤ peak := by
      dsimp [peak,M]; linarith [show (0:ℝ) ≤ 1 / (2:ℝ)^n by positivity]
    have pos : 0 < peak := by linarith
    have inv : 1 / peak ≤ 2 := (div_le_iff₀ pos).mpr (by linarith)
    simpa using Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity : 0 < 1 / peak) inv

end InformationTheory.FixedMarginalGuessing
