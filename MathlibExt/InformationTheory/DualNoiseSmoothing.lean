/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Smoothing a uniform binary affine code by coordinate noise

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problems 5.3–5.4, p. 160. The textbook asks about unique recovery for a fixed transmission
in one random-error regime and recalls the linear-code setting. The exact smoothing identities
concern the output distribution of a random codeword, not recovery of that codeword.
-/

@[expose] public section

namespace InformationTheory.DualNoise

open Finset
variable {n : ℕ}
private abbrev F := ZMod 2
private abbrev V (n : ℕ) := Fin n → ZMod 2
private abbrev sg (b : F) : ℝ := if b = 0 then 1 else -1
private abbrev dot (a x : V n) := ∑ i, a i * x i
private lemma add_sg (a b : F) : sg (a+b) = sg a * sg b := by
  have all (c : F) : c = 0 ∨ c = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c
  rcases all a with rfl | rfl <;> rcases all b with rfl | rfl <;>
    norm_num [sg] ; decide
private lemma prod_sg (f : Fin n → F) (s : Finset (Fin n)) :
    sg (∑ i ∈ s, f i) = ∏ i ∈ s, sg (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [sg]
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,add_sg,ih]

/-- **Binary parity character.**
On frequency $a$ and word $x$, take the real sign of their binary dot product. A zero dot
product gives $+1$. This convention uses the field's additive zero as the no-flip symbol.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problems 5.3–5.4, p. 160; these exercises supply the binary setting, not this transform
formula. -/
noncomputable def chi (a x : Fin n → ZMod 2) : ℝ := if (∑ i, a i*x i) = 0 then 1 else -1
private lemma chi_add (a x y : V n) : chi a (x+y) = chi a x * chi a y := by
  change sg _ = sg _ * sg _; simp only [Pi.add_apply,mul_add,sum_add_distrib,add_sg]
private lemma chi_sq (a x : V n) : chi a x ^ 2 = 1 := by simp [chi]
private lemma chi_symm (a x : V n) : chi a x = chi x a := by simp only [chi,mul_comm]
private lemma sum_two (f : F → ℝ) : ∑ b, f b = f 0 + f 1 := by
  rw [show (univ : Finset F) = {0,1} by decide]; simp [zero_ne_one]
private lemma orth (x : V n) : (∑ a, chi a x) = if x = 0 then (2:ℝ)^n else 0 := by
  have h (b : F) : (∑ c : F, sg (c*b)) = if b=0 then (2:ℝ) else 0 := by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) b with rfl | rfl <;>
      rw [sum_two] <;> norm_num [sg]
  simp_rw [show ∀ a, chi a x = ∏ i, sg (a i*x i) from fun a ↦ prod_sg _ _]
  rw [← Fintype.prod_sum (fun i c ↦ sg (c*x i))]; simp_rw [h]
  split_ifs with hx
  · simp [hx]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hx; exact prod_eq_zero (mem_univ i) (by simpa using hi)

/-- **The dual words, expressed by orthogonality to the given code.**
This finite set contains a vector precisely when its dot product with every original
codeword vanishes. It includes zero even for the whole-space and zero-dimensional codes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.4, p. 160; the linear-code setup motivates the annihilator used here, not a
smoothing claim in the problem. -/
noncomputable def dual (C : Submodule (ZMod 2) (Fin n → ZMod 2)) : Finset (Fin n → ZMod 2) := by
  classical exact univ.filter fun a ↦ ∀ c : C, (∑ i, a i * c.val i) = 0

open Classical in
private lemma annihilate (C : Submodule F (V n)) (a : V n) :
    (univ.expect fun c : C ↦ chi a c.val) = if a ∈ dual C then 1 else 0 := by
  classical
  split_ifs with h
  · have H := (mem_filter.mp h).2
    simp only [chi,H,ite_true,expect_const univ_nonempty]
  · have h' : ¬∀ c : C, dot a c.val = 0 := fun H ↦ h (mem_filter.mpr ⟨mem_univ _,H⟩)
    obtain ⟨v,hv⟩ := not_forall.mp h'
    let f (c : C) := chi a c.val
    have neg (c : C) : f ((Equiv.addRight v) c) = -f c := by
      change chi a (c.val+v.val) = -chi a c.val
      rw [chi_add, show chi a v.val = -1 from ite_eq_right hv]; ring
    have same := Fintype.expect_equiv (Equiv.addRight v) _ f (fun _ ↦ rfl)
    simp_rw [neg] at same; simp only [expect_neg_distrib] at same
    change univ.expect f = 0; linarith

/-- **Independent noise on a binary vector.**
For per-coordinate probabilities $p_i$, the mass of an error vector is the product of
$p_i$ on flipped positions and $1-p_i$ on all others. Parameters zero and one are allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.3, p. 160; the exercise uses a common flip probability. This product law permits
unequal probabilities. -/
noncomputable def noise (p : Fin n → ℝ) (e : Fin n → ZMod 2) : ℝ :=
  ∏ i, if e i = 0 then 1-p i else p i

/-- **Output mass for a uniform affine input.**
Draw $c$ uniformly from the submodule $C$, transmit $u+c$, and add an independent error
vector. The mass of $y$ averages the noise masses at $y-(u+c)$. This samples codewords,
not a fixed transmitted message; no injectivity of an external encoder is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problems 5.3–5.4, p. 160; smoothing a uniform affine input is the experiment defined here,
distinct from the source's fixed-word decoding question. -/
noncomputable def mass (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (u : Fin n → ZMod 2)
    (p : Fin n → ℝ) (y : Fin n → ZMod 2) : ℝ := by
  classical exact univ.expect (fun c : C ↦ noise p (y-(u+c.val)))

/-- **Walsh transform for an output mass, not a density.**
For masses $P_y$, sum $P_y\chi_a(y)$. Equivalently this is the uniform-average Fourier
coefficient of the density $2^nP_y$; there is no second division by the ambient size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problems 5.3–5.4, p. 160; the convention for the uniform-input transform is fixed here. -/
noncomputable def walsh (P : (Fin n → ZMod 2) → ℝ) (a : Fin n → ZMod 2) := ∑ y, P y * chi a y

private lemma noise_coeff (p : Fin n → ℝ) (a : V n) :
    walsh (noise p) a = ∏ i ∈ univ.filter (fun i ↦ a i ≠ 0), (1-2*p i) := by
  let f i (b : F) := if b=0 then 1-p i else p i
  have h i : (∑ b : F, f i b * sg (a i*b)) = if a i ≠ 0 then 1-2*p i else 1 := by
    rw [sum_two]; by_cases ha : a i = 0 <;> simp [f,sg,ha]; ring
  unfold walsh; simp_rw [show ∀ y, chi a y = ∏ i, sg (a i*y i) from fun y ↦ prod_sg _ _]
  simp only [noise,← prod_mul_distrib]; rw [← Fintype.prod_sum (fun i b ↦ f i b * sg (a i*b))]
  simp_rw [h]; rw [prod_filter]

/-- **Exact dual Fourier coefficient with its coset phase.**
At a dual word the normalized density coefficient is the sign of the shift times the
product of the coordinate biases on its support. Every nondual coefficient vanishes.
Translation affects the sign but does not change squared coefficients.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problems 5.3–5.4, p. 160; the exact spectrum of a smoothed affine code is derived here. -/
theorem coefficient (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (u a : Fin n → ZMod 2)
    (p : Fin n → ℝ) : walsh (mass C u p) a = if a ∈ dual C then
      chi a u * ∏ i ∈ univ.filter (fun i ↦ a i ≠ 0), (1-2*p i) else 0 := by
  classical
  have trans (v : V n) : (∑ y, noise p (y-v) * chi a y) = chi a v * walsh (noise p) a := by
    rw [← Equiv.sum_comp (Equiv.addRight v) (fun y ↦ noise p (y-v)*chi a y)]
    simp only [Equiv.coe_addRight,add_sub_cancel_right]
    simp only [chi_add,walsh,mul_sum]; apply sum_congr rfl; intro y _; ring
  simp only [walsh,mass,expect_mul]; rw [← expect_sum_comm]; simp_rw [trans,chi_add]
  simp only [← expect_mul,← mul_expect,annihilate,noise_coeff]; split_ifs <;> ring

private lemma dual_zero (C : Submodule F (V n)) : (0 : V n) ∈ dual C := by classical simp [dual]

/-- **The channel produces a probability law.**
If each flip probability lies in the closed unit interval, every output mass is nonnegative
and the total is one. Neither the code size nor the shift nor the number of deterministic
coordinates changes the normalization.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problems 5.3–5.4, p. 160; normalization of the uniform-codeword mixture with heterogeneous
flips is checked here. -/
theorem law (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (u : Fin n → ZMod 2)
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    (∀ y, 0 ≤ mass C u p y) ∧ ∑ y, mass C u p y = 1 := by
  classical
  constructor
  · intro y; apply expect_nonneg; intro c _; apply prod_nonneg; intro i _
    split_ifs <;> first | exact (hp i).1 | exact sub_nonneg.mpr (hp i).2
  · simpa [walsh,chi,dual_zero] using coefficient C u 0 p

private lemma orth_pair (x y : V n) :
    (∑ a, chi a x * chi a y) = if x=y then (2:ℝ)^n else 0 := by
  simp_rw [← chi_add]; rw [orth]
  have e : -y = y := by funext i; exact (by decide : ∀ z : ZMod 2, -z=z) (y i)
  simp only [add_eq_zero_iff_eq_neg,e]

private lemma parseval (P : V n → ℝ) : (∑ a, walsh P a ^ 2) = 2^n * ∑ x, P x^2 := by
  have term (a x y : V n) : P x * chi a x * (P y * chi a y) = (P x*P y)*(chi a x*chi a y) := by ring
  simp only [walsh,sq,sum_mul_sum,term]; rw [sum_comm]; simp_rw [sum_comm (s := univ (α := V n))
    (f := fun a y ↦ (P _*P y)*(chi a _*chi a y)), ← mul_sum, orth_pair]
  simp [mul_ite,← sum_mul]; ring

/-- **Chi-square divergence from uniform.**
For a mass function on the binary cube sum the squared differences from $2^{-n}$, divided
by $2^{-n}$. This is the Pearson chi-square divergence, not total variation or decoding error.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problems 5.3–5.4, p. 160; this discrepancy from uniform is used here, not the exercise's
unique-decoding criterion. -/
noncomputable def chiSquare (P : (Fin n → ZMod 2) → ℝ) := (2:ℝ)^n * ∑ y, (P y - 1/2^n)^2

private lemma flat_coeff (a : V n) : walsh (fun _ ↦ 1/2^n) a = if a=0 then 1 else 0 := by
  simp only [walsh,← mul_sum]; rw [show (∑ y, chi a y) = _ from (sum_congr rfl (fun y _ ↦
    chi_symm a y)).trans (orth a)]; split_ifs <;> simp

/-- **Exact squared-bias sum on the nonzero dual.**
For uniform input on an affine coset, chi-square divergence from uniform is the sum over
nonzero dual words of the product of squared coordinate biases on their supports. There
is no code-size factor and no dependence on the chosen shift. The empty sum is zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problems 5.3–5.4, p. 160; this smoothing identity is proved here for uniform affine input,
rather than inferred from the source's fixed-transmission question. -/
theorem squared_bias (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (u : Fin n → ZMod 2)
    (p : Fin n → ℝ) : chiSquare (mass C u p) =
      ∑ a ∈ (dual C).erase 0, ∏ i ∈ univ.filter (fun i ↦ a i ≠ 0), (1-2*p i)^2 := by
  classical
  let P := mass C u p; let Δ (y : V n) := P y - 1/(2:ℝ)^n
  have coeff (a : V n) : walsh Δ a = walsh P a - walsh (fun _ ↦ 1/2^n) a := by
    simp only [Δ,walsh,sub_mul,sum_sub_distrib]
  change (2:ℝ)^n * ∑ y, Δ y^2 = _
  rw [← parseval, show (dual C).erase 0 = univ.filter (fun a ↦ a ∈ (dual C).erase 0) by ext; simp,
    sum_filter]
  apply sum_congr rfl; intro a _; rw [coeff,flat_coeff]; dsimp only [P]; rw [coefficient]
  by_cases z : a=0
  · subst a; simp [dual_zero,chi]
  · by_cases h : a ∈ dual C <;> simp [h,z,mul_pow,chi_sq,prod_pow]

/-- **Exactly uniform iff the fair coordinates hit every nonzero dual support.**
Each flip probability is in $[0,1]$. The output is pointwise uniform precisely when each
nonzero dual word uses some coordinate with flip probability $1/2$. Deterministic flips
can change a phase but do not erase any dual bias. The criterion is the same for every coset.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problems 5.3–5.4, p. 160; this criterion for uniformity is a local Fourier consequence, not
a claim about recovering the transmitted message. -/
theorem uniform_iff (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (u : Fin n → ZMod 2)
    (p : Fin n → ℝ) : (∀ y, mass C u p y = 1/2^n) ↔
      ∀ a ∈ dual C, a ≠ 0 → ∃ i, a i ≠ 0 ∧ p i = 1/2 := by
  have eq : (∀ y, mass C u p y = 1/2^n) ↔ chiSquare (mass C u p) = 0 := by
    simp only [chiSquare,mul_eq_zero,pow_ne_zero n (by norm_num : (2:ℝ)≠0),false_or,
      sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _),mem_univ,true_implies,
      sq_eq_zero_iff,sub_eq_zero]
  rw [eq,squared_bias,sum_eq_zero_iff_of_nonneg (fun _ _ ↦ prod_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [mem_erase,prod_eq_zero_iff,mem_filter,mem_univ,true_and,sq_eq_zero_iff]
  constructor
  · intro h a ha hn; obtain ⟨i,hi,hp⟩ := h a ⟨hn,ha⟩; exact ⟨i,hi,by linarith⟩
  · rintro h a ⟨hn,ha⟩; obtain ⟨i,hi,hp⟩ := h a ha hn; exact ⟨i,hi,by linarith⟩

/-- **Normalized density coefficient and pointwise output expansion.**
The uniform average of the output density times the character equals its mass transform.
Conversely every output probability is obtained by the inverse character sum with factor
$2^{-n}$. Substituting `coefficient` removes every nondual term and retains the coset phase.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problems 5.3–5.4, p. 160; this reconstruction of the output law is part of the local
smoothing analysis. -/
theorem expansion (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (u : Fin n → ZMod 2)
    (p : Fin n → ℝ) (x : Fin n → ZMod 2) : let P := mass C u p
    (univ.expect fun y ↦ ((2:ℝ)^n * P y) * chi x y) = walsh P x ∧
      P x = (∑ a ∈ dual C, chi a u * (∏ i ∈ univ.filter (fun i ↦ a i ≠ 0), (1-2*p i)) *
        chi a x) / 2^n := by
  intro P
  constructor
  · simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_fin,ZMod.card,
      Nat.cast_pow,Nat.cast_ofNat,mul_assoc,← mul_sum,walsh]; field_simp
  · have H : (∑ a, walsh P a * chi a x) = P x * 2^n := by
      simp only [walsh,sum_mul]; rw [sum_comm]; simp only [mul_assoc,← mul_sum,orth_pair,
        mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
    rw [(eq_div_iff (by positivity : (2:ℝ)^n ≠ 0)).mpr H.symm]; congr 1
    simp only [P,coefficient,ite_mul,zero_mul,← sum_filter]; simp

/-- **Common flip rate grouped by dual weight.**
When all coordinates flip with probability $t$, collect the nonzero dual words by their
Hamming weights. The coefficient at weight $w$ is their number, and the multiplier is
$(1-2t)^{2w}$. The zero word is excluded before grouping, including at dimension zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problems 5.3–5.4, p. 160; the common-noise specialization uses the dual weight enumerator
here, rather than decoding the word sent. -/
theorem enumerator (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (u : Fin n → ZMod 2) (t : ℝ) :
    chiSquare (mass C u (fun _ ↦ t)) = ∑ w ∈ range (n+1),
      (((dual C).erase 0).filter fun a ↦ (univ.filter fun i ↦ a i ≠ 0).card = w).card *
        (1-2*t)^(2*w) := by
  rw [squared_bias]; let wt (a : V n) := (univ.filter fun i ↦ a i ≠ 0).card
  simp only [prod_const,← pow_mul]; symm
  rw [← sum_fiberwise_of_maps_to (g := wt) (t := range (n+1)) (fun a _ ↦
    mem_range.mpr (Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin n))))]
  apply sum_congr rfl; intro w _; symm; apply (sum_eq_card_nsmul (b := (1-2*t)^(2*w)) ?_).trans
      (by simp [wt,nsmul_eq_mul])
  intro a ha; change _ ^ (2*wt a) = _; rw [(mem_filter.mp ha).2]

/-- **Two-sided total-variation control.**
Relative to the uniform cube, twice the total variation is at most the square root of the
chi-square divergence. Each nonzero dual bias in absolute value is also a lower bound on
twice the variation. Thus both sides are explicit from the coordinate rates; neither
quantity is a probability of decoding the original codeword incorrectly.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problems 5.3–5.4, p. 160; these statistical-distance estimates are local consequences for
the uniform affine input law. -/
theorem variation (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (u : Fin n → ZMod 2)
    (p : Fin n → ℝ) : let P := mass C u p; let tv := (∑ y, |P y - 1/2^n|)/2
    2*tv ≤ Real.sqrt (chiSquare P) ∧ ∀ a ∈ (dual C).erase 0,
      |∏ i ∈ univ.filter (fun i ↦ a i ≠ 0), (1-2*p i)| ≤ 2*tv := by
  intro P tv; let f (y : V n) := P y - 1/(2:ℝ)^n
  have E : 2*tv = ∑ y, |f y| := by dsimp [f,tv]; ring
  rw [E]; constructor
  · apply Real.le_sqrt_of_sq_le; change _ ≤ (2:ℝ)^n * ∑ x, f x^2
    simpa only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_fun,
      Fintype.card_fin,ZMod.card,Nat.cast_pow,Nat.cast_ofNat,sq_abs] using
      sum_mul_sq_le_sq_mul_sq univ (fun _ : V n ↦ (1:ℝ)) (fun y ↦ |f y|)
  · intro a ha; obtain ⟨nz,mem⟩ := mem_erase.mp ha
    have H := abs_sum_le_sum_abs (fun y ↦ f y * chi a y) univ
    have unit (v : V n) : |chi a v| = 1 := by unfold chi; split_ifs <;> norm_num
    have eq : walsh f a = walsh P a := by
      simp only [walsh,f,sub_mul,sum_sub_distrib]; rw [show (∑ i : V n, 1/(2:ℝ)^n*chi a i) = 0 by
        simpa only [walsh,ite_eq_right nz] using flat_coeff a]; simp
    change |walsh f a| ≤ _ at H; rw [eq,coefficient,ite_eq_left mem,abs_mul,unit,one_mul] at H
    simpa only [abs_mul,unit,mul_one] using H

end InformationTheory.DualNoise
