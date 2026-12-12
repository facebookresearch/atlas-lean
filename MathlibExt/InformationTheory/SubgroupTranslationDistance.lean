/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import MathlibExt.Probability.FiniteStatisticalDistance
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Subgroup translations of a finite key law

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.10, pp. 207–208. The exercise defines statistical secrecy for message pairs and
discusses deterministic extraction with a uniform one-time-pad example. The exact finite-group
coset criteria and quantitative distance comparisons are proved here.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.InformationTheory.SubgroupTranslationDistance

open Finset MathlibExt.Probability.FiniteStatisticalDistance
open MathlibExt.Probability.MarkovMixing (tvDist tvDist_comm tvDist_eq_sum_abs_sub_div_two)

variable {G : Type*} [AddCommGroup G]

/-- **Output given one message.** Translating the key by $a$ gives output $x$ exactly when the
key was $x-a$. For a normalized key law this is its pushforward under addition of $a$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.10, pp. 207–208, uses binary addition for its pad example. Here the translation is in
an arbitrary finite abelian group. -/
def shift (p : G → ℝ) (a x : G) : ℝ := p (x-a)

/-- **Average over the allowed message subgroup.** For finite $H$ average the shifted laws
with equal weights. With an independent uniform message this is the unconditioned output law;
it preserves the quotient marginal, not necessarily uniform on the whole finite group.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.10, p. 208, mentions uniform binary keys. The comparison with the coset average of an
arbitrary key law is introduced here. -/
noncomputable def flat (H : AddSubgroup G) [Fintype H] (p : G → ℝ) (x : G) : ℝ :=
  (∑ h : H, shift p h x) / Fintype.card H

private lemma sum_shift [Fintype G] (f : G → ℝ) (a : G) : (∑ x, f (x-a)) = ∑ x, f x := by
  simp_rw [sub_eq_add_neg]; exact Equiv.sum_comp (Equiv.addRight (-a)) f

private lemma invariant (H : AddSubgroup G) [Fintype H] (p : G → ℝ) (h : H) (x : G) :
    flat H p (x-h) = flat H p x := by
  unfold flat; congr 1
  have hx (a : H) : shift p a (x-h) = shift p (a+h : H) x := by
    unfold shift; congr 1; change x - h.val - a.val = x - (a.val + h.val); abel
  simp_rw [hx]; exact Equiv.sum_comp (Equiv.addRight h) (fun a : H ↦ shift p a x)

variable [Fintype G]

private lemma equiv_tv (p q : G → ℝ) (a : G) :
    tvDist (shift p a) (shift q a) = tvDist p q := by
  rw [tvDist_eq_sum_abs_sub_div_two, tvDist_eq_sum_abs_sub_div_two]; congr 1
  exact sum_shift (fun x ↦ |p x - q x|) a

private lemma rel_tv (p : G → ℝ) (a b : G) :
    tvDist (shift p a) (shift p b) = tvDist p (shift p (b-a)) := by
  rw [← equiv_tv p (shift p (b-a)) a]; congr 1; funext x; unfold shift; congr 1; abel

omit [AddCommGroup G] in
private lemma tv_zero (p q : G → ℝ) : tvDist p q = 0 ↔ p = q := by
  rw [tvDist_eq_sum_abs_sub_div_two, div_eq_zero_iff]; norm_num
  rw [sum_eq_zero_iff_of_nonneg (fun i _ ↦ abs_nonneg _)]; simp [funext_iff,sub_eq_zero]

omit [AddCommGroup G] in
private lemma tri (p q r : G → ℝ) : tvDist p r ≤ tvDist p q + tvDist q r := by
  simp only [tvDist_eq_sum_abs_sub_div_two, ← add_div, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ ↦ abs_sub_le ..) (by norm_num)

open scoped Classical in
/-- **Actual coset mass and normalization.** For a nonnegative normalized law on a finite
abelian group, the flat density at $x$ is the total original mass of $x+H$ divided by $|H|$.
The comparison law is nonnegative and normalized too, including for the trivial subgroup.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.10, p. 208, gives an example with uniform binary key. This finite coset mass accounting
for nonuniform keys and restricted messages is derived here. -/
theorem coset_mass (H : AddSubgroup G) [Fintype H] (p : G → ℝ) (hp : ∑ x, p x = 1)
    (hn : ∀ x, 0 ≤ p x) : (∀ x, 0 ≤ flat H p x) ∧ (∑ x, flat H p x) = 1 ∧
      ∀ x, flat H p x = (∑ y ∈ univ.filter (fun y ↦ x - y ∈ H), p y) / Fintype.card H := by
  classical
  refine ⟨fun x ↦ div_nonneg (sum_nonneg fun h _ ↦ hn _) (Nat.cast_nonneg _), ?_, ?_⟩
  · simp only [flat, ← sum_div, shift]; rw [sum_comm]; simp [sum_shift, hp, Fintype.card_ne_zero]
  · intro x; unfold flat; congr 1
    refine sum_bij' (s := (univ : Finset H)) (t := univ.filter (fun y ↦ x - y ∈ H))
      (f := fun h : H ↦ shift p h x) (g := p) (fun h _ ↦ x-(h : G))
      (fun y hy ↦ (⟨x - y,(mem_filter.mp hy).2⟩ : H)) ?_ ?_ ?_ ?_ ?_
    · intro h _; simp
    · intro y _; exact mem_univ _
    · intro h _; ext1; simp
    · intro y _; simp
    · intros; rfl

/-- **Perfect pairwise secrecy is exactly coset flatness.** For a finite abelian key group,
all messages in a subgroup give identical laws iff the key mass is constant within each
coset, iff the key equals its subgroup average. The equivalences are algebraic and do not
require division by a coset's mass, so zero-mass cosets present no exception.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.10, p. 208, defines perfect pairwise security and gives a uniform pad example. This
subgroup characterization for arbitrary key laws is proved here. -/
theorem perfect (H : AddSubgroup G) [Fintype H] (p : G → ℝ) :
    let sec := ∀ a b : H, tvDist (shift p a) (shift p b) = 0
    let constant := ∀ x y : G, x - y ∈ H → p x = p y
    (sec ↔ constant) ∧ (constant ↔ p = flat H p) := by
  intro sec constant
  have hs : sec → constant := by
    intro h x y hc
    have he := congrFun ((tv_zero ..).mp (h 0 ⟨x - y,hc⟩)) x
    simpa [shift] using he
  have hc : constant → p = flat H p := by
    intro h; funext x
    have he (a : H) : shift p a x = p x := (h x (x-a) (by simp)).symm
    simp [flat, he, Fintype.card_ne_zero]
  have hf (e : p = flat H p) : sec := by
    intro a b; apply (tv_zero ..).mpr; funext x
    change p (x-a) = p (x-b); conv_lhs => rw [e]
    conv_rhs => rw [e]
    rw [invariant, invariant]
  exact ⟨⟨hs,fun h ↦ hf (hc h)⟩, ⟨hc, fun e ↦ hs (hf e)⟩⟩

private lemma shifted_flat (H : AddSubgroup G) [Fintype H] (p : G → ℝ) (a : H) :
    tvDist (shift p a) (flat H p) = tvDist p (flat H p) := by
  have he : shift (flat H p) a = flat H p := funext (invariant H p a)
  rw [← equiv_tv p (flat H p) a, he]

/-- **Uniform-message joint distance to independence.** For a finite abelian group, a subgroup
of allowed messages and a normalized nonnegative key independent of the uniform message, the
output marginal is the coset average. Joint TV from the product of the uniform message and
this *actual* output marginal is precisely the TV of the key from its coset average.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.10, p. 208, defines pairwise message comparisons. This joint-versus-product
identity is an additional result for uniform subgroup messages. -/
theorem joint (H : AddSubgroup G) [Fintype H] (p : G → ℝ) (hp : ∑ x, p x = 1)
    (hn : ∀ x, 0 ≤ p x) :
    let u := fun _ : H ↦ (Fintype.card H : ℝ)⁻¹
    let K := fun a : H ↦ shift p a.val
    let J := sharedMass u K
    (∀ z, 0 ≤ J z) ∧ (∑ z, J z) = 1 ∧ (∀ a, (∑ x, J (a,x)) = u a) ∧
      (∀ x, (∑ a, J (a,x)) = flat H p x) ∧
      tvDist J (fun z ↦ u z.1 * flat H p z.2) = tvDist p (flat H p) := by
  intro u K J
  have hu (a : H) : 0 ≤ u a := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hu1 : ∑ a, u a = 1 := by simp [u, Fintype.card_ne_zero]
  have hK (a : H) : ∑ x, K a x = 1 := (sum_shift p a).trans hp
  refine ⟨sharedMass_nonneg hu (fun a x ↦ hn _), sum_sharedMass_eq_one hu1 hK, ?_, ?_, ?_⟩
  · intro a; simp only [J, sharedMass, ← mul_sum, hK, mul_one]
  · intro x; simp only [J,sharedMass,u,K,flat,← mul_sum,div_eq_inv_mul]
  · change tvDist (sharedMass u K) (sharedMass u (fun _ ↦ flat H p)) = _
    rw [tvDist_sharedMass hu]; simp only [K, shifted_flat, ← sum_mul, hu1, one_mul]

private lemma jensen_shift (H : AddSubgroup G) [Fintype H] (p : G → ℝ) :
    tvDist p (flat H p) ≤ (∑ h : H, tvDist p (shift p h)) / Fintype.card H := by
  let k : ℝ := Fintype.card H
  have hk : 0 < k := Nat.cast_pos.mpr Fintype.card_pos
  have hx (x : G) : |p x - flat H p x| ≤ (∑ h : H, |p x - shift p h x|)/k := by
    have he : p x - flat H p x = (∑ h : H, (p x - shift p h x))/k := by
      simp only [flat, sum_sub_distrib, sum_const, nsmul_eq_mul]; change _-_/k = (k*_ - _)/k
      field_simp
    rw [he, abs_div, abs_of_pos hk]; exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) hk.le
  simp only [tvDist_eq_sum_abs_sub_div_two, ← sum_div]; rw [sum_comm (s := (univ : Finset H))]
  exact (div_le_div_of_nonneg_right (sum_le_sum fun x _ ↦ hx x) (by norm_num)).trans_eq (by
    rw [← sum_div]; dsimp [k]; ring)

/-- **Average pairwise discrepancy and the sharp worst-shift comparison.** For a finite
abelian group and subgroup, let $d$ be TV from the coset average, $A$ the mean TV over a
single uniform shift, and $W$ the worst shift. The mean over two independent uniform messages
is exactly $A$; one has $d\le A\le W\le 2d$. The worst shift is attained by an allowed
message difference. The inequalities apply in particular to every normalized nonnegative key.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.10, p. 208, measures the worst pair of messages. The comparison with the coset
average and the uniform pair identity below are proved here. -/
theorem comparisons (H : AddSubgroup G) [Fintype H] (p : G → ℝ) :
    let k := (Fintype.card H : ℝ)
    let f := fun h : H ↦ tvDist p (shift p h)
    let d := tvDist p (flat H p)
    let A := (∑ h, f h)/k
    ∃ worst : H, (∀ a b : H, tvDist (shift p a) (shift p b) ≤ f worst) ∧
      ((∑ a : H, ∑ b : H, tvDist (shift p a) (shift p b))/k^2 = A) ∧
      d ≤ A ∧ A ≤ f worst ∧ f worst ≤ 2*d := by
  classical
  intro k f d A; have hk : 0 < k := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨w,_,hw⟩ := exists_max_image (univ : Finset H) f univ_nonempty
  refine ⟨w,fun a b ↦ (rel_tv p a b).le.trans (hw (b-a) (mem_univ _)), ?_, jensen_shift H p, ?_, ?_⟩
  · have he (a : H) : (∑ b : H, tvDist (shift p a) (shift p b)) = ∑ b, f b := by
      simp_rw [rel_tv]; exact sum_shift f a
    simp only [he,sum_const,nsmul_eq_mul]; change k * _ / k^2 = _/k; field_simp
  · apply (div_le_iff₀ hk).mpr
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm (f w)] using
      sum_le_sum (s := univ) (fun h hh ↦ hw h hh)
  · calc
      _ ≤ tvDist p (flat H p) + tvDist (flat H p) (shift p w) := tri ..
      _ = _ := by rw [tvDist_comm (flat H p),shifted_flat]; dsimp only [d]; ring

open scoped Classical in
/-- **Exact difference between the two averages.** For a finite abelian group, compare each
key atom with the other atoms in its coset. Averaging the absolute differences first gives
the mean shift TV; taking an absolute value only after summing the signed differences on each
coset gives TV from the flat law. Both numerators have the same divisor $2|H|$. This locates
the possible strict inequality in the triangle inequality, not in a change of normalization.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.10, p. 208, defines pairwise statistical secrecy for fixed messages. These coset-sum
identities are derived here for finite subgroup translations. -/
theorem coset_profiles (H : AddSubgroup G) [Fintype H] (p : G → ℝ) :
    let C := fun x : G ↦ univ.filter (fun y ↦ x - y ∈ H)
    let k := (Fintype.card H : ℝ)
    ((∑ h : H, tvDist p (shift p h))/k = (∑ x, ∑ y ∈ C x, |p x - p y|)/(2*k)) ∧
      tvDist p (flat H p) = (∑ x, |∑ y ∈ C x, (p x - p y)|)/(2*k) := by
  classical
  intro C k
  have hk : 0 < k := Nat.cast_pos.mpr Fintype.card_pos
  have reindex (x : G) (f : G → ℝ) : (∑ h : H, f (x-h)) = ∑ y ∈ C x, f y := by
    refine sum_bij' (s := (univ : Finset H)) (t := C x) (fun h _ ↦ x-(h : G))
      (fun y hy ↦ (⟨x - y,(mem_filter.mp hy).2⟩ : H)) ?_ ?_ ?_ ?_ ?_
    · intro h _; simp [C]
    · intro y _; exact mem_univ _
    · intro h _; ext1; simp
    · intro y _; simp
    · intros; rfl
  constructor
  · simp only [tvDist_eq_sum_abs_sub_div_two, ← sum_div,shift]; rw [sum_comm]
    have he x := reindex x (fun y ↦ |p x - p y|); simp_rw [he]; ring
  · have he x : p x - flat H p x = (∑ y ∈ C x, (p x - p y))/k := by
      rw [← reindex,flat,sum_sub_distrib,sum_const,nsmul_eq_mul]; change _-_/k = (k*_ - _)/k
      field_simp; rfl
    rw [tvDist_eq_sum_abs_sub_div_two]; simp_rw [he,abs_div,abs_of_pos hk]; rw [← sum_div]; ring

open scoped Classical in
/-- **Point masses and the lower comparison constant.** Take the normalized point mass at zero
on a nontrivial finite abelian group of order $N$ and allow the full message group. Its flat
law is uniform. The distance to that law is $1-1/N$, while every nonzero shift has distance
one. Across cyclic groups of growing order this shows why no constant less than one can bound
the flat-law distance by that constant times the worst shift for all finite groups.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.10, p. 208, gives the uniform binary pad as a zero-error example, not these extremal
point-mass calculations. -/
theorem point_mass [DecidableEq G] (a : G) (ha : a ≠ 0) :
    let p := fun x : G ↦ if x = 0 then (1 : ℝ) else 0
    tvDist p (flat (⊤ : AddSubgroup G) p) = 1 - (Fintype.card G : ℝ)⁻¹ ∧
      tvDist p (shift p a) = 1 := by
  intro p; let H : AddSubgroup G := ⊤
  have hp : ∑ x, p x = 1 := by simp [p]
  have hpos x : 0 ≤ p x := by dsimp [p]; split_ifs <;> norm_num
  have hcard : Fintype.card H = Fintype.card G := Fintype.card_congr AddSubgroup.topEquiv.toEquiv
  have he x : flat H p x = (Fintype.card G : ℝ)⁻¹ := by
    rw [(coset_mass H p hp hpos).2.2, hcard]; simp [H,hp]
  have hu : (Fintype.card G : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast
    (show 1 ≤ Fintype.card G from Fintype.card_pos))
  have hmin x : min (p x) (flat H p x) = if x = 0 then (Fintype.card G : ℝ)⁻¹ else 0 := by
    rw [he]; by_cases h : x = 0 <;> simp [p,h,min_eq_right hu]
  have hmin' x : min (p x) (shift p a x) = 0 := by
    by_cases h : x = 0
    · simp [shift,p,h,ha]
    · change min (p x) (p (x-a)) = 0
      rw [show p x = 0 by simp [p,h]]; exact min_eq_left (hpos _)
  have hc := sum_min_eq_one_sub_tvDist hp (coset_mass H p hp hpos).2.1
  have hs := sum_min_eq_one_sub_tvDist hp ((sum_shift p a).trans hp)
  change (∑ x, min (p x) (shift p a x)) = 1 - tvDist p (shift p a) at hs
  simp_rw [hmin] at hc; simp_rw [hmin'] at hs; simp only [sum_const_zero] at hs
  simp only [sum_ite_eq', mem_univ, ↓reduceIte] at hc; exact ⟨by linarith only [hc],by linarith⟩

end MathlibExt.InformationTheory.SubgroupTranslationDistance
