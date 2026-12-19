/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovMixing
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

open scoped BigOperators
open MathlibExt.Probability.MarkovMixing

namespace InformationTheory.VariationInformation

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

private noncomputable def discrepancy (P : X → Y → ℝ) (x : X) (y : Y) : ℝ :=
  P x y - (∑ j, P x j) * ∑ i, P i y

private noncomputable def info (P : X → Y → ℝ) : ℝ :=
  tvDist (fun t : X × Y => P t.1 t.2)
    (fun t : X × Y => (∑ j, P t.1 j) * ∑ i, P i t.2)

private noncomputable def pass (P : X → Y → ℝ) (K : Y → Z → ℝ) (x : X) (z : Z) : ℝ :=
  ∑ y, P x y * K y z

private lemma info_formula (P : X → Y → ℝ) :
    info P = (∑ x, ∑ y, |discrepancy P x y|) / 2 := by
  simp only [info, tvDist_eq_sum_abs_sub_div_two, Fintype.sum_prod_type, discrepancy]

private lemma twice_info (P : X → Y → ℝ) :
    2 * info P = ∑ x, ∑ y, |discrepancy P x y| := by
  rw [info_formula]
  ring

private lemma double_sum_zero {u : X → Y → ℝ} (hu : ∀ x y, 0 ≤ u x y) :
    (∑ x, ∑ y, u x y) = 0 ↔ ∀ x y, u x y = 0 := by
  constructor
  · intro h x y
    have hx := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg fun j _ => hu i j)).mp h
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hu x j)).mp
      (hx x (Finset.mem_univ x)) y (Finset.mem_univ y)
  · intro h
    simp [h]

private theorem info_eq_zero_iff (P : X → Y → ℝ) :
    info P = 0 ↔ ∀ x y, P x y = (∑ j, P x j) * ∑ i, P i y := by
  constructor
  · intro h x y
    have hs : (∑ x, ∑ y, |discrepancy P x y|) = 0 := by
      rw [← twice_info, h, mul_zero]
    have hd := (double_sum_zero (fun i j => abs_nonneg (discrepancy P i j))).mp hs x y
    exact sub_eq_zero.mp (abs_eq_zero.mp hd)
  · intro h
    have hd (x : X) (y : Y) : discrepancy P x y = 0 :=
      sub_eq_zero.mpr (h x y)
    simp [info_formula, hd]

omit [Fintype X] in
private lemma pass_row (P : X → Y → ℝ) (K : Y → Z → ℝ)
    (hrow : ∀ y, ∑ z, K y z = 1) (x : X) :
    ∑ z, pass P K x z = ∑ y, P x y := by
  unfold pass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.mul_sum, hrow, mul_one]

omit [Fintype Z] in
private lemma pass_col (P : X → Y → ℝ) (K : Y → Z → ℝ) (z : Z) :
    ∑ x, pass P K x z = ∑ y, (∑ x, P x y) * K y z := by
  unfold pass
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul ..).symm

private lemma discrepancy_pass (P : X → Y → ℝ) (K : Y → Z → ℝ)
    (hrow : ∀ y, ∑ z, K y z = 1) (x : X) (z : Z) :
    discrepancy (pass P K) x z = ∑ y, discrepancy P x y * K y z := by
  unfold discrepancy
  rw [pass_row P K hrow x, pass_col P K z]
  unfold pass
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

-- Equality in the triangle inequality for a finite real sum, including
-- empty supports, zeros, and a vanishing signed sum.
private lemma abs_sum_eq_iff {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    |∑ i, v i| = ∑ i, |v i| ↔ (∀ i, 0 ≤ v i) ∨ (∀ i, v i ≤ 0) := by
  constructor
  · intro h
    by_cases hs : 0 ≤ ∑ i, v i
    · left
      rw [abs_of_nonneg hs] at h
      have hz : (∑ i, (|v i| - v i)) = 0 := by
        rw [Finset.sum_sub_distrib, ← h, sub_self]
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => sub_nonneg.mpr (le_abs_self (v j)))).mp hz i (Finset.mem_univ i)
      linarith [abs_nonneg (v i)]
    · right
      rw [abs_of_nonpos (le_of_lt (lt_of_not_ge hs))] at h
      have hz : (∑ i, (|v i| + v i)) = 0 := by
        rw [Finset.sum_add_distrib, ← h]
        ring
      have hn (j : ι) : 0 ≤ |v j| + v j := by
        linarith [neg_le_abs (v j)]
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => hn j)).mp hz i (Finset.mem_univ i)
      linarith [abs_nonneg (v i)]
  · rintro (h | h)
    · rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => h i)]
      exact Finset.sum_congr rfl fun i _ => (abs_of_nonneg (h i)).symm
    · rw [abs_of_nonpos (Finset.sum_nonpos fun i _ => h i), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => (abs_of_nonpos (h i)).symm

private lemma weighted_sign {ι : Type*} (v k : ι → ℝ) (hk : ∀ i, 0 ≤ k i) :
    ((∀ i, 0 ≤ v i * k i) ∨ (∀ i, v i * k i ≤ 0)) ↔
      ((∀ i, 0 < k i → 0 ≤ v i) ∨ (∀ i, 0 < k i → v i ≤ 0)) := by
  constructor
  · rintro (h | h)
    · left
      intro i hi
      by_contra! hv
      exact (not_lt_of_ge (h i)) (mul_neg_of_neg_of_pos hv hi)
    · right
      intro i hi
      by_contra! hv
      exact (not_lt_of_ge (h i)) (mul_pos hv hi)
  · rintro (h | h)
    · left
      intro i
      rcases eq_or_lt_of_le (hk i) with hz | hi
      · simp [← hz]
      · exact mul_nonneg (h i hi) hi.le
    · right
      intro i
      rcases eq_or_lt_of_le (hk i) with hz | hi
      · simp [← hz]
      · exact mul_nonpos_of_nonpos_of_nonneg (h i hi) hi.le

private theorem info_pass_eq_iff (P : X → Y → ℝ) (K : Y → Z → ℝ)
    (hk : ∀ y z, 0 ≤ K y z) (hrow : ∀ y, ∑ z, K y z = 1) :
    info (pass P K) = info P ↔ ∀ x z,
      (∀ y, 0 < K y z → 0 ≤ discrepancy P x y) ∨
      (∀ y, 0 < K y z → discrepancy P x y ≤ 0) := by
  classical
  let A (x : X) (z : Z) := ∑ y, |discrepancy P x y * K y z|
  let B (x : X) (z : Z) := |∑ y, discrepancy P x y * K y z|
  have hn (x : X) (z : Z) : 0 ≤ A x z - B x z :=
    sub_nonneg.mpr (Finset.abs_sum_le_sum_abs _ _)
  have hA : (∑ x, ∑ z, A x z) = 2 * info P := by
    rw [twice_info]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [A]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    calc
      _ = ∑ z, |discrepancy P x y| * K y z :=
        Finset.sum_congr rfl fun z _ => by rw [abs_mul, abs_of_nonneg (hk y z)]
      _ = _ := by rw [← Finset.mul_sum, hrow, mul_one]
  have hB : (∑ x, ∑ z, B x z) = 2 * info (pass P K) := by
    rw [twice_info]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ =>
      congrArg abs (discrepancy_pass P K hrow x z).symm
  have hgap : (∑ x, ∑ z, (A x z - B x z)) =
      2 * info P - 2 * info (pass P K) := by
    simp_rw [Finset.sum_sub_distrib]
    rw [hA, hB]
  have hlocal (x : X) (z : Z) : A x z - B x z = 0 ↔
      (∀ y, 0 < K y z → 0 ≤ discrepancy P x y) ∨
      (∀ y, 0 < K y z → discrepancy P x y ≤ 0) := by
    rw [sub_eq_zero, eq_comm]
    exact (abs_sum_eq_iff (fun y => discrepancy P x y * K y z)).trans
      (weighted_sign (discrepancy P x) (fun y => K y z) (fun y => hk y z))
  constructor
  · intro heq
    have hz : (∑ x, ∑ z, (A x z - B x z)) = 0 := by
      rw [hgap, heq, sub_self]
    exact fun x z => (hlocal x z).mp ((double_sum_zero hn).mp hz x z)
  · intro h
    have hz := (double_sum_zero hn).mpr (fun x z => (hlocal x z).mpr (h x z))
    linarith [hgap]

private def ReverseMarkov (P : X → Y → ℝ) (K : Y → Z → ℝ) : Prop :=
  ∀ x y z, (P x y * K y z) * (∑ i, pass P K i z) =
    pass P K x z * ((∑ i, P i y) * K y z)

private noncomputable def exampleLaw (x : Bool) (y : Fin 3) : ℝ :=
  (if x then (if y = 0 then 1 else if y = 1 then 2 else 7)
        else (if y = 0 then 5 else if y = 1 then 4 else 1)) / 20

private def mergeColumns (y : Fin 3) (z : Bool) : ℝ :=
  if y = 2 then (if z then 1 else 0) else (if z then 0 else 1)

private theorem exists_preserved_without_reverse :
    ∃ (P : Bool → Fin 3 → ℝ) (K : Fin 3 → Bool → ℝ),
      (∀ x y, 0 < P x y) ∧ (∑ x, ∑ y, P x y) = 1 ∧
      (∀ y z, 0 ≤ K y z) ∧ (∀ y, ∑ z, K y z = 1) ∧
      info P = 3/10 ∧ info (pass P K) = info P ∧ ¬ ReverseMarkov P K := by
  refine ⟨exampleLaw, mergeColumns, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    cases x <;> fin_cases y <;> norm_num [exampleLaw]
  · norm_num [Fintype.sum_bool, Fin.sum_univ_three, exampleLaw]
  · intro y z
    fin_cases y <;> cases z <;> norm_num [mergeColumns]
  · intro y
    fin_cases y <;> norm_num [Fintype.sum_bool, mergeColumns]
  · norm_num [info_formula, discrepancy, Fintype.sum_bool, Fin.sum_univ_three,
      exampleLaw]
  · norm_num [info_formula, discrepancy, pass, Fintype.sum_bool,
      Fin.sum_univ_three, exampleLaw, mergeColumns]
  · intro h
    have bad := h false 0 false
    norm_num [pass, Fintype.sum_bool, Fin.sum_univ_three, exampleLaw, mergeColumns] at bad

/-- **TV-information vanishes exactly at factorization.**
For a finite real table $P$ on $X\times Y$, its TV-information is half the $\ell^1$ distance
between $P$ and the product of its row sums and column sums. It is zero exactly when every
entry $P(x,y)$ equals the product of the $x$-th row sum and the $y$-th column sum; for a joint
probability table this is independence.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.40(c), p. 182, asks for a divergence detecting
independence for which equality in processing need not imply a reverse Markov chain.
This vanishing criterion for the total-variation choice is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem variation_information_eq_zero_iff (P : X → Y → ℝ) :
    (∑ x, ∑ y, |P x y - (∑ j, P x j) * ∑ i, P i y|) / 2 = 0 ↔
      ∀ x y, P x y = (∑ j, P x j) * ∑ i, P i y := by
  have a := info_eq_zero_iff P
  rw [info_formula] at a
  exact a

/-- **TV-information survives processing exactly when the contributing signs do not cancel.**
Let $P$ be a finite real table on $X\times Y$ and $K$ a channel from $Y$ to $Z$ with
nonnegative entries and row sums one, deterministic or not; $Q(x,z)=\sum_y P(x,y)K(y,z)$ is the
processed table. Write $d(x,y)$ for $P(x,y)$ minus the product of its row and column sums. The
TV-information of $Q$ equals that of $P$ exactly when, separately for each pair $(x,z)$, the
differences $d(x,y)$ over the inputs $y$ with $K(y,z)>0$ are all nonnegative or all
nonpositive; inputs with $K(y,z)=0$ impose nothing.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.40(c), p. 182, asks for a divergence detecting
independence for which equality in processing need not imply a reverse Markov chain.
The finite total-variation sign criterion is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem variation_information_preserved_iff (P : X → Y → ℝ) (K : Y → Z → ℝ)
    (hk : ∀ y z, 0 ≤ K y z) (hr : ∀ y, ∑ z, K y z = 1) :
    let d := fun x y => P x y - (∑ j, P x j) * ∑ i, P i y
    let Q := fun x z => ∑ y, P x y * K y z
    (∑ x, ∑ z, |Q x z - (∑ j, Q x j) * ∑ i, Q i z|) / 2 = (∑ x, ∑ y, |d x y|) / 2 ↔
      ∀ x z, (∀ y, 0 < K y z → 0 ≤ d x y) ∨ (∀ y, 0 < K y z → d x y ≤ 0) := by
  intro d Q
  have b := info_pass_eq_iff P K hk hr
  rw [info_formula, info_formula] at b
  exact b

/-- **A positive table keeps TV-information $3/10$ without a reverse Markov chain.**
There are a strictly positive two-by-three probability table $p$ (entries summing to one) and a
channel $k$ from the three values of the second variable to two values, with nonnegative
entries and row sums one, such that $p$ and the processed table $q(x,z)=\sum_y p(x,y)k(y,z)$
both have TV-information $3/10$, while the reverse Markov identity
$p(x,y)\,k(y,z)\sum_i q(i,z)=q(x,z)\,(\sum_i p(i,y))\,k(y,z)$ fails for some $x,y,z$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.40(c), p. 182, asks for a divergence detecting
independence for which equality in processing need not imply a reverse Markov chain.
The positive table, its value and the failure of the identity are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem exists_variation_information_preserved_without_reverse_markov :
    ∃ (p : Bool → Fin 3 → ℝ) (k : Fin 3 → Bool → ℝ),
      (∀ x y, 0 < p x y) ∧ (∑ x, ∑ y, p x y) = 1 ∧
      (∀ y z, 0 ≤ k y z) ∧ (∀ y, ∑ z, k y z = 1) ∧
      let q := fun x z => ∑ y, p x y * k y z
      (∑ x, ∑ y, |p x y - (∑ j, p x j) * ∑ i, p i y|) / 2 = 3/10 ∧
        (∑ x, ∑ z, |q x z - (∑ j, q x j) * ∑ i, q i z|) / 2 = 3/10 ∧
        ¬ ∀ x y z, p x y * k y z * (∑ i, q i z) = q x z * ((∑ i, p i y) * k y z) := by
  obtain ⟨p,k,pp,pn,kp,kn,v,w,ne⟩ := exists_preserved_without_reverse
  have u := w.trans v
  rw [info_formula] at v u
  exact ⟨p,k,pp,pn,kp,kn,v,u,ne⟩

/-- **TV-information survives processing exactly when the contributing signs do not cancel.**
For a finite real table $P$ on $X\times Y$, TV-information is half the $\ell^1$ distance between
$P$ and the product of its row and column sums; it is zero exactly when $P$ equals that product
(independence, for a probability table). Let a channel $K$ with nonnegative entries and row
sums one, deterministic or not, process the second variable. The TV-information stays unchanged
exactly when, separately for each first input $x$ and processed output $z$, the
joint-minus-product differences at the inputs $y$ with $K(y,z)>0$ are all nonnegative or all
nonpositive. Some strictly positive two-by-three probability table and some such channel keep
TV-information $3/10$ while the reverse Markov identity fails.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.40(c), p. 182, asks for a divergence detecting
independence for which equality in processing need not imply a reverse Markov chain.
The finite total-variation sign criterion, the positive table and its value are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem variation_information_equality (P : X → Y → ℝ) (K : Y → Z → ℝ)
    (hk : ∀ y z, 0 ≤ K y z) (hr : ∀ y, ∑ z, K y z = 1) :
    let d := fun x y => P x y - (∑ j, P x j) * ∑ i, P i y
    let Q := fun x z => ∑ y, P x y * K y z
    let T := (∑ x, ∑ y, |d x y|) / 2
    let U := (∑ x, ∑ z, |Q x z - (∑ j, Q x j) * ∑ i, Q i z|) / 2
    (T = 0 ↔ ∀ x y, P x y = (∑ j, P x j) * ∑ i, P i y) ∧
      (U = T ↔ ∀ x z, (∀ y, 0 < K y z → 0 ≤ d x y) ∨ (∀ y, 0 < K y z → d x y ≤ 0)) ∧
      ∃ (p : Bool → Fin 3 → ℝ) (k : Fin 3 → Bool → ℝ),
        (∀ x y, 0 < p x y) ∧ (∑ x, ∑ y, p x y) = 1 ∧
        (∀ y z, 0 ≤ k y z) ∧ (∀ y, ∑ z, k y z = 1) ∧
        let q := fun x z => ∑ y, p x y * k y z
        (∑ x, ∑ y, |p x y - (∑ j, p x j) * ∑ i, p i y|) / 2 = 3/10 ∧
          (∑ x, ∑ z, |q x z - (∑ j, q x j) * ∑ i, q i z|) / 2 = 3/10 ∧
          ¬ ∀ x y z, p x y * k y z * (∑ i, q i z) = q x z * ((∑ i, p i y) * k y z) :=
  ⟨variation_information_eq_zero_iff P, variation_information_preserved_iff P K hk hr,
    exists_variation_information_preserved_without_reverse_markov⟩

end InformationTheory.VariationInformation
