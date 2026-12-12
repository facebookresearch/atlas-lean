/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.OSSS
public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import MathlibExt.Analysis.Fourier.BooleanCubeSpectral
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expected query count and total influence

For an adaptive binary decision tree computing a monotone Boolean function, the expected
number of distinct coordinates examined under a uniform input is at least the square of
the total influence. Repeated queries need not be ruled out.
-/

public section

open BooleanCube Finset
open scoped BigOperators

namespace StatMech.OSSS.DecisionTree

variable {n : ℕ} (T : DecisionTree (Fin n))

-- Proved here: flipping an unread bit preserves not only the output but also the query set.
private lemma flip_unread (x : BoolCube n) (i : Fin n) (hi : i ∉ T.queried x) :
    T.queried (flipCoord x i) = T.queried x ∧ T.eval (flipCoord x i) = T.eval x := by
  induction T with
  | leaf b => exact ⟨rfl, rfl⟩
  | node j a b ha hb =>
    have hij : j ≠ i := fun e => hi (e ▸ mem_insert_self ..)
    have hx := flipCoord_apply_of_ne x hij
    cases he : x j <;>
      simp only [queried, eval, hx, he, Bool.false_eq_true, ite_false, ite_true, mem_insert,
        not_or] at hi ⊢
    · exact ⟨congrArg (insert j) (hb hi.2).1, (hb hi.2).2⟩
    · exact ⟨congrArg (insert j) (ha hi.2).1, (ha hi.2).2⟩

private noncomputable def readSign (x : BoolCube n) (i : Fin n) : ℝ :=
  if i ∈ T.queried x then cubeVal (x i) else 0

-- Proved here by pairing inputs that differ only at the unread bit.
private lemma expect_mul_readSign (i : Fin n) (g : BoolCube n → ℝ)
    (hg : ∀ x, i ∉ T.queried x → g (flipCoord x i) = g x) :
    (𝔼 x, g x * readSign T x i) = 𝔼 x, g x * cubeVal (x i) := by
  let d (x : BoolCube n) := g x * cubeVal (x i) - g x * readSign T x i
  have hneg (x : BoolCube n) : d (flipCoord x i) = -d x := by
    by_cases h : i ∈ T.queried x
    · have h' : i ∈ T.queried (flipCoord x i) := by
        by_contra hn
        have hh := (flip_unread T (flipCoord x i) i hn).1
        rw [flipCoord_flipCoord] at hh
        exact hn (hh ▸ h)
      simp [d, readSign, h, h']
    · simp [d, readSign, (flip_unread T x i h).1, h, hg x h]
  have he := expect_comp_flipCoord d i
  simp only [hneg, expect_neg_distrib] at he
  have hz : (𝔼 x, d x) = 0 := by linarith
  exact (sub_eq_zero.mp (by simpa only [d, expect_sub_distrib] using hz)).symm

private lemma coord_orthogonal {i j : Fin n} (h : i ≠ j) :
    (𝔼 x : BoolCube n, cubeVal (x i) * cubeVal (x j)) = 0 := by
  have he := expect_comp_flipCoord (fun x : BoolCube n => cubeVal (x i) * cubeVal (x j)) j
  simp only [flipCoord_apply_of_ne _ h, flipCoord_apply_self, cubeVal_not, mul_neg,
    expect_neg_distrib] at he
  linarith

private lemma expect_readSign_cross {i j : Fin n} (hne : i ≠ j) :
    (𝔼 x, readSign T x i * readSign T x j) = 0 := by
  rw [expect_mul_readSign T j _ (fun x hx => by
    simp [readSign, (flip_unread T x j hx).1, flipCoord_apply_of_ne x hne])]
  simp_rw [mul_comm (readSign T _ i)]
  rw [expect_mul_readSign T i _ (fun x _ => by rw [flipCoord_apply_of_ne x hne.symm])]
  exact coord_orthogonal hne.symm

/-- **Second moment of the examined signs.** For a deterministic adaptive tree $T$ on uniform
independent bits, the square of the sum of the distinct examined signs has expectation equal
to the expected number of distinct examined coordinates. No monotonicity is required.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §9.3, p. 175, the second-moment identity in the proof
of Lemma 9.3.4, proved here for the set of queried coordinates. -/
theorem expect_sq_sum_queried_sign :
    (𝔼 x : BoolCube n, (∑ i ∈ T.queried x, cubeVal (x i)) ^ 2) =
      𝔼 x : BoolCube n, ((T.queried x).card : ℝ) := by
  have hsum (x : BoolCube n) : ∑ i, readSign T x i = ∑ i ∈ T.queried x, cubeVal (x i) := by
    simp [readSign, sum_ite_mem]
  have hd (x : BoolCube n) (i : Fin n) : readSign T x i * readSign T x i =
      if i ∈ T.queried x then 1 else 0 := by
    by_cases h : i ∈ T.queried x <;> cases e : x i <;> simp [readSign, h, e]
  simp_rw [← hsum, sq, sum_mul, mul_sum, expect_sum_comm]
  calc
    _ = ∑ i : Fin n, 𝔼 x, readSign T x i * readSign T x i := by
      apply sum_congr rfl
      intro i _
      exact sum_eq_single i (fun j _ hj => expect_readSign_cross T hj.symm) (by simp)
    _ = _ := by
      simp_rw [hd, ← expect_sum_comm, sum_boole, filter_mem_eq_inter, univ_inter]

/-- **Expected number of queries bounds squared total influence.** Suppose the Boolean
function computed by a decision tree $T$ is monotone in its input bits. With uniform input,
$\big(\sum_i I_i(f)\big)^2$ is at most the expected number of distinct coordinates $T$
examines, where $f$ is the output encoded by signs $\pm1$ and each influence is the
probability that flipping its bit changes the sign.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §9.3, Lemma 9.3.4, pp. 174–175, deterministic decision
trees on independent fair bits.
The lemma counts variables examined on a uniform input. Here this is proved for the set of
distinct queried coordinates even in trees which can query a coordinate repeatedly. -/
theorem sq_boolTotalInfluence_le_expect_card_queried (hm : Monotone T.eval) :
    boolTotalInfluence (fun x => cubeVal (T.eval x)) ^ 2 ≤
      𝔼 x : BoolCube n, ((T.queried x).card : ℝ) := by
  let f (x : BoolCube n) := cubeVal (T.eval x)
  have hsign (x) : f x = 1 ∨ f x = -1 := by cases e : T.eval x <;> simp [f, e]
  have hmono : Monotone f := by
    intro x y h
    have hval : Monotone cubeVal := by
      intro a b hab
      cases a <;> cases b <;> norm_num [cubeVal]
      exact absurd hab (by decide)
    exact hval (hm h)
  have hcorr : boolTotalInfluence f = 𝔼 x, f x * ∑ i ∈ T.queried x, cubeVal (x i) := by
    unfold boolTotalInfluence
    simp_rw [boolInfluence_eq_boolFourierCoeff_of_monotone hsign hmono, boolFourierCoeff_eq_expect,
      cubeChi_singleton]
    have h (i : Fin n) := expect_mul_readSign T i f (fun x hx => congrArg cubeVal
      (flip_unread T x i hx).2)
    simp_rw [← h, ← expect_sum_comm, ← mul_sum]
    simp [readSign, sum_ite_mem]
  have hsq (x) : f x ^ 2 = 1 := by rcases hsign x with h | h <;> simp [h]
  change boolTotalInfluence f ^ 2 ≤ _
  rw [hcorr, ← expect_sq_sum_queried_sign T]
  simpa only [hsq, Fintype.expect_const, one_mul] using
    expect_mul_sq_le_sq_mul_sq univ f (fun x => ∑ i ∈ T.queried x, cubeVal (x i))

end StatMech.OSSS.DecisionTree
