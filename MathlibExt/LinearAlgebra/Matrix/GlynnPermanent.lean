/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Glynn's sign formula for the permanent

Expand the product of signed column sums as a sum over functions from columns to rows. A
permutation has sign weight one. If a function misses a row, flipping that row's sign cancels
its contribution to the sum over all sign choices. Global negation leaves every weight
unchanged, so we can fix the first sign. Compute these coefficients over the integers before
mapping them into the entry ring; no cancellation of two in that ring is needed.
-/

@[expose] public section

open Finset

namespace Matrix
namespace Glynn

private def sign (b : Bool) : ℤ := if b then -1 else 1

private lemma sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> decide

private def weight {m : ℕ} (f : Fin m → Fin m) (b : Fin m → Bool) : ℤ :=
  (∏ i, sign (b i)) * ∏ j, sign (b (f j))

private lemma weight_neg {m : ℕ} (f : Fin m → Fin m) (b : Fin m → Bool) :
    weight f (fun i ↦ !(b i)) = weight f b := by
  simp only [weight, sign_not, Finset.prod_neg, card_univ, Fintype.card_fin]
  have h : (-1 : ℤ) ^ m * (-1 : ℤ) ^ m = 1 := by rw [← mul_pow]; simp
  linear_combination (∏ i, sign (b i)) * (∏ j, sign (b (f j))) * h

private def flip {m : ℕ} (k : Fin m) (b : Fin m → Bool) := fun i ↦ if i = k then !(b i) else b i

private lemma flip_inv {m : ℕ} (k : Fin m) : Function.Involutive (flip k) := by
  intro b
  funext i
  by_cases hi : i = k <;> simp [flip, hi]

private lemma vanish {m : ℕ} (f : Fin m → Fin m) (hf : ¬ Function.Bijective f) :
    ∑ b : Fin m → Bool, weight f b = 0 := by
  classical
  have hn : ¬ Function.Surjective f := fun h ↦ hf ⟨Finite.injective_iff_surjective.mpr h, h⟩
  obtain ⟨k, hk⟩ := not_forall.mp hn
  have hmiss (j : Fin m) : f j ≠ k := fun h ↦ hk ⟨j, h⟩
  have hw (b : Fin m → Bool) : weight f (flip k b) = -weight f b := by
    have hsign (i : Fin m) : sign (flip k b i) = (if i = k then (-1 : ℤ) else 1) * sign (b i) := by
      by_cases h : i = k <;> simp [flip, h, sign_not]
    simp only [weight, hsign, Finset.prod_mul_distrib, hmiss, ite_false, one_mul]
    rw [prod_eq_single_of_mem k (mem_univ k) (by intro i _ hi; simp [hi])]
    simp
  have he := Equiv.sum_comp (flip_inv k).toPerm (weight f)
  change (∑ b, weight f (flip k b)) = _ at he
  simp only [hw, Finset.sum_neg_distrib] at he
  omega

private lemma twice {n : ℕ} (f : Fin (n + 1) → Fin (n + 1)) :
    (∑ b, weight f b) = 2 * ∑ t : Fin n → Bool, weight f (Fin.cons false t) := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)
  rw [← e.sum_comp (weight f)]
  change (∑ b : Bool × (Fin n → Bool), weight f (Fin.cons b.1 b.2)) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  let neg := fun b : Fin n → Bool ↦ fun i ↦ !(b i)
  have inv : Function.Involutive neg := by intro b; funext i; simp [neg]
  have ht (b : Fin n → Bool) : weight f (Fin.cons true (neg b)) = weight f (Fin.cons false b) := by
    rw [← weight_neg f (Fin.cons false b)]
    congr 1; funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [neg]
  have he := Equiv.sum_comp inv.toPerm (fun b ↦ weight f (Fin.cons true b))
  change (∑ b, weight f (Fin.cons true (neg b))) = _ at he
  simp only [ht] at he
  rw [← he, two_mul]

private lemma character {n : ℕ} (f : Fin (n + 1) → Fin (n + 1)) :
    (∑ b : Fin n → Bool, weight f (Fin.cons false b)) =
      (if Function.Bijective f then (2 : ℤ) ^ n else 0) := by
  classical
  split_ifs with hf
  · have h (b : Fin (n + 1) → Bool) : weight f b = 1 := by
      have hp := (Equiv.ofBijective f hf).prod_comp (fun i ↦ sign (b i))
      change (∏ j, sign (b (f j))) = _ at hp
      rw [weight, hp, ← prod_mul_distrib]
      apply prod_eq_one
      intro i _
      cases hb : b i <;> norm_num [sign]
    simp [h]
  · have h := twice f
    rw [vanish f hf] at h
    omega

private lemma perm_sum {α R : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid R]
    (v : (α → α) → R) : (∑ f : α → α, if Function.Bijective f then v f else 0) =
      ∑ σ : Equiv.Perm α, v σ := by
  classical
  let e : Equiv.Perm α ≃ {f : α → α // Function.Bijective f} :=
    { toFun := fun σ ↦ ⟨σ, σ.bijective⟩
      invFun := fun f ↦ Equiv.ofBijective f.val f.2
      left_inv := fun _ ↦ Equiv.ext fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  exact (e.sum_comp fun f ↦ v f.val).symm

private def delta {n : ℕ} (b : Fin n → Bool) : Fin (n + 1) → ℤ :=
  fun i ↦ sign (Fin.cons (α := fun _ ↦ Bool) false b i)

end Glynn

open Glynn in
/-- **Glynn's sign formula for the permanent.**
For an $m\times m$ matrix $A$ of positive order, choose signs $\delta_i\in\{-1,1\}$ with
$\delta_1=1$. Then $2^{m-1}\operatorname{per}(A)$ is the sum of
$(\prod_i\delta_i)\prod_j(\sum_i\delta_i A_{ij})$ over the $2^{m-1}$ choices. In Lean,
$m=n+1$ and the $n$ remaining signs are indexed by Boolean labels. Labels are counted even
when $1=-1$ in the entry ring.

Source: stated in P. Clifford and R. Clifford, *The Classical Complexity of Boson Sampling*,
Proceedings of the Twenty-Ninth Annual ACM-SIAM Symposium on Discrete Algorithms (2018),
146–155 (https://doi.org/10.1137/1.9781611975031.10), read in arXiv:1706.01260v1,
Eq. (1), p. 4 (https://arxiv.org/pdf/1706.01260v1#page=4), attributing the formula for complex
matrices to D. G. Glynn (2010); Glynn's paper was not read. The division-free identity for an
arbitrary commutative ring is proved here. -/
theorem permanent_glynn_sign_formula {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (2 : R) ^ n * A.permanent = ∑ b : Fin n → Bool,
      let δ : Fin (n + 1) → R := Fin.cons 1 (fun i ↦ if b i then -1 else 1)
      (∏ i, δ i) * ∏ j, ∑ i, δ i * A i j := by
  classical
  let row (b : Fin n → Bool) (i : Fin (n + 1)) : R := (delta b i : R)
  have hx (b : Fin n → Bool) : Fin.cons (1 : R) (fun i ↦ if b i then -1 else 1) = row b := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [row, delta, sign]
    · cases h : b j <;> simp [row, delta, sign, h]
  let v (f : Fin (n + 1) → Fin (n + 1)) := ∏ j, A (f j) j
  have hex (b : Fin n → Bool) : (∏ i, row b i) * (∏ j, ∑ i, row b i * A i j) =
      ∑ f : Fin (n + 1) → Fin (n + 1), ((weight f (Fin.cons false b) : ℤ) : R) * v f := by
    rw [Fintype.prod_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro f _
    simp only [v, weight, Int.cast_mul, Int.cast_prod, prod_mul_distrib, row, delta]
    rw [mul_assoc]
  simp only [hx, hex]
  rw [sum_comm]
  have hterm (f : Fin (n + 1) → Fin (n + 1)) :
      (∑ b : Fin n → Bool, ((weight f (Fin.cons false b) : ℤ) : R) * v f) =
        (2 : R) ^ n * (if Function.Bijective f then v f else 0) := by
    rw [← Finset.sum_mul, ← Int.cast_sum, character]
    split_ifs <;> simp
  simp only [hterm, ← Finset.mul_sum, perm_sum]
  rfl

end Matrix
