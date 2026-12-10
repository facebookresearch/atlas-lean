/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Tactic.Ring

/-!
# Counting subspaces over a finite field

Count ordered independent $k$-tuples in two ways: directly in the ambient space and by
first choosing their span. The number of tuples with any given span is the number of
ordered bases of a $k$-dimensional space.
-/

open Module MathlibExt

namespace Submodule

private abbrev frameProduct (q n k : ℕ) : ℕ := ∏ i : Fin k, (q ^ n - q ^ i.val)

-- Factor out the powers of q and reverse the remaining factors to get a Pochhammer product.
private lemma frameProduct_mul_qPochFin {q : ℕ} (hq : 1 < q) (r k : ℕ) :
    (frameProduct q (r + k) k : ℤ) * qPochFin (q : ℤ) r =
      (∏ i : Fin k, -(q : ℤ) ^ i.val) * qPochFin (q : ℤ) (r + k) := by
  have factor (i : Fin k) : ((q ^ (r + k) - q ^ i.val : ℕ) : ℤ) =
      -(q : ℤ) ^ i.val * (1 - (q : ℤ) ^ (r + i.rev.val + 1)) := by
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) (by omega : i.val ≤ r + k)),
      Nat.cast_pow, Nat.cast_pow]
    have hi : i.val + (r + i.rev.val + 1) = r + k := by rw [Fin.val_rev]; omega
    rw [← hi, pow_add]
    ring
  rw [frameProduct, Nat.cast_prod]
  simp_rw [factor]
  rw [Finset.prod_mul_distrib, mul_assoc]
  congr 1
  have rev := Equiv.prod_comp Fin.revPerm (fun i : Fin k ↦ 1 - (q : ℤ) ^ (r + i.val + 1))
  simp only [Fin.revPerm_apply] at rev
  rw [rev, Fin.prod_univ_eq_prod_range (fun i ↦ 1 - (q : ℤ) ^ (r + i + 1))]
  simp only [qPochFin, Finset.prod_range_add]
  exact mul_comm ..

private lemma natCast_gaussBinom_int (q n k : ℕ) :
    ((gaussBinom q n k : ℕ) : ℤ) = gaussBinom (q : ℤ) n k := by
  induction n generalizing k <;> cases k <;> simp_all [gaussBinom_succ_succ]

private lemma frameProduct_eq_gaussBinom_mul {q n k : ℕ} (hq : 1 < q) (hk : k ≤ n) :
    frameProduct q n k = gaussBinom q n k * frameProduct q k k := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + k := ⟨n - k, (Nat.sub_add_cancel hk).symm⟩
  have hdiag := frameProduct_mul_qPochFin hq 0 k
  simp only [zero_add, qPochFin_zero, mul_one] at hdiag
  have hG := gaussBinom_mul_qPochFin_mul_qPochFin (q : ℤ) (r + k) k (by omega)
  rw [Nat.add_sub_cancel_right] at hG
  have hQ : 1 < (q : ℤ) := by exact_mod_cast hq
  have hP : qPochFin (q : ℤ) r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    sub_ne_zero_of_ne (one_lt_pow₀ hQ (Nat.succ_ne_zero i)).ne
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_mul, natCast_gaussBinom_int]
  apply mul_right_cancel₀ hP
  rw [frameProduct_mul_qPochFin hq, hdiag, ← hG]
  ring

private lemma card_submodule_mul_frameProduct (K V : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Finite V] {k : ℕ} (hk : k ≤ finrank K V) :
    Nat.card {W : Submodule K V // finrank K W = k} * frameProduct (Fintype.card K) k k =
      frameProduct (Fintype.card K) (finrank K V) k := by
  classical
  let Frame := {v : Fin k → V // LinearIndependent K v}
  let S (v : Frame) := span K (Set.range v.1)
  have dim (v : Frame) : finrank K (S v) = k := by simp [S, finrank_span_eq_card v.2]
  let : Fintype _ := Fintype.ofFinite {W : Submodule K V // finrank K W = k}
  have fiber (W : {W : Submodule K V // finrank K W = k}) :
      Nat.card {v : Frame // S v = W.val} = frameProduct (Fintype.card K) k k := by
    -- Restrict a frame spanning W to W itself; conversely include its vectors in V.
    let e : {v : Frame // S v = W.val} ≃ {w : Fin k → W.val // LinearIndependent K w} := {
      toFun := fun ⟨v, hv⟩ ↦ ⟨_, v.2.codRestrict W.val fun i ↦
        hv ▸ (subset_span (Set.mem_range_self i) : v.1 i ∈ S v)⟩
      invFun := fun ⟨w, hw⟩ ↦ by
        let v : Frame := ⟨W.val.subtype ∘ w, hw.map' _ W.val.ker_subtype⟩
        refine ⟨v, eq_of_le_of_finrank_eq ?_ ((dim v).trans W.property.symm)⟩
        exact span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (w i).property)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, card_linearIndependent (K := K) (V := W.val) W.property.ge,
      W.property]
  have count := Nat.card_congr (Equiv.sigmaSubtypeFiberEquiv S (fun W ↦ finrank K W = k) dim)
  rw [Nat.card_sigma, Finset.sum_const_nat (fun W _ ↦ fiber W), Finset.card_univ,
    Fintype.card_eq_nat_card] at count
  exact count.trans (card_linearIndependent hk)

/-- **Counting subspaces over a finite field.** Let $V$ be an $n$-dimensional vector space
over a field with $q$ elements. For every nonnegative integer $k$, the number of
$k$-dimensional subspaces of $V$ is the Gaussian binomial coefficient $\binom{n}{k}_q$.

Stanley states the formula for the coordinate space $\mathbb{F}_q^n$. Choosing a basis of $V$
gives a dimension-preserving bijection between its subspaces and those of $\mathbb{F}_q^n$.
For $k>n$, both sides are zero.

Richard P. Stanley, [*Enumerative Combinatorics*, vol. 1](https://math.mit.edu/~rstan/ec/ec1.pdf),
2nd ed., Proposition 1.7.2, p. 64. -/
public theorem card_submodule_finrank_eq_gaussBinom (K V : Type*) [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (k : ℕ) :
    Nat.card {W : Submodule K V // finrank K W = k} = gaussBinom (Nat.card K) (finrank K V) k := by
  by_cases hk : k ≤ finrank K V
  · let : Fintype _ := Fintype.ofFinite K
    have : Finite V := Module.finite_of_finite K
    have hq : 1 < Fintype.card K := Fintype.one_lt_card
    rw [Nat.card_eq_fintype_card (α := K)]
    apply Nat.eq_of_mul_eq_mul_right (m := frameProduct (Fintype.card K) k k)
    · exact Finset.prod_pos fun i _ ↦ Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hq i.isLt)
    · exact (card_submodule_mul_frameProduct K V hk).trans (frameProduct_eq_gaussBinom_mul hq hk)
  · have : IsEmpty {W : Submodule K V // finrank K W = k} :=
      ⟨fun W ↦ hk (W.property ▸ W.val.finrank_le)⟩
    rw [Nat.card_of_isEmpty, gaussBinom_eq_zero_of_lt _ _ _ (not_le.mp hk)]

end Submodule
