/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import MathlibExt.Analysis.InnerProductSpace.EckartYoung
import MathlibExt.LinearAlgebra.Matrix.RankAddGeneral
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Singular values of a Schur product with a contraction

The decreasing diagonal entries of a positive semidefinite matrix control the singular
values of its entrywise product with a contraction in the Euclidean operator norm.
-/

open Finset WithLp MathlibExt.Analysis.InnerProductSpace.EckartYoungWanted
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ComplexConjugate

namespace Matrix.SchurContraction

private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

private noncomputable def wrap (X : M n) : Matrix (Fin n × Fin n) (Fin n) ℂ :=
  of fun p i ↦ if p.2 = i then X p.1 i else 0

private noncomputable def amp (A : M n) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  of fun p q ↦ if p.1 = q.1 then A p.2 q.2 else 0

private lemma amp_wrap (A X : M n) (p : Fin n × Fin n) (j : Fin n) :
    (amp A * wrap X) p j = A p.2 j * X p.1 j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp [amp, wrap, ite_mul, mul_ite]

private lemma compress (A X : M n) : (wrap X)ᴴ * amp A * wrap X = (Xᴴ * X).hadamard A := by
  rw [Matrix.mul_assoc]; ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, hadamard_apply, Matrix.mul_apply, sum_mul]
  apply sum_congr rfl; intro k _; simp only [amp_wrap]; rw [sum_eq_single i]
  · simp [conjTranspose_apply, wrap]; ring
  · intro l _ h; simp [conjTranspose_apply, wrap, h]
  · simp

private lemma gram (X : M n) : (wrap X)ᴴ * wrap X = diagonal (fun i ↦ (Xᴴ * X) i i) := by
  ext i j; rw [Matrix.mul_apply, Fintype.sum_prod_type]; by_cases h : i = j
  · subst j; simp [wrap, conjTranspose_apply, Matrix.mul_apply, mul_ite]
  · simp [wrap, conjTranspose_apply, mul_ite, h, Ne.symm h]

private lemma amp_norm (A : M n) (ha : ‖A‖ ≤ 1) : ‖amp A‖ ≤ 1 := by
  rw [← l2_opNorm_toEuclideanCLM]; apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply sum_le_sum; intro k _
  -- The amplification acts by A on every fixed first-coordinate slice.
  let y : EuclideanSpace ℂ (Fin n) := toLp 2 (fun j ↦ x (k, j))
  have hy := (l2_opNorm_mulVec A y).trans (mul_le_of_le_one_left (norm_nonneg y) ha)
  have sq := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hy
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at sq
  have entries (i) :
      ((toEuclideanCLM (n := Fin n × Fin n) (𝕜 := ℂ) (amp A)) x).ofLp (k, i) =
        (A *ᵥ y.ofLp) i := by
    change (amp A *ᵥ x.ofLp) (k, i) = _
    simp [amp, mulVec, dotProduct, Fintype.sum_prod_type, ite_mul, y]
  simp only [entries]; exact sq

private noncomputable def mask (σ : Equiv.Perm (Fin n)) (t : Fin n) : M n :=
  diagonal (fun i ↦ if t ≤ σ.symm i then 1 else 0)

private lemma mask_self (σ : Equiv.Perm (Fin n)) (t : Fin n) : (mask σ t)ᴴ = mask σ t := by
  simp [mask, diagonal_conjTranspose]

private lemma mask_rank (σ : Equiv.Perm (Fin n)) (t : Fin n) : (1 - mask σ t).rank ≤ t.val := by
  let f : Fin n → ℂ := fun i ↦ if σ.symm i < t then 1 else 0
  have eq : 1 - mask σ t = diagonal f := by
    rw [← diagonal_one, mask, diagonal_sub]
    congr 1; funext i; by_cases h : t ≤ σ.symm i <;> simp [f, h, lt_of_not_ge, not_lt.mpr]
  rw [eq, rank_diagonal]; let e (u : {i // f i ≠ 0}) : Fin t.val := ⟨(σ.symm u.val).val, by
    have h := u.property; by_contra! hn; exact h (ite_eq_right (not_lt.mpr hn))⟩
  calc _ ≤ Fintype.card (Fin t.val) := Fintype.card_le_of_injective e fun i j h ↦
           Subtype.ext (σ.symm.injective (Fin.ext (congrArg (fun v : Fin t.val ↦ v.val) h)))
       _ = _ := Fintype.card_fin _

private lemma weighted (X : M n) (σ : Equiv.Perm (Fin n)) (t : Fin n) (d : Fin n → ℝ)
    (hd : ∀ i, ‖(Xᴴ * X) i i‖ = d i) (ord : Antitone (d ∘ σ)) :
    ‖wrap X * mask σ t‖ ≤ Real.sqrt (d (σ t)) := by
  have pos : 0 ≤ d (σ t) := hd _ ▸ norm_nonneg _
  let f := fun i ↦ if t ≤ σ.symm i then (Xᴴ * X) i i else 0
  -- The Gram matrix of the retained columns is still diagonal.
  have gm : (wrap X * mask σ t)ᴴ * (wrap X * mask σ t) = diagonal f := by
    rw [conjTranspose_mul, mask_self, ← Matrix.mul_assoc _ (wrap X),
      Matrix.mul_assoc (mask σ t) (wrap X)ᴴ, gram]
    simp only [mask, diagonal_mul_diagonal]; congr 1; funext i; dsimp [f]; split <;> simp_all
  have eq := l2_opNorm_conjTranspose_mul_self (wrap X * mask σ t)
  rw [gm, l2_opNorm_diagonal] at eq
  have bound : ‖f‖ ≤ d (σ t) := (pi_norm_le_iff_of_nonneg pos).mpr fun i ↦ by
    dsimp only [f]; split_ifs with h
    · rw [hd]; simpa using ord h
    · simpa using pos
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt pos, sq, ← eq]; exact bound

private lemma lowRank (A : M n) (σ : Equiv.Perm (Fin n)) (j k : Fin n) :
    (A - mask σ j * A * mask σ k).rank ≤ j.val + k.val := by
  let P := mask σ j; let Q := mask σ k
  -- The error of discarding these rows and columns factors through their coordinate spaces.
  have de : A - P * A * Q = (1 - P) * A + P * A * (1 - Q) := by noncomm_ring
  rw [de]; exact (rank_add_le ..).trans (Nat.add_le_add
    ((rank_mul_le_left ..).trans (mask_rank σ j)) ((rank_mul_le_right ..).trans (mask_rank σ k)))

private lemma eckart (T E : M n) (m : ℕ) (h : (T - E).rank ≤ m) :
    T.toEuclideanLin.singularValues m ≤ ‖E‖ := by
  let B := (T - E).toEuclideanLin
  have e : (T - E).rank = Module.finrank ℂ B.range :=
    (T - E).rank_eq_finrank_range_toLin (EuclideanSpace.basisFun _ ℂ).toBasis
      (EuclideanSpace.basisFun _ ℂ).toBasis
  rw [← eckartYoung_best_rank_approx_operator_norm]
  apply csInf_le
  · use 0; rintro _ ⟨S, _, rfl⟩; exact norm_nonneg _
  · refine ⟨B, e ▸ h, ?_⟩
    have hh : T.toEuclideanLin - B = E.toEuclideanLin := by
      dsimp only [B]; rw [map_sub, sub_sub_cancel]
    rw [hh]; rfl

private lemma schur (S A : M n) (hS : S.PosSemidef) (hA : ‖A‖ ≤ 1) (j k : Fin n) :
    let d := fun i ↦ (S i i).re; let σ := Tuple.sortDesc d
    (S.hadamard A).toEuclideanLin.singularValues (j.val + k.val) ≤
      Real.sqrt (d (σ j) * d (σ k)) := by
  dsimp only; let d := fun i ↦ (S i i).re; let σ := Tuple.sortDesc d
  obtain ⟨X, he⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.nonneg
  change S = Xᴴ * X at he
  have dpos i : 0 ≤ d i := (Complex.nonneg_iff.mp (hS.diag_nonneg (i := i))).1
  have hd i : ‖(Xᴴ * X) i i‖ = d i := by
    rw [← he]; exact (congrArg Complex.re (Complex.eq_coe_norm_of_nonneg
      (hS.diag_nonneg (i := i)))).symm
  let T := S.hadamard A; let E := mask σ j * T * mask σ k
  have fact : E = (wrap X * mask σ j)ᴴ * amp A * (wrap X * mask σ k) := by
    rw [conjTranspose_mul, mask_self]
    dsimp only [E, T]; rw [he, ← compress]; simp only [Matrix.mul_assoc]
  calc _ ≤ ‖E‖ := eckart T E _ (lowRank T σ j k)
       _ ≤ ‖(wrap X * mask σ j)ᴴ‖ * ‖amp A‖ * ‖wrap X * mask σ k‖ := by
         rw [fact]; exact (l2_opNorm_mul ..).trans
           (mul_le_mul_of_nonneg_right (l2_opNorm_mul ..) (norm_nonneg _))
       _ ≤ Real.sqrt (d (σ j)) * 1 * Real.sqrt (d (σ k)) := by
         rw [l2_opNorm_conjTranspose]; gcongr
         · exact weighted X σ j d hd (Tuple.antitone_sortDesc d)
         · exact amp_norm A hA
         · exact weighted X σ k d hd (Tuple.antitone_sortDesc d)
       _ = _ := by rw [mul_one, Real.sqrt_mul (dpos _)]

/-- **Sorted diagonal entries bound the singular values of a Schur product with a contraction.**

Let $S$ be a positive semidefinite complex matrix of size $n$ and $A$ a complex matrix
with Euclidean operator norm at most one. Write $d_1\ge\cdots\ge d_n$ for the diagonal
entries of $S$ sorted in decreasing order. For all $j,k\ge0$ with $j+k<n$,

$$\sigma_{j+k+1}(S\circ A)\le\sqrt{d_{j+1}d_{k+1}}.$$

Here $\circ$ denotes entrywise multiplication, and $\sigma_1\ge\cdots\ge\sigma_n$ are the
singular values in decreasing order. The $d_i$ are sorted **entries**, not eigenvalues,
and no ordering of the original coordinates is assumed.

Source: J.-C. Bourin and E.-Y. Lee, *On the Russo–Dye theorem for positive linear maps*,
Linear Algebra and its Applications 571 (2019), 92–102,
[DOI](https://doi.org/10.1016/j.laa.2019.02.017), read in
[arXiv:1911.10573v1](https://arxiv.org/pdf/1911.10573v1#page=7), Corollary 3.2, p. 7,
from the second inequality of Corollary 3.1, pp. 6–7, via Theorem 2.1, p. 2. -/
public theorem singularValues_le_sorted_diagonal (S A : Matrix (Fin n) (Fin n) ℂ)
    (hS : S.PosSemidef) (hA : ‖A‖ ≤ 1) (j k : ℕ) (h : j + k < n) :
    let d := fun i ↦ (S i i).re
    let σ := Tuple.sortDesc d
    (S.hadamard A).toEuclideanLin.singularValues (j + k) ≤
      Real.sqrt (d (σ ⟨j, by omega⟩) * d (σ ⟨k, by omega⟩)) := by
  exact schur S A hS hA ⟨j, by omega⟩ ⟨k, by omega⟩

end Matrix.SchurContraction
