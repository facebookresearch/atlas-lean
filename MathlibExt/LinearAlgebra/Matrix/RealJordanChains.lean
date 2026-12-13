/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Realifying Jordan chains at a nonreal eigenvalue

The real-part map is injective on a nonreal generalized eigenspace of a real matrix:
a purely imaginary vector there would also lie in the disjoint conjugate eigenspace.
This separates all real and imaginary chain vectors at once, without a change of basis
or a count of blocks.
-/

open LinearMap Module Finset
open scoped ComplexConjugate

namespace Matrix

variable {ι κ : Type*} [Fintype ι]

private abbrev complexOp (A : Matrix ι ι ℝ) : Module.End ℂ (ι → ℂ) :=
  (A.map Complex.ofRealHom).mulVecLin
private abbrev conjVec (v : ι → ℂ) := fun j => conj (v j)

private lemma conj_apply (A : Matrix ι ι ℝ) (v : ι → ℂ) :
    conjVec (complexOp A v) = complexOp A (conjVec v) := by
  funext i
  change conj (((A.map Complex.ofRealHom) *ᵥ v) i) = _
  simp [complexOp, conjVec, mulVec, dotProduct, map_sum]

private lemma conj_shift_pow (A : Matrix ι ι ℝ) (z : ℂ) (k : ℕ) (v : ι → ℂ) :
    conjVec (((complexOp A - z • 1) ^ k) v) = ((complexOp A - conj z • 1) ^ k) (conjVec v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let y := ((complexOp A - z • 1) ^ k) v
    have step : conjVec ((complexOp A - z • 1) y) = (complexOp A - conj z • 1) (conjVec y) := by
      funext j; change conj (complexOp A y j - z * y j) = complexOp A (conjVec y) j - _
      rw [map_sub, map_mul]; exact congrArg (· - conj z * conj (y j)) (congrFun (conj_apply A y) j)
    rw [pow_succ', pow_succ' (complexOp A - conj z • 1), mul_apply_eq_comp, mul_apply_eq_comp]
    dsimp only [y] at step
    rw [← ih]; exact step

private lemma zero_of_re_zero (A : Matrix ι ι ℝ) {z : ℂ} (hz : z ≠ conj z) {v : ι → ℂ}
    (hv : v ∈ (complexOp A).maxGenEigenspace z) (hre : ∀ j, (v j).re = 0) : v = 0 := by
  have hc : conjVec v = -v := by
    funext j; exact Complex.ext (by simp [conjVec, hre]) (by simp [conjVec])
  have hcv : conjVec v ∈ (complexOp A).maxGenEigenspace (conj z) := by
    obtain ⟨k, hk⟩ := ((complexOp A).mem_maxGenEigenspace ..).mp hv
    apply ((complexOp A).mem_maxGenEigenspace ..).mpr
    refine ⟨k, ?_⟩; rw [← conj_shift_pow, hk]; funext j; simp [conjVec]
  apply Submodule.disjoint_def.mp ((complexOp A).disjoint_genEigenspace hz ⊤ ⊤) v hv
  rw [hc] at hcv; exact neg_mem_iff.mp hcv

private lemma independent_parts {τ : Type*} [Finite τ] (A : Matrix ι ι ℝ) {z : ℂ}
    (hz : z ≠ conj z) (u : τ → ι → ℂ) (hu : LinearIndependent ℂ u)
    (hmem : ∀ t, u t ∈ (complexOp A).maxGenEigenspace z) :
    LinearIndependent ℝ (Sum.elim (fun t j => (u t j).im) (fun t j => (u t j).re)) := by
  classical
  let := Fintype.ofFinite τ
  apply Fintype.linearIndependent_iff.mpr; intro c hc
  let α (t : τ) : ℂ := ⟨c (.inr t), -c (.inl t)⟩
  let v : ι → ℂ := ∑ t, α t • u t
  have hv : v ∈ (complexOp A).maxGenEigenspace z :=
    Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hmem t)
  have hzero := zero_of_re_zero A hz hv (by
    intro j; have e := congrFun hc j
    simp only [Fintype.sum_sum_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] at e
    simpa [v, α, Complex.re_sum, Complex.mul_re, sum_add_distrib, add_comm] using e)
  have hα := Fintype.linearIndependent_iff.mp hu α hzero
  intro t; cases t with
  | inl t => simpa [α] using congrArg Complex.im (hα t)
  | inr t => exact congrArg Complex.re (hα t)

omit [Fintype ι] in
private lemma chain_mem (T : Module.End ℂ (ι → ℂ)) (z : ℂ) (d : κ → ℕ)
    (u : (Σ i, Fin (d i + 1)) → ι → ℂ) (h₀ : ∀ i, T (u ⟨i, 0⟩) = z • u ⟨i, 0⟩)
    (h₁ : ∀ i (j : Fin (d i)), T (u ⟨i, j.succ⟩) = z • u ⟨i, j.succ⟩ + u ⟨i, j.castSucc⟩)
    (t : Σ i, Fin (d i + 1)) : u t ∈ T.maxGenEigenspace z := by
  obtain ⟨i, j⟩ := t
  apply (T.mem_maxGenEigenspace ..).mpr
  refine ⟨j.val + 1, ?_⟩
  induction j using Fin.induction with
  | zero => simp [h₀]
  | succ j ih =>
    have hs : (T - z • 1) (u ⟨i, j.succ⟩) = u ⟨i, j.castSucc⟩ := by simp [h₁]
    simpa only [Fin.val_succ, pow_succ (T - z • 1) (j.val + 1), mul_apply_eq_comp, hs,
      Fin.val_castSucc] using ih


-- This is an equality of complex spans, not merely a count of the constructed real vectors.
omit [Fintype ι] in
private lemma parts_span {τ : Type*} (u : τ → ι → ℂ) :
    let g := fun t k => ((u t k).im : ℂ)
    let h := fun t k => ((u t k).re : ℂ)
    Submodule.span ℂ (Set.range (Sum.elim g h)) =
      Submodule.span ℂ (Set.range u) ⊔ Submodule.span ℂ (Set.range (conjVec ∘ u)) := by
  intro g h
  let S := Submodule.span ℂ (Set.range (Sum.elim g h))
  let U := Submodule.span ℂ (Set.range u)
  let C := Submodule.span ℂ (Set.range (conjVec ∘ u))
  have hu t : u t ∈ U ⊔ C := Submodule.mem_sup_left (Submodule.subset_span ⟨t, rfl⟩)
  have hc t : conjVec (u t) ∈ U ⊔ C := Submodule.mem_sup_right (Submodule.subset_span ⟨t, rfl⟩)
  have hg t : g t ∈ S := Submodule.subset_span ⟨.inl t, rfl⟩
  have hh t : h t ∈ S := Submodule.subset_span ⟨.inr t, rfl⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr; rintro _ ⟨t, rfl⟩; cases t with
    | inl t =>
      have he : g t = (-Complex.I / 2) • (u t - conjVec (u t)) := by
        funext j; apply Complex.ext <;>
          simp [g, conjVec, div_eq_mul_inv, Complex.mul_re, Complex.mul_im]
        ring
      change g t ∈ U ⊔ C; rw [he]; exact (U ⊔ C).smul_mem _ ((U ⊔ C).sub_mem (hu t) (hc t))
    | inr t =>
      have he : h t = (1 / 2 : ℂ) • (u t + conjVec (u t)) := by
        funext j; apply Complex.ext <;>
          simp [h, conjVec, div_eq_mul_inv, Complex.mul_re, Complex.mul_im]
        ring
      change h t ∈ U ⊔ C; rw [he]; exact (U ⊔ C).smul_mem _ ((U ⊔ C).add_mem (hu t) (hc t))
  · apply sup_le <;> apply Submodule.span_le.mpr <;> rintro _ ⟨t, rfl⟩
    · have he : u t = h t + Complex.I • g t := by
        funext j; apply Complex.ext <;> simp [h, g, Complex.mul_re, Complex.mul_im]
      rw [he]; exact S.add_mem (hh t) (S.smul_mem _ (hg t))
    · have he : (conjVec ∘ u) t = h t - Complex.I • g t := by
        funext j; apply Complex.ext <;> simp [conjVec, h, g, Complex.mul_re, Complex.mul_im]
      rw [he]; exact S.sub_mem (hh t) (S.smul_mem _ (hg t))

/-- **Real and imaginary parts of Jordan chains for a nonreal root.**
Let $A$ be a real square matrix and let $u_{i,0},\ldots,u_{i,d_i}$ be a finite family of
complex Jordan chains of its complexification at $a+bi$, with $b\ne0$. If all the chain
vectors together are complex linearly independent, their imaginary and real parts together
are real linearly independent. After complexification their span equals the sum of the spans
of the original and conjugate chains. Write $g_{i,j}=\operatorname{Im}u_{i,j}$ and
$h_{i,j}=\operatorname{Re}u_{i,j}$. Then $Ag_{i,j}=ag_{i,j}+bh_{i,j}+g_{i,j-1}$ and
$Ah_{i,j}=-bg_{i,j}+ah_{i,j}+h_{i,j-1}$, with the predecessor terms zero at $j=0$.

Source: J. Labute, *The real Jordan canonical form and the rational canonical form*, MATH 251,
[construction before the theorem, p.
1](https://math.mcgill.ca/labute/courses/251.04/jordan3.pdf), for the single-chain construction
and the displayed real block. The scalar recurrences used here are derived from the complex
chain equation. Joint independence and the span identity for the finite family are derived here. -/
public theorem realify_jordan_chains [Finite κ]
    (A : Matrix ι ι ℝ) (a b : ℝ) (hb : b ≠ 0) (d : κ → ℕ)
    (u : (Σ i, Fin (d i + 1)) → ι → ℂ) (hu : LinearIndependent ℂ u) :
    let T := (A.map Complex.ofRealHom).mulVecLin
    let z := (a : ℂ) + b * Complex.I
    (∀ i, T (u ⟨i, 0⟩) = z • u ⟨i, 0⟩) →
    (∀ i (j : Fin (d i)), T (u ⟨i, j.succ⟩) = z • u ⟨i, j.succ⟩ + u ⟨i, j.castSucc⟩) →
    let g := fun t k => (u t k).im
    let h := fun t k => (u t k).re
    LinearIndependent ℝ (Sum.elim g h) ∧
      Submodule.span ℂ (Set.range (Sum.elim (fun t k => (g t k : ℂ)) (fun t k => (h t k : ℂ)))) =
        Submodule.span ℂ (Set.range u) ⊔ Submodule.span ℂ (Set.range (fun t k => conj (u t k))) ∧
      (∀ i, A.mulVecLin (g ⟨i, 0⟩) = a • g ⟨i, 0⟩ + b • h ⟨i, 0⟩ ∧
        A.mulVecLin (h ⟨i, 0⟩) = -b • g ⟨i, 0⟩ + a • h ⟨i, 0⟩) ∧
      ∀ i (j : Fin (d i)),
        A.mulVecLin (g ⟨i, j.succ⟩) = a • g ⟨i, j.succ⟩ + b • h ⟨i, j.succ⟩ + g ⟨i, j.castSucc⟩ ∧
        A.mulVecLin (h ⟨i, j.succ⟩) =
          -b • g ⟨i, j.succ⟩ + a • h ⟨i, j.succ⟩ + h ⟨i, j.castSucc⟩ := by
  classical
  let := Fintype.ofFinite κ
  intro T z h₀ h₁ g h
  have hz : z ≠ conj z := by
    intro e; have hi := congrArg Complex.im e
    simp [z, Complex.mul_im] at hi; exact hb (by linarith)
  refine ⟨independent_parts A hz u hu (chain_mem T z d u h₀ h₁), parts_span u, ?_, ?_⟩
  · intro i; constructor
    · funext k; have e := congrArg Complex.im (congrFun (h₀ i) k)
      simpa [T, mulVecLin_apply, mulVec, dotProduct, z, g, h, Complex.mul_im,
        Complex.im_sum] using e
    · funext k; have e := congrArg Complex.re (congrFun (h₀ i) k)
      simp [T, mulVec, dotProduct, z, g, h, Complex.mul_re, Complex.re_sum] at e ⊢
      linarith
  · intro i j; constructor
    · funext k; have e := congrArg Complex.im (congrFun (h₁ i j) k)
      simpa [T, mulVecLin_apply, mulVec, dotProduct, z, g, h, Complex.mul_im,
        Complex.im_sum] using e
    · funext k; have e := congrArg Complex.re (congrFun (h₁ i j) k)
      simp [T, mulVec, dotProduct, z, g, h, Complex.mul_re, Complex.re_sum] at e ⊢
      linarith

end Matrix
