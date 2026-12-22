/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-!
# The characteristic polynomial on an invariant integral period lattice

## References

* J. S. Milne, *Elliptic Curves*, second edition, V, Remark 6.2 and Corollary 7.8.
-/

namespace Matrix
open Module ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private abbrev J (ι : Type*) := ι ⊕ ι
private noncomputable def periods (b : Basis (J ι) ℝ (ι → ℂ)) : Matrix (J ι) (J ι) ℂ :=
  fun i j => Sum.elim (fun r => b j r) (fun r => conj (b j r)) i

private lemma nonsing (b : Basis (J ι) ℝ (ι → ℂ)) : IsUnit (periods b) := by
  apply mulVec_injective_iff_isUnit.mp
  change Function.Injective (periods b).mulVecLin
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have top (r : ι) : ∑ j, z j * b j r=0 := by
    simpa [periods,mulVec, dotProduct,mul_comm] using congrFun hz (.inl r)
  have bot (r : ι) : ∑ j, conj (z j) * b j r=0 := by
    have H := congrArg conj (congrFun hz (.inr r))
    simpa [periods,mulVec,dotProduct,mul_comm] using H
  have re : ∑ j, (z j).re • b j=0 := by
    funext r; change _=(0:ℂ); simp only [Finset.sum_apply,Pi.smul_apply,Complex.real_smul]
    apply mul_left_cancel₀ (show (2:ℂ)≠0 by norm_num)
    simp_rw [Finset.mul_sum,←mul_assoc,←Complex.ofReal_ofNat,←Complex.ofReal_mul,←Complex.add_conj,
      add_mul,Finset.sum_add_distrib,top,bot]; ring
  have im : ∑ j, (z j).im • b j=0 := by
    funext r; change _=(0:ℂ); simp only [Finset.sum_apply,Pi.smul_apply,Complex.real_smul]
    apply mul_left_cancel₀ (show (2:ℂ)*Complex.I≠0 by simp)
    have h (w : ℂ) : (2*Complex.I)*w.im=w-conj w := by rw [Complex.sub_conj]; push_cast; ring
    simp_rw [Finset.mul_sum,←mul_assoc,h,sub_mul,Finset.sum_sub_distrib,top,bot]; ring
  have rr := Fintype.linearIndependent_iff.mp b.linearIndependent _ re
  have ii := Fintype.linearIndependent_iff.mp b.linearIndependent _ im
  funext j; exact Complex.ext (rr j) (ii j)

/-- **An endomorphism preserving a full period lattice has an integral matrix whose characteristic
polynomial is the complex one times its conjugate.**
Let $b$ be a real basis of $\mathbb{C}^n$ with $2n$ vectors, and let $A$ be a complex
$n\times n$ matrix sending each $b_j$ into the integer span of $b$. Then $A$ has an integer
matrix $M$ in the basis $b$, that is $Ab_j=\sum_i M_{ij}b_i$. Read over $\mathbb{C}$, the
characteristic polynomial of $M$ is that of $A$ times its coefficientwise conjugate, and
$\operatorname{tr} M=\operatorname{tr} A+\overline{\operatorname{tr} A}$ and
$\det M=\det A\,\overline{\det A}$.

Source: J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf), second
edition, V, Remark 6.2, p. 213, Corollary 7.8 and footnote 17, p. 218. This is the
linear-algebra calculation, not the construction of Hecke operators on homology. -/
public theorem period_lattice_endomorphism_characteristic_factorization
    (A : Matrix ι ι ℂ) (b : Basis (ι ⊕ ι) ℝ (ι → ℂ))
    (pres : ∀ j, A *ᵥ b j ∈ Submodule.span ℤ (Set.range b)) :
    ∃ M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ, (∀ j, A *ᵥ b j=∑ i, M i j • b i) ∧
      M.charpoly.map (Int.castRingHom ℂ) = A.charpoly * A.charpoly.map (starRingEnd ℂ) ∧
      (M.trace : ℂ) = A.trace + conj A.trace ∧ (M.det : ℂ) = A.det * conj A.det := by
  classical
  choose m hm using fun j => (Submodule.mem_span_range_iff_exists_fun ℤ).mp (pres j)
  let M : Matrix (J ι) (J ι) ℤ := fun i j => m j i
  let B := M.map (Int.castRingHom ℂ); let D := fromBlocks A 0 0 (A.map (starRingEnd ℂ))
  let P := periods b
  have h (i j) : (∑ l, (M l j : ℂ)*b l i)=∑ r, A i r*b j r := by
    simpa [M,mulVec,dotProduct,Finset.sum_apply,zsmul_eq_mul] using congrFun (hm j) i
  have comm : D*P=P*B := by
    ext i j; cases i with
    | inl i =>
      simpa [D,P,B,periods,Matrix.mul_apply,Matrix.fromBlocks,Fintype.sum_sum_type,mul_comm] using
         (h i j).symm
    | inr i =>
      simpa [D,P,B,periods,Matrix.mul_apply,Matrix.fromBlocks,Fintype.sum_sum_type,mul_comm] using
         congrArg conj (h i j).symm
  have unit : IsUnit P := nonsing b
  have sim : D=P*B*P⁻¹ := by
    rw [←comm,mul_assoc,mul_nonsing_inv _ ((isUnit_iff_isUnit_det P).mp unit),mul_one]
  obtain ⟨U,hU⟩ := unit
  have sim' : D=U.val*B*U.val⁻¹ := hU ▸ sim
  have inv : (U.val)⁻¹=(U⁻¹).val := (Matrix.coe_units_inv U).symm
  rw [inv] at sim'
  have trace := congrArg Matrix.trace sim'; rw [Matrix.trace_units_conj] at trace
  have det := congrArg Matrix.det sim'; rw [Matrix.det_units_conj] at det
  refine ⟨M,fun j => (hm j).symm,?_,?_,?_⟩
  · have cc := charpoly_eq_of_mul_eq_mul ((isUnit_iff_isUnit_det P).mp (nonsing b)).ne_zero comm
    rw [←charpoly_map M (Int.castRingHom ℂ),←charpoly_map A (starRingEnd ℂ)]
    simpa only [D,B,charpoly_fromBlocks_zero₁₂] using cc.symm
  · simpa [D,B,Matrix.trace,Fintype.sum_sum_type] using trace.symm
  · change (Int.castRingHom ℂ) M.det = A.det * (starRingEnd ℂ) A.det
    rw [RingHom.map_det,RingHom.map_det,RingHom.mapMatrix_apply,RingHom.mapMatrix_apply]
    simpa only [B,D,det_fromBlocks_zero₂₁] using det.symm

end Matrix
