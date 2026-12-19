/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic

/-!
# A conjugate period matrix criterion for complex lattices

The ordinary and conjugate rows separate the real and imaginary parts of a complex
linear relation. This gives a determinant test and an open condition in families.

## References

* Brian Conrad, Math 248B, *Vector bundles modulo relative lattices*, Lemmas 1.2 and 2.1,
  pp. 1–2, <https://math.stanford.edu/~conrad/248BPage/handouts/relativeqt.pdf>.
-/

namespace MathlibExt.NumberTheory

open Matrix Submodule Set Module Complex
open scoped ComplexConjugate

private abbrev J (g : ℕ) := Fin g ⊕ Fin g
private def block {g : ℕ} (v : J g → Fin g → ℂ) : Matrix (J g) (J g) ℂ :=
  fun i j ↦ Sum.elim (v j) (fun k ↦ conj (v j k)) i
private lemma splitRelation {g : ℕ} (v : J g → Fin g → ℂ) :
    LinearIndependent ℝ v ↔ (block v).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_col_iff_isUnit]
  rw [Fintype.linearIndependent_iff,Fintype.linearIndependent_iff]; constructor
  · intro li c h
    have row (i : J g) : ∑ j, c j * block v i j=0 := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col,Matrix.transpose_apply,
        Pi.zero_apply] using congrFun h i
    have conjrow (i : Fin g) : ∑ j, conj (c j)*v j i=0 := by
      have H := congrArg conj (row (.inr i)); simpa [block] using H
    have re (i : Fin g) : ∑ j, ((c j).re:ℂ)*v j i=0 := by
      apply mul_left_cancel₀ (by norm_num : (2:ℂ)≠0); rw [mul_zero,Finset.mul_sum]
      calc
        _ = ∑ j, (c j+conj (c j))*v j i := Finset.sum_congr rfl fun j _ ↦ by
          rw [← mul_assoc]; congr 1
          apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]; ring
        _ = 0 := by
          simp only [add_mul,Finset.sum_add_distrib]; rw [conjrow]; simpa [block] using row (.inl i)
    have im (i : Fin g) : ∑ j, ((c j).im:ℂ)*v j i=0 := by
      apply mul_left_cancel₀ (show 2*I≠0 by simp); rw [mul_zero,Finset.mul_sum]
      calc
        _ = ∑ j, (c j-conj (c j))*v j i := Finset.sum_congr rfl fun j _ ↦ by
          rw [← mul_assoc]; congr 1
          apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]; ring
        _ = 0 := by
          simp only [sub_mul,Finset.sum_sub_distrib]; rw [conjrow]; simpa [block] using row (.inl i)
    have ri (f : ℂ → ℝ) (H : ∀ i, ∑ j, (f (c j):ℂ)*v j i=0) := li (fun j ↦ f (c j)) (by
      ext i : 1
      simpa only [Finset.sum_apply,Pi.smul_apply,Complex.real_smul,Pi.zero_apply] using H i)
    intro j; exact Complex.ext (ri _ re j) (ri _ im j)
  · intro li c h j
    have H (i : Fin g) : ∑ j, (c j:ℂ)*v j i=0 := by
      simpa only [Finset.sum_apply,Pi.smul_apply,Complex.real_smul,Pi.zero_apply] using congrFun h i
    have hc := li (fun j ↦ (c j:ℂ)) (by
      ext i : 1; cases i with
      | inl k => simpa [block,Matrix.col] using H k
      | inr k => simpa [block,Matrix.col] using congrArg conj (H k)) j
    exact_mod_cast hc

private lemma criterion {g : ℕ} (v : J g → Fin g → ℂ) :
    let L := span ℤ (range v)
    (DiscreteTopology L ∧ span ℝ (L : Set (Fin g → ℂ))=⊤) ↔ (block v).det ≠ 0 := by
  intro L; rw [← splitRelation]
  have dims : Fintype.card (J g) = finrank ℝ (Fin g → ℂ) := by
    simp [J,Module.finrank_pi_fintype,Complex.finrank_real_complex]; ring
  constructor
  · rintro ⟨_,full⟩; apply linearIndependent_of_top_le_span_of_card_eq_finrank _ dims
    rw [← span_span_of_tower ℤ ℝ]; exact full.ge
  · intro h; let b := basisOfLinearIndependentOfCardEqFinrank' v h dims
    have eq : (b : J g → Fin g → ℂ)=v := coe_basisOfLinearIndependentOfCardEqFinrank' ..
    have hd : DiscreteTopology (span ℤ (range b)) := inferInstance
    rw [eq] at hd; refine ⟨hd,?_⟩
    dsimp only [L]; rw [span_span_of_tower]
    exact h.span_eq_top_of_card_eq_finrank' dims

/-- **A complex period lattice is detected by its doubled determinant, an open condition.**
Let `v b` be `2g` vectors in `ℂ^g` depending on a point `b` of a topological space, each
coordinate continuous in `b`, and let `L b` be their integral span. Then `L b` is discrete
and spans `ℂ^g` over `ℝ` exactly when the `2g × 2g` matrix whose `j`-th column is `v b j`
placed over its entrywise conjugate has nonzero determinant. The set of such `b` is open.

Source: Brian Conrad, Math 248B, *Vector bundles modulo relative lattices*, Lemmas 1.2 and
2.1, pp. 1–2, <https://math.stanford.edu/~conrad/248BPage/handouts/relativeqt.pdf>.
This is the coordinate formulation, stated for the integral span of the periods: the
injectivity of the source's lattice inclusion is not stated separately. The source states
Lemma 2.1 over a complex manifold with holomorphic coordinates; its proof uses only that the
entries of the stacked matrix are continuous, which is the hypothesis here. -/
public theorem conjugate_period_lattice {B : Type*} [TopologicalSpace B] {g : ℕ}
    (v : B → (Fin g ⊕ Fin g) → Fin g → ℂ) (hc : ∀ j i, Continuous fun b ↦ v b j i) :
    let L (b : B) := span ℤ (range (v b))
    let good (b : B) := DiscreteTopology (L b) ∧ span ℝ (L b : Set (Fin g → ℂ)) = ⊤
    (∀ b, good b ↔ Matrix.det (n := Fin g ⊕ Fin g) (fun i j ↦
      Sum.elim (v b j) (fun k ↦ conj (v b j k)) i) ≠ 0) ∧ IsOpen {b | good b} := by
  intro L good
  refine ⟨fun b ↦ criterion (v b),?_⟩
  have eq : {b | good b}={b | (block (v b)).det ≠ 0} := Set.ext fun b ↦ criterion _
  rw [eq]
  exact (show IsOpen {z : ℂ | z ≠ 0} from isOpen_ne).preimage (f := fun b ↦ (block (v b)).det) (by
    apply Continuous.matrix_det
    apply continuous_pi; intro i; apply continuous_pi; intro j
    cases i with
    | inl k => exact hc j k
    | inr k => exact Complex.continuous_conj.comp (hc j k))

end MathlibExt.NumberTheory
