/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Connected.ComplexAlgebraicDetours.Common
public import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic

/-!
# Nonemptiness and path connectedness in the ordinary topology
-/

public noncomputable section
open Set AffineMap
namespace Topology.ComplexAlgebraicDetours

variable {σ ι : Type*}

lemma closed_locus (I : Ideal (MvPolynomial σ ℂ)) : IsClosed (MvPolynomial.zeroLocus ℂ I) := by
  have e : MvPolynomial.zeroLocus ℂ I = ⋂ p : I, {x : σ → ℂ | MvPolynomial.eval x p.val = 0} := by
    ext x; simp only [MvPolynomial.mem_zeroLocus_iff, mem_iInter, Subtype.forall, mem_ofPred_eq]
    rfl
  rw [e]; exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const

lemma dense_outside {I : Ideal (MvPolynomial σ ℂ)} (hp : MvPolynomial.zeroLocus ℂ I ≠ univ) :
    Dense (MvPolynomial.zeroLocus ℂ I)ᶜ := by
  obtain ⟨a, ha⟩ := nonempty_compl.mpr hp
  intro y
  let f := lineMap (k := ℂ) a y
  let B := f ⁻¹' MvPolynomial.zeroLocus ℂ I
  have small : B.Countable := (finite_parameters I ha y).countable
  have cont : Continuous f := by dsimp only [f]; fun_prop
  have inc : f '' Bᶜ ⊆ (MvPolynomial.zeroLocus ℂ I)ᶜ := by rintro _ ⟨w, h, rfl⟩; exact h
  refine closure_mono inc (cont.range_subset_closure_image_dense (small.dense_compl ℂ) ?_)
  exact ⟨1, lineMap_apply_one a y⟩

/-- **Countably many proper complex algebraic obstacles leave a dense path-connected complement.**
In complex $n$-space with its ordinary topology, the complement of a countable union of
polynomial zero loci is path-connected and dense if each locus is proper. Conversely, if one
locus is the whole space the complement is empty, so is not path-connected in the nonempty sense.

Source: Derived here from the polygonal-connectivity problem posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §14, Problem 14.26x, printed p. 80.
The properness criterion and density assertion are derived. -/
theorem proper_iff {n : ℕ} [Countable ι] (I : ι → Ideal (MvPolynomial (Fin n) ℂ)) :
    let R := (⋃ i, MvPolynomial.zeroLocus ℂ (I i))ᶜ
    (Dense R ∧ IsPathConnected R) ↔ ∀ i, MvPolynomial.zeroLocus ℂ (I i) ≠ univ := by
  intro R; constructor
  · rintro ⟨_, h⟩ i full; obtain ⟨x, hx⟩ := h.nonempty
    exact hx (mem_iUnion.mpr ⟨i, full ▸ mem_univ x⟩)
  · intro h
    have d : Dense R := by
      change Dense (⋃ i, MvPolynomial.zeroLocus ℂ (I i))ᶜ; rw [compl_iUnion]
      exact dense_iInter_of_isOpen (fun i => (closed_locus _).isOpen_compl)
        fun i => dense_outside (h i)
    refine ⟨d, isPathConnected_iff.mpr ⟨d.nonempty, ?_⟩⟩
    intro x hx y hy; obtain ⟨t, range_sub⟩ := algebraic_complement I hx hy
    exact ⟨detour x y t, range_subset_iff.mp range_sub⟩

end Topology.ComplexAlgebraicDetours
