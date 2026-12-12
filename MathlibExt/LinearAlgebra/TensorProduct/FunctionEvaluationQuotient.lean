/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluation
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Tensor evaluation with quotient coefficients

Under the tensor–quotient comparison for `R ⧸ I`, the class of a scalar function
is evaluated by taking the residue of each value. Thus the kernel compares the
functions valued in `I` with the ideal extended to the function subalgebra. For
all functions and a finitely generated ideal the two agree: the same finite
family of generators can be used at every point.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Subalgebra

variable {R X : Type*} [CommRing R] (S : Subalgebra R (X → R)) (I : Ideal R)

/-- The native quotient-to-tensor comparison sends a scalar function class to a tensor
whose value at `x` is the residue class of the original value at `x`. -/
theorem tensorEvalPi_quotIdealMapEquivTensorQuot_mk (s : S) (x : X) :
    S.tensorEvalPi (R ⧸ I)
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I
        (Ideal.Quotient.mk (I.map (algebraMap R S)) s)) x = Ideal.Quotient.mk I (s.val x) := by
  rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk, tensorEvalPi_apply,
    tensorEval_tmul, Algebra.smul_def, mul_one]
  rfl

/-- Under the native tensor–quotient comparison, a function class is in the evaluation
kernel precisely when the original function takes values in `I`. -/
theorem quotIdealMapEquivTensorQuot_mk_mem_ker_iff (s : S) :
    Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I
      (Ideal.Quotient.mk (I.map (algebraMap R S)) s) ∈ RingHom.ker (S.tensorEvalPi (R ⧸ I)) ↔
      ∀ x, s.val x ∈ I := by
  rw [RingHom.mem_ker]
  change S.tensorEvalPi (R ⧸ I) _ = 0 ↔ _
  rw [funext_iff]
  simp only [S.tensorEvalPi_quotIdealMapEquivTensorQuot_mk I, Pi.zero_apply,
    Ideal.Quotient.eq_zero_iff_mem]

/-- Evaluation with quotient coefficients is injective exactly when every `I`-valued
function in `S` belongs to the extended ideal of `S`. -/
theorem tensorEvalPi_quotient_injective_iff :
    Function.Injective (S.tensorEvalPi (R ⧸ I)) ↔
      ∀ s : S, (∀ x, s.val x ∈ I) → s ∈ I.map (algebraMap R S) := by
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I
  constructor
  · intro hinj s hs
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply e.injective
    rw [map_zero]
    apply hinj
    exact (RingHom.mem_ker.mp ((S.quotIdealMapEquivTensorQuot_mk_mem_ker_iff I s).mpr hs)).trans
      (map_zero _).symm
  · intro h
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨s, he⟩ := Ideal.Quotient.mk_surjective (e.symm z)
    have hz' : e (Ideal.Quotient.mk _ s) = z := (congrArg e he).trans (e.apply_symm_apply z)
    have hs := (S.quotIdealMapEquivTensorQuot_mk_mem_ker_iff I s).mp
      (RingHom.mem_ker.mpr (hz' ▸ hz))
    rw [← hz', Ideal.Quotient.eq_zero_iff_mem.mpr (h s hs), map_zero]

/-- With all scalar functions and a finitely generated ideal, tensor evaluation with
quotient coefficients is injective. -/
theorem tensorEvalPi_top_quotient_injective_of_fg (hI : I.FG) :
    Function.Injective ((⊤ : Subalgebra R (X → R)).tensorEvalPi (R ⧸ I)) := by
  classical
  let T : Subalgebra R (X → R) := ⊤
  apply (T.tensorEvalPi_quotient_injective_iff I).mpr
  intro s hs
  obtain ⟨g, hg⟩ := hI
  let gen : g → R := Subtype.val
  have hgen : Set.range gen = (g : Set R) := by
    ext r
    simp [gen]
  have hcoeff (x : X) : ∃ c : g → R, ∑ j, c j * gen j = s.val x := by
    have hx := hs x
    rw [← hg, ← hgen] at hx
    simpa only [smul_eq_mul] using (Submodule.mem_span_range_iff_exists_fun (R := R)).mp hx
  choose c hc using hcoeff
  let fc (j : g) : T := ⟨fun x ↦ c x j, trivial⟩
  have hsum : ∑ j, fc j * algebraMap R T (gen j) = s := by
    apply Subtype.ext
    funext x
    let ev := (Pi.evalAlgHom R (fun _ : X ↦ R) x).comp T.val
    change ev (∑ j, fc j * algebraMap R T (gen j)) = s.val x
    rw [map_sum]
    simp only [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    exact hc x
  rw [← hsum]
  apply Submodule.sum_mem
  intro j _
  apply Ideal.mul_mem_left
  apply Ideal.mem_map_of_mem
  rw [← hg]
  exact Ideal.subset_span j.property

end Subalgebra
