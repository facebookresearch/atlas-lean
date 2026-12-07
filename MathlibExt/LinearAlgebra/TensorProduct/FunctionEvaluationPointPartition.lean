/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationSurjective
public import Mathlib.RingTheory.TensorProduct.Pi

/-!
# The evaluation partition of a scalar function algebra

A subalgebra of scalar functions on a finite set over a field consists of all functions
constant on its indistinguishability classes. Products of normalized separating
functions give the class indicators. The finite tensor–product comparison then
identifies the actual tensor evaluation range with functions constant on those classes.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Subalgebra

variable {K X : Type*} [Field K] (S : Subalgebra K (X → K))

/-- Points are equivalent when every function in the subalgebra takes the same value on them. -/
def evaluationSetoid : Setoid X where
  r x y := ∀ f : S, f.val x = f.val y
  iseqv := ⟨fun _ _ ↦ rfl, fun h f ↦ (h f).symm, fun h₁ h₂ f ↦ (h₁ f).trans (h₂ f)⟩

local notation "Q" => Quotient (evaluationSetoid S)
local notation "q" => Quotient.mk (evaluationSetoid S)

private theorem mk_surjective : Function.Surjective q := Quotient.mk_surjective

private theorem exists_normalized (x y : X) :
    ∃ f : S, f.val x = 1 ∧ (¬ (evaluationSetoid S).r x y → f.val y = 0) := by
  classical
  by_cases h : (evaluationSetoid S).r x y
  · exact ⟨1, rfl, fun hn ↦ (hn h).elim⟩
  · change ¬ ∀ f : S, f.val x = f.val y at h
    obtain ⟨f, hf⟩ := not_forall.mp h
    let g := algebraMap K S ((f.val x - f.val y)⁻¹) * (f - algebraMap K S (f.val y))
    refine ⟨g, ?_, fun _ ↦ ?_⟩
    · change (f.val x - f.val y)⁻¹ * (f.val x - f.val y) = 1
      exact inv_mul_cancel₀ (sub_ne_zero.mpr hf)
    · change (f.val x - f.val y)⁻¹ * (f.val y - f.val y) = 0
      rw [sub_self, mul_zero]

/-- On a finite point type the indicator of each evaluation class belongs to the scalar
subalgebra, as a product of functions normalized to be one on that class. -/
theorem evaluationClassIndicator_mem [Finite X] (c : Q) [DecidableEq Q] :
    (fun z ↦ if q z = c then (1 : K) else 0) ∈ S := by
  classical
  induction c using Quotient.inductionOn with
  | _ x =>
    let _ := Fintype.ofFinite X
    choose f hx hy using exists_normalized S x
    let g : S := ∏ y, f y
    have hg (z : X) : g.val z = ∏ y, (f y).val z :=
      map_prod ((Pi.evalAlgHom K (fun _ : X ↦ K) z).comp S.val) _ _
    have he : g.val = fun z ↦ if q z = q x then (1 : K) else 0 := by
      funext z
      rw [hg]
      split
      · rename_i hz
        have hr := Quotient.exact hz
        simp only [fun y ↦ hr (f y), hx, Finset.prod_const_one]
      · rename_i hz
        have hne : ¬ (evaluationSetoid S).r x z := fun hr ↦ hz (Quotient.sound hr).symm
        exact Finset.prod_eq_zero (Finset.mem_univ z) (hy z hne)
    exact he ▸ g.property

private theorem pullback_mem [Finite X] (a : Q → K) : (fun x ↦ a (q x)) ∈ S := by
  classical
  let _ : Finite Q := Finite.of_surjective q (mk_surjective S)
  let _ := Fintype.ofFinite Q
  let indicator (c : Q) : X → K := fun x ↦ if q x = c then 1 else 0
  have h : (∑ c, a c • indicator c) = fun x ↦ a (q x) := by
    funext x
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, indicator]
    rw [Finset.sum_eq_single (q x)]
    · simp
    · intro c _ hne
      simp [Ne.symm hne]
    · simp
  rw [← h]
  exact S.sum_mem fun c _ ↦ S.toSubmodule.smul_mem _ (evaluationClassIndicator_mem S c)

local notation "Top" => (⊤ : Subalgebra K (Q → K))

/-- The scalar subalgebra is exactly the pullback of all functions on its evaluation quotient. -/
theorem pointPullback_evaluationQuotient [Finite X] : (Top).pointPullback q = S := by
  let e := (Top).pointPullbackEquiv q (mk_surjective S)
  apply le_antisymm
  · intro f hf
    obtain ⟨a, ha⟩ := e.surjective ⟨f, hf⟩
    have hv := congrArg (fun z : (Top).pointPullback q ↦ z.val) ha
    change (e a).val = f at hv
    have he : (e a).val = fun x ↦ a.val (q x) :=
      funext fun x ↦ (Top).pointPullbackEquiv_apply q (mk_surjective S) a x
    exact hv ▸ (he.symm ▸ pullback_mem S a.val)
  · intro f hf
    let a : Top := ⟨Quotient.lift f (fun _ _ h ↦ h ⟨f, hf⟩), trivial⟩
    have he : (e a).val = f := funext fun x ↦
      (Top).pointPullbackEquiv_apply q (mk_surjective S) a x
    exact he ▸ (e a).property

/-- Pullback along the evaluation quotient is an algebra equivalence onto the scalar subalgebra. -/
@[no_expose]
def evaluationPartitionEquiv [Finite X] : (Q → K) ≃ₐ[K] S :=
  Subalgebra.topEquiv.symm.trans <|
    ((Top).pointPullbackEquiv q (mk_surjective S)).trans
      (Subalgebra.equivOfEq _ _ (pointPullback_evaluationQuotient S))

/-- The equivalence from quotient functions evaluates by pullback along the quotient map. -/
@[simp]
theorem evaluationPartitionEquiv_apply [Finite X] (a : Q → K) (x : X) :
    (S.evaluationPartitionEquiv a).val x = a (q x) :=
  (Top).pointPullbackEquiv_apply q (mk_surjective S) (Subalgebra.topEquiv.symm a) x

variable (B : Type*) [Semiring B] [Algebra K B]

/-- Tensoring the scalar equivalence and applying the native finite-product comparison gives
an algebra equivalence from tensors to coefficient-valued functions on the quotient. -/
@[no_expose]
def tensorEvaluationPartitionEquiv [Finite X] : S ⊗[K] B ≃ₐ[K] (Q → B) := by
  classical
  letI : Finite Q := Finite.of_surjective q (mk_surjective S)
  letI := Fintype.ofFinite Q
  exact (Algebra.TensorProduct.congr S.evaluationPartitionEquiv.symm
    (AlgEquiv.refl : B ≃ₐ[K] B)).trans <|
    (Algebra.TensorProduct.comm K (Q → K) B).trans
      (Algebra.TensorProduct.piScalarRight K K B Q)

/-- The actual simultaneous evaluator is the quotient tensor equivalence followed by pullback. -/
theorem tensorEvalPi_partition [Finite X] (z : S ⊗[K] B) (x : X) :
    S.tensorEvalPi B z x = S.tensorEvaluationPartitionEquiv B z (q x) := by
  classical
  induction z using TensorProduct.inductionOn with
  | tmul f b =>
    have h := evaluationPartitionEquiv_apply S (S.evaluationPartitionEquiv.symm f) x
    rw [AlgEquiv.apply_symm_apply] at h
    simpa [tensorEvaluationPartitionEquiv, Algebra.TensorProduct.congr_apply] using
      congrArg (fun c : K ↦ c • b) h
  | add u v hu hv => simp only [map_add, Pi.add_apply, hu, hv]

/-- Reading the reconstructed tensor at a point gives the prescribed value at its quotient class. -/
theorem tensorEvalPi_partition_symm [Finite X] (a : Q → B) (x : X) :
    S.tensorEvalPi B ((S.tensorEvaluationPartitionEquiv B).symm a) x = a (q x) := by
  rw [tensorEvalPi_partition, AlgEquiv.apply_symm_apply]

/-- A coefficient-valued function is in the actual evaluation range exactly when it is constant
on the scalar evaluation classes. -/
theorem mem_tensorEvalPi_range_iff_evaluationClass [Finite X] (a : X → B) :
    a ∈ (S.tensorEvalPi B).range ↔ ∀ x y, (evaluationSetoid S).r x y → a x = a y := by
  constructor
  · intro ha x y hxy
    obtain ⟨z, rfl⟩ := (AlgHom.mem_range _).1 ha
    rw [tensorEvalPi_partition S B z x, tensorEvalPi_partition S B z y]
    exact congrArg (S.tensorEvaluationPartitionEquiv B z) (Quotient.sound hxy)
  · intro ha
    let a' : Q → B := Quotient.lift a ha
    refine (AlgHom.mem_range _).2 ⟨(S.tensorEvaluationPartitionEquiv B).symm a', ?_⟩
    funext x
    exact tensorEvalPi_partition_symm S B a' x

end Subalgebra
