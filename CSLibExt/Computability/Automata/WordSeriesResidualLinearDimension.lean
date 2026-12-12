/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! # Minimum dimension of linear states for a word function -/

@[expose] public section
namespace WordRank
open Module Submodule LinearMap

/-- **A continuation row gives all future outputs after one fixed prefix.**
Its argument is the entire remaining word, including the empty continuation.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
runs on concatenated words. Defined here. -/
def row {A K : Type*} (f : List A → K) (u v : List A) := f (u++v)

/-- **Reading a word composes one linear state update per letter in input order.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic letter-by-letter updates. Defined here. -/
def run {K A V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : A → V →ₗ[K] V) :
    List A → V →ₗ[K] V
  | [] => LinearMap.id | a::w => (run T w).comp (T a)

private theorem run_join {A K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (T : A → V →ₗ[K] V) (u v) (s : V) :
      run T (u++v) s=run T v (run T u s) := by
    induction u generalizing s with | nil => rfl | cons a u ih => exact ih (T a s)

/-- **The least linear register count is the dimension of the span of the continuation rows.**
For a field-valued function on words, a fixed initial vector, one linear update per
letter and one linear readout must work on every word. A budget of $d$ scalars works
exactly when the row span is finite dimensional and its dimension is at most $d$.
Neither a finite alphabet nor a nonzero series is required; extra registers can be
unused. Infinite-dimensional spans have no finite realization.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies state transitions on words. Proved here. -/
theorem minimum {K A : Type*} [Field K] (f : List A → K) (d : Nat) :
    let R := Submodule.span K (Set.range (row f))
    (∃ (s : Fin d → K) (T : A → (Fin d → K) →ₗ[K] (Fin d → K)) (o : (Fin d → K) →ₗ[K] K),
      ∀ w,o (run T w s)=f w) ↔ FiniteDimensional K R ∧ finrank K R≤d := by
  classical
  intro R
  constructor
  · rintro ⟨s,T,o,ok⟩
    let obs : (Fin d → K) →ₗ[K] (List A → K) := LinearMap.pi (fun w => o.comp (run T w))
    have incl : R≤LinearMap.range obs := by
      apply span_le.mpr; rintro _ ⟨u,rfl⟩; refine ⟨run T u s,?_⟩; funext v
      change o (run T v (run T u s))=f (u++v); rw [←run_join T u v s,ok]
    exact ⟨FiniteDimensional.of_injective (Submodule.inclusion incl)
      (Submodule.inclusion_injective incl),
      (Submodule.finrank_mono incl).trans (by simpa using obs.finrank_range_le)⟩
  · rintro ⟨finite,cap⟩
    let D (a : A) : (List A → K) →ₗ[K] (List A → K) := LinearMap.pi (fun v => LinearMap.proj (a::v))
    have stable (a) (g : List A → K) (hg : g ∈ R) : D a g ∈ R := by
      induction hg using Submodule.span_induction with
      | mem x hx => obtain ⟨u,rfl⟩ := hx; have eq : D a (row f u)=row f (u++[a]) := by
                       funext v; simp [D,row]
                    rw [eq]; exact subset_span ⟨_,rfl⟩
      | zero => simp
      | add _ _ _ _ l r => simpa using R.add_mem l r
      | smul t _ _ h => simpa using R.smul_mem t h
    let shift (a : A) : R →ₗ[K] R :=
      ((D a).comp R.subtype).codRestrict R (fun x => stable a x x.property)
    let k := finrank K R
    let E : R ≃ₗ[K] (Fin k → K) := (finBasis K R).equivFun
    let pad : (Fin k → K) →ₗ[K] (Fin d → K) := LinearMap.pi (fun j =>
      if h : j.val<k then LinearMap.proj ⟨j.val,h⟩ else 0)
    let cut : (Fin d → K) →ₗ[K] (Fin k → K) := LinearMap.pi (fun j => LinearMap.proj (j.castLE cap))
    let enc := pad.comp E.toLinearMap; let dec := E.symm.toLinearMap.comp cut
    have inv (v : R) : dec (enc v)=v := by
      apply E.injective
      simp only [dec,enc,comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
      funext i; simp [cut,pad,i.isLt]
    let T (a : A) := enc.comp ((shift a).comp dec)
    let start : R := ⟨row f [],subset_span ⟨[],rfl⟩⟩
    have work (w : List A) (g : R) (v) : (dec (run T w (enc g))).val v=g.val (w++v) := by
      induction w generalizing g with
      | nil => simp [run,inv]
      | cons a w ih => change (dec (run T w (enc (shift a (dec (enc g)))))).val v=_
                       rw [inv,ih]; rfl
    exact ⟨enc start,T,(LinearMap.proj []).comp (R.subtype.comp dec),fun w => by
      simpa [start,row] using work w start []⟩

end WordRank
