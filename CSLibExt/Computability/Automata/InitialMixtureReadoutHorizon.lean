/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Finite observation horizon for unknown start mixtures -/

@[expose] public section
namespace MixtureRead
open Submodule Finset

/-- **A word gives a readout vector indexed by the candidate initial states.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite-state runs. The rational observation vector is local. Defined here. -/
def vector {Q A : Type*} (d : Q → A → Q) (f : Q → ℚ) (w : List A) (x : Q) := f (w.foldl d x)

/-- **Words no longer than the state count determine every mixture observation.**
Let the machine have finitely many states, any input alphabet and a fixed rational
terminal score. The initial weights may be signed and need not be normalized. The
span of the bounded tests contains all word vectors; agreement of two start laws
on those tests is equivalent to agreement on all words.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
deterministic transitions. The mixture horizon is local. Proved here. -/
theorem horizon {Q A : Type*} [Fintype Q] (d : Q → A → Q) (f u v : Q → ℚ) :
    let V := fun k => span ℚ {g | ∃ w : List A,w.length≤k ∧ vector d f w=g}
    let n := Fintype.card Q
    let read := fun p (w : List A) => ∑ x,p x*vector d f w x
    (∀ w,vector d f w ∈ V n) ∧ ((∀ w,w.length≤n → read u w=read v w) ↔ ∀ w,read u w=read v w) := by
  classical
  intro V n read
  have mono {k j : Nat} (h : k≤j) : V k ≤ V j := span_mono (fun _ ⟨w,l,e⟩ => ⟨w,l.trans h,e⟩)
  have plateau : ∃ k,k≤n ∧ V (k+1)=V k := by
    by_contra! no
    have grow k (hk : k≤n) : Module.finrank ℚ (V k)<Module.finrank ℚ (V (k+1)) :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (mono (by omega)) (Ne.symm (no k hk)))
    have lower k (hk : k≤n+1) : k≤Module.finrank ℚ (V k) := by
      induction k with
      | zero => omega
      | succ k ih => have := grow k (by omega); have := ih (by omega); omega
    have high := (V (n+1)).finrank_le; rw [Module.finrank_fintype_fun_eq_card] at high
    have := lower (n+1) le_rfl; change _ ≤ n at high; omega
  obtain ⟨k,kn,e⟩ := plateau
  have close a : V k ≤ (V k).comap (LinearMap.funLeft ℚ ℚ (fun x => d x a)) := by
    apply span_le.mpr; rintro _ ⟨w,wl,rfl⟩; change vector d f (a::w) ∈ V k
    rw [←e]; exact subset_span ⟨a::w,by simp; omega,rfl⟩
  have full (w : List A) : vector d f w ∈ V n := by
    apply mono kn; induction w with
    | nil => exact subset_span ⟨[],by simp,rfl⟩
    | cons a w ih => exact close a ih
  refine ⟨full,⟨?_,fun h w _ => h w⟩⟩; intro h w
  let probe : (Q → ℚ) →ₗ[ℚ] ℚ := {
    toFun := fun g => ∑ x,(u x-v x)*g x
    map_add' := by intro a b; simp [mul_add,sum_add_distrib]
    map_smul' := by intro a b; simp [Finset.mul_sum,mul_comm,mul_assoc] }
  have vanish : V n ≤ LinearMap.ker probe := by
    apply span_le.mpr; rintro _ ⟨s,sl,rfl⟩; change (∑ x,(u x-v x)*vector d f s x)=0
    simp_rw [sub_mul,sum_sub_distrib]; exact sub_eq_zero.mpr (h s sl)
  have z := vanish (full w); change (∑ x,(u x-v x)*vector d f w x)=0 at z
  simp_rw [sub_mul,sum_sub_distrib] at z; exact sub_eq_zero.mp z

end MixtureRead
