/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Demography.HomeostaticCloneSize.Model
public import MathlibExt.LinearAlgebra.Matrix.MetzlerPerron

/-! # Strongly connected components of the cell-state network -/

open Finset Matrix Set Relation
open MetaMathlibExt.Matrix

@[expose] public section

namespace Domains.Biology.Demography.HomeostaticCloneSize

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Rates ι)

/-- A directed edge from mother `i` to daughter or destination `j`. Self-loops do not affect
strong connectivity and are left out here.

Source: Parigini and Greulich, [eLife 9:e56532, section on model generalization and Appendix 1, Conditions for homeostasis](https://doi.org/10.7554/eLife.56532). -/
def cellEdge (i j : ι) : Prop := i ≠ j ∧ 0 < production M i j

/-- The strongly connected component containing a particular type, expressed by mutual
reachability in the directed cell-state network.

Source: Parigini and Greulich, [eLife 9:e56532, Appendix 1, Conditions for homeostasis](https://doi.org/10.7554/eLife.56532). -/
def component (i : ι) : Set ι :=
  {j | ReflTransGen (cellEdge M) i j ∧ ReflTransGen (cellEdge M) j i}

/-- The mean evolution matrix restricted to the component containing `i`.

Source: Parigini and Greulich, [eLife 9:e56532, Appendix 1, Conditions for homeostasis](https://doi.org/10.7554/eLife.56532). -/
noncomputable def componentMatrix (i : ι) : Matrix (component M i) (component M i) ℝ :=
  (meanMatrix M).submatrix Subtype.val Subtype.val

/-- The component's real dominant eigenvalue, against the real parts of the spectrum
of its complexified mean matrix.

Source: Parigini and Greulich, [eLife 9:e56532, Appendix 1, Conditions for homeostasis](https://doi.org/10.7554/eLife.56532). -/
def IsDominant (i : ι) (r : ℝ) : Prop := by
  classical
  let B := (componentMatrix M i).map (algebraMap ℝ ℂ)
  exact (r : ℂ) ∈ spectrum ℂ B ∧ ∀ z ∈ spectrum ℂ B, z.re ≤ r

omit [DecidableEq ι] in
private theorem reach_in_component (anchor : ι) {i j : ι}
    (h : ReflTransGen (cellEdge M) i j) (hi : i ∈ component M anchor)
    (hj : j ∈ component M anchor) :
    ReflTransGen (fun a b : component M anchor => cellEdge M a.val b.val) ⟨i, hi⟩ ⟨j, hj⟩ := by
  induction h with
  | refl => exact .refl
  | @tail k l hik hkl ih =>
    have hk : k ∈ component M anchor := ⟨hi.1.trans hik, hkl |> ReflTransGen.single |>.trans hj.2⟩
    exact (ih hk).tail hkl

/-- Every strongly connected component of an admissible mean matrix has a real dominant
Perron eigenvalue, even if the full matrix is reducible.

Source: Parigini and Greulich, [eLife 9:e56532, Appendix 1, Conditions for homeostasis](https://doi.org/10.7554/eLife.56532). -/
theorem component_has_dominant (hM : Admissible M) (a : ι) : ∃ r, IsDominant M a r := by
  classical
  let B := componentMatrix M a
  have : Nonempty (component M a) := ⟨⟨a, .refl, .refl⟩⟩
  have hm (i j : component M a) (h : i ≠ j) : 0 ≤ B i j :=
    meanMatrix_metzler M hM i.val j.val (fun he => h (Subtype.ext he))
  have hi : IsSupportIrreducible B.transpose := by
    let edge (i j : component M a) := cellEdge M i.val j.val
    refine IsSupportIrreducible.of_reachable (r := edge) ?_ ?_
    · intro i j
      exact reach_in_component M a (i.property.2.trans j.property.1) i.property j.property
    · intro i j hij
      obtain ⟨hne, hp⟩ := hij
      refine ⟨fun h => hne (congrArg Subtype.val h), ?_⟩
      change meanMatrix M j.val i.val ≠ 0
      simpa only [meanMatrix, Matrix.sub_apply, Matrix.of_apply,
        Matrix.diagonal_apply_ne _ hne.symm, sub_zero] using hp.ne'
  obtain ⟨r, u, v, hu, hv, hBv, hBu⟩ := hi.transpose.exists_perron hm
  have hvn : v ≠ 0 := fun h => (hv ⟨a, .refl, .refl⟩).ne' (congrFun h _)
  have hr := mem_spectrum_of_mulVec_eq_smul hvn hBv
  refine ⟨r, hr, ?_⟩
  intro z hz
  by_cases h : z = (r : ℂ)
  · rw [h, Complex.ofReal_re]
  · exact (hi.transpose.re_lt_of_mem_spectrum hm hu hBu hz h).le

/-- Nontrivial mean homeostasis is a nonzero nonnegative equilibrium, with uniform
stability under perturbations in the linear mean ODE on the positive time half-line.

Source: Parigini and Greulich, [eLife 9:e56532, Appendix 1, Conditions for homeostasis](https://doi.org/10.7554/eLife.56532).

For a linear system the perturbation itself solves the homogeneous equation; the finite
sum norm is an equivalent norm on the state space. -/
def Homeostatic : Prop :=
  (∃ v : ι → ℝ, v ≠ 0 ∧ (∀ i, 0 ≤ v i) ∧ meanMatrix M *ᵥ v = 0) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ → ι → ℝ,
    (∀ t ≥ 0, ∀ i, HasDerivWithinAt (fun s => u s i) ((meanMatrix M *ᵥ u t) i) (Ici 0) t) →
      ∀ t ≥ 0, ∀ i, |u t i| ≤ C * ∑ j, |u 0 j|

end Domains.Biology.Demography.HomeostaticCloneSize
