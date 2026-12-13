/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Quotient.ProjectiveTorus.Vertices
import Mathlib.Tactic

/-!
# Boundary weights, ineffective phases and marked projective coordinates
-/

noncomputable section
open Set Function Convexity Complex Projectivization Topology.ProjectiveTorus
open scoped LinearAlgebra.Projectivization Topology.ProjectiveTorus
namespace ProjectiveTorusTest

private def v : Fin 3 → ℂ := ![1,0,2*I]
private lemma nz : v ≠ 0 := fun h => one_ne_zero (congrFun h 0)
private def line := mk ℂ v nz
private lemma energy : mass v = 5 := by norm_num [mass,v,Fin.sum_univ_succ,norm_mul]
private lemma wt (i : Fin 3) : (weights line).weights i = ‖v i‖^2/5 := by
  rw [line,weights_mk,energy]

example : (weights line).weights 0 = 1/5 := by rw [wt]; norm_num [v]
example : (weights line).weights 1 = 0 := by rw [wt]; norm_num [v]
example : (weights line).weights 2 = 4/5 := by rw [wt]; norm_num [v,norm_mul]
example : active line = ({0,2} : Set (Fin 3)) := by
  ext i; change 0 < (weights line).weights i ↔ _; rw [wt]; fin_cases i <;> norm_num [v,norm_mul]
example (g : Fin 3 → Circle) : (g ∈ MulAction.stabilizer (Fin 3 → Circle) line) ↔ g 0 = g 2 := by
  rw [isotropy]; constructor
  · rintro ⟨c,h⟩; exact (h 0 (by rw [wt]; norm_num [v])).trans
      (h 2 (by rw [wt]; norm_num [v,norm_mul])).symm
  · intro e; use g 0; intro i hi; fin_cases i
    · rfl
    · rw [wt] at hi; norm_num [v] at hi
    · exact e.symm
example (g : Fin 3 → Circle) : weights (g • line) = weights line := weights_rotate _ _
example (t : StdSimplex ℝ (Fin 3)) (g : Fin 3 → Circle) : weights (assemble t g) = t :=
  section_read.2 ..
example (g : Fin 3 → Circle) :
    assemble (StdSimplex.single 0) g = assemble (StdSimplex.single 0) 1 :=
  vertex_section ..
example (p : ℙ ℂ (Fin 1 → ℂ)) (g : Fin 1 → Circle) : g • p = p :=
  (ineffective g).mpr (fun i j => congrArg g (Subsingleton.elim i j)) p
example (p : ℙ ℂ (Fin 3 → ℂ)) (c : Circle) : (fun _ : Fin 3 => c) • p = p :=
  (ineffective _).mpr (fun _ _ => rfl) p
example (g : Fin 3 → Circle) (hg : g 0 ≠ g 2) : g • line ≠ line := by
  intro e; obtain ⟨c,h⟩ := (isotropy line g).mp e
  exact hg ((h 0 (by rw [wt]; norm_num [v])).trans (h 2 (by rw [wt]; norm_num [v,norm_mul])).symm)
example (p : ℙ ℂ (Fin 3 → ℂ)) : simplex_quotient (Quotient.mk _ p) = weights p := quotient_read _
example : IsOpenQuotientMap (weights (ι := Fin 3)) := weights_quotient
example (g : Fin 3 → Circle) : relative 0 2 (assemble (weights line) g) = g 2 / g 0 := by
  apply relative_read <;> rw [wt] <;> norm_num [v,norm_mul]
example (x : (weights ⁻¹' stratum ({0,2} : Set (Fin 3)))) :
    ((face_chart {0,2} 0 (Or.inl rfl) x).1).val = weights x.val := (face_read ..).1

end ProjectiveTorusTest
