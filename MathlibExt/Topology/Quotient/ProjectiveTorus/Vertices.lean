/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.ProjectiveTorus.Fibers
import Mathlib.Tactic

/-!
# Fixed orbits and how phase coordinates are lost on simplex faces
-/

public noncomputable section
open Set Function Convexity Projectivization
open scoped LinearAlgebra.Projectivization
namespace Topology.ProjectiveTorus

variable {ι : Type*} [Fintype ι]

/-- **The fixed points of the entire coordinate torus lie exactly over the simplex vertices.**
In finite complex projective space a point is fixed by every tuple of unit phases if and only
if its weights form a point mass, or equivalently it is a coordinate line. The assertion also
includes the one-coordinate case, when the whole projective space is one fixed point.

Source: Derived here from the isotropy classification posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.8x, printed p. 158.
-/
theorem fixed_iff (p : ℙ ℂ (ι → ℂ)) : p ∈ MulAction.fixedPoints (ι → Circle) (ℙ ℂ (ι → ℂ)) ↔
    ∃ a : ι, weights p = StdSimplex.single a := by
  classical
  rw [MulAction.mem_fixedPoints]; constructor
  · intro fixed; obtain ⟨a,ha⟩ := has_positive (weights p); refine ⟨a,?_⟩
    apply StdSimplex.support_weights_eq_singleton.mp
    ext j; rw [Finsupp.mem_support_iff,Finset.mem_singleton]; constructor
    · intro nz; by_contra diff; let g : ι → Circle := fun k => if k = a then 1 else -1
      obtain ⟨c,k⟩ := (isotropy p g).mp (fixed g)
      have e := (k a ha).trans (k j (lt_of_le_of_ne ((weights p).weights_nonneg j) nz.symm)).symm
      have bad : (1 : Circle) = -1 := by simpa [g,diff] using e
      have re := congrArg (fun z : Circle => z.val.re) bad; norm_num at re
    · rintro rfl; exact ha.ne'
  · rintro ⟨a,h⟩ g; apply (isotropy p g).mpr; use g a; intro j pos
    have eq : j = a := by
      have hs := StdSimplex.support_weights_eq_singleton.mpr h
      have mem := Finsupp.mem_support_iff.mpr pos.ne'; rwa [hs,Finset.mem_singleton] at mem
    rw [eq]

lemma vertex_section (a : ι) (g : ι → Circle) : assemble (StdSimplex.single a) g =
    assemble (StdSimplex.single a) 1 := by
  have h := (fixed_iff (assemble (StdSimplex.single a) 1)).mpr ⟨a,section_read.2 ..⟩
  simpa only [rotate_assemble,mul_one] using (MulAction.mem_fixedPoints.mp h g)

lemma quotient_reconstruction :
    let f : C(StdSimplex ℝ ι × (ι → Circle), ℙ ℂ (ι → ℂ)) := ⟨_,continuous_assemble⟩
    ∃ e : Quotient (Setoid.ker f) ≃ₜ ℙ ℂ (ι → ℂ), ∀ u, e (Quotient.mk _ u) = assemble u.1 u.2 := by
  intro f; exact ⟨IsQuotientMap.homeomorph (f := f) reconstruction.1,fun _ => rfl⟩

end Topology.ProjectiveTorus
