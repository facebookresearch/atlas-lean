/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ToricSteadyStates
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Type 1 complex-linear invariants

A steady state's vector of complex monomials lies in the kernel of the complex-to-species rate
map. A type 1 invariant annihilates the projection of that entire kernel onto the chosen complexes,
not just those vectors in it that arise from steady states.
-/

@[expose] public section

namespace Domains.Biology.SystemsBiology.ComplexLinearInvariants

open Matrix WantedExt.Biology.Biophysics.ToricSteadyStatesWanted

variable {C S I J : Type*} [Fintype C] {y : C → S → ℕ} {κ : C → C → ℝ}

/-- For finitely many complexes with exponent vectors `y` and real rate matrix `κ`, given an
injection `e` selecting complexes and a basis `b` of the kernel of the rate map `M = Y L`,
the restricted kernel matrix has entry `B' i j = (b j) (e i)`.

Sources: Karp, Pérez Millán, Dasgupta, Dickenstein and Gunawardena, “Complex-linear invariants
of biochemical networks”, J. Theor. Biol. 311 (2012), §2.3, doi:10.1016/j.jtbi.2012.07.004. -/
noncomputable def restrictedKernelMatrix (e : I ↪ C) (b : Module.Basis J ℝ (LinearMap.ker (sigmaMap y κ))) :
    Matrix I J ℝ := Matrix.of fun i j => (b j : C → ℝ) (e i)

/-- For finitely many complexes with exponent vectors `y`, real rate matrix `κ`, a finite
selection of distinct complexes `e`, and a basis `b` of the kernel of `M = Y L`, the space of
coefficients of type 1 invariants is the left kernel `{a | a B' = 0}` of the restricted matrix.

Sources: Karp, Pérez Millán, Dasgupta, Dickenstein and Gunawardena, “Complex-linear invariants
of biochemical networks”, J. Theor. Biol. 311 (2012), §2.3, doi:10.1016/j.jtbi.2012.07.004. -/
noncomputable def typeOneSpace [Fintype I] (e : I ↪ C)
    (b : Module.Basis J ℝ (LinearMap.ker (sigmaMap y κ))) : Submodule ℝ (I → ℝ) :=
  (restrictedKernelMatrix e b).vecMulLinear.ker

/-- For finitely many complexes with exponent vectors `y`, real rate matrix `κ`, a finite
selection `e` of distinct complexes, and a finite basis `b` of the kernel of the rate map,
the type 1 invariant space on the selected complexes has dimension `card I - rank B'`.

Sources: Karp, Pérez Millán, Dasgupta, Dickenstein and Gunawardena, “Complex-linear invariants
of biochemical networks”, Proposition 1, doi:10.1016/j.jtbi.2012.07.004. -/
theorem finrank_typeOneSpace [Fintype I] [Fintype J] (e : I ↪ C)
    (b : Module.Basis J ℝ (LinearMap.ker (sigmaMap y κ))) :
    Module.finrank ℝ (typeOneSpace e b) = Fintype.card I - (restrictedKernelMatrix e b).rank := by
  let B := restrictedKernelMatrix e b
  have h := B.transpose.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Matrix.rank_transpose, Matrix.mulVecLin_transpose,
    Module.finrank_fintype_fun_eq_card] at h
  change Module.finrank ℝ B.vecMulLinear.ker = Fintype.card I - B.rank
  omega

/-- For finite complexes and species with exponent vectors `y` and real rates `κ`, let `e`
select distinct complexes, `b` be a finite basis of the rate map's kernel and `a` belong to the
associated type 1 invariant space. At any real steady state `x`, the sum of the selected complex
monomials with coefficients `a` vanishes. Positivity is not needed for this implication.

Sources: Karp, Pérez Millán, Dasgupta, Dickenstein and Gunawardena, “Complex-linear invariants
of biochemical networks”, §2.2–2.3, doi:10.1016/j.jtbi.2012.07.004. -/
theorem typeOne_vanishes_at_steadyState [Fintype I] [Finite J] [Fintype S] (e : I ↪ C)
    (b : Module.Basis J ℝ (LinearMap.ker (sigmaMap y κ))) {a : I → ℝ}
    (ha : a ∈ typeOneSpace e b) {x : S → ℝ} (hx : massActionField y κ x = 0) :
    a ⬝ᵥ (fun i => ∏ s, x s ^ y (e i) s) = 0 := by
  classical
  letI := Fintype.ofFinite J
  rw [massActionField_eq_sigmaMap, ← LinearMap.mem_ker] at hx
  let w : LinearMap.ker (sigmaMap y κ) := ⟨_, hx⟩
  let B := restrictedKernelMatrix e b
  have he : (fun i => ∏ s, x s ^ y (e i) s) = B *ᵥ (b.repr w) := by
    funext i
    have h := congrArg (fun v : LinearMap.ker (sigmaMap y κ) => (v : C → ℝ) (e i)) (b.sum_repr w)
    change (∏ s, x s ^ y (e i) s) = ∑ j, (b j : C → ℝ) (e i) * b.repr w j
    change ((↑(∑ j, b.repr w j • b j) : C → ℝ) (e i)) = (∏ s, x s ^ y (e i) s) at h
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    simpa only [mul_comm] using h.symm
  change a ᵥ* B = 0 at ha
  rw [he, Matrix.dotProduct_mulVec, ha, zero_dotProduct]

end Domains.Biology.SystemsBiology.ComplexLinearInvariants
