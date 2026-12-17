/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.DirectSumShiftWindowComplex
public import MathlibExt.Algebra.Homology.CyclicModuleHomology
meta import Lean.Elab.Tactic.Omega

/-!
# Native degree-zero homology of the original finite shift windows

The original length-$N$ cochain complex has only the differential
$\partial_N:V^{N+1}\to V^N$. The explicit recursive section of this
map lifts every actual degree-zero cycle to an original lower vector.
Consequently the native degree-zero homology is zero for every finite
window, including the window with empty upper term.

The proof uses the native cycle inclusion and its injectivity, the actual
finite differential readout, and the canonical homology class map. No
comparison with an expected homology object is a hypothesis.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace CochainComplex.NegativeCyclic

variable (k : Type u) [CommRing k]

/-- **Actual lower lift of an original finite-window cycle.**

For a native cycle $z$ in degree zero, read its original upper vector
$y$, apply the explicit finite section $\sigma_N$, and transport this
lower vector to the original degree-minus-one term. Its differential is
the original underlying cycle inclusion $i(z)$.

Source: derived here. -/
theorem directSumShiftWindowCycleZero_boundary (N : ℕ)
    (z : (directSumShiftWindowComplex k N).cycles 0) :
    ∃ x : (directSumShiftWindowComplex k N).X (-1),
      (directSumShiftWindowComplex k N).d (-1) 0 x =
        (directSumShiftWindowComplex k N).iCycles 0 z := by
  let K := directSumShiftWindowComplex k N
  let y := (directSumShiftWindowUpperIso k N).hom (K.iCycles 0 z)
  let x := (directSumShiftWindowLowerIso k N).inv (directSumShiftWindowSection k N y)
  refine ⟨x, ?_⟩
  apply (ModuleCat.mono_iff_injective (directSumShiftWindowUpperIso k N).hom).1
    (by infer_instance)
  have h := congrArg (fun f => f (directSumShiftWindowSection k N y))
    (directSumShiftWindowComplex_d_readout k N)
  change (directSumShiftWindowUpperIso k N).hom (K.d (-1) 0 x) =
    directSumShiftWindowDifferential k N (directSumShiftWindowSection k N y) at h
  rw [h, directSumShiftWindowSection_rightInverse]

/-- **Every original finite-window degree-zero class is zero.**

The native homology class of every degree-zero cycle vanishes, because
the explicit finite section gives an actual boundary in the original
window complex.

Source: derived here. -/
theorem directSumShiftWindowHomologyZero_cycleClass (N : ℕ)
    (z : (directSumShiftWindowComplex k N).cycles 0) :
    (directSumShiftWindowComplex k N).homologyπ 0 z = 0 := by
  let K := directSumShiftWindowComplex k N
  obtain ⟨x, hx⟩ := directSumShiftWindowCycleZero_boundary k N z
  have hz : K.toCycles (-1) 0 x = z := by
    apply K.moduleCat_iCycles_injective 0
    rw [K.moduleCat_iCycles_toCycles_apply]
    exact hx
  rw [← hz, ← ModuleCat.comp_apply, K.toCycles_comp_homologyπ]
  rfl

/-- **Native vanishing of original finite-window degree-zero homology.**

For every $N$, the actual native module $H^0(K_N)$ is zero. The proof
uses surjectivity of the canonical class map and the explicit boundary
lift above; no infinite-product exactness or Mittag--Leffler assumption
enters this finite statement.

Source: derived here. -/
theorem directSumShiftWindowHomologyZero_isZero (N : ℕ) :
    IsZero ((directSumShiftWindowComplex k N).homology 0) := by
  apply (IsZero.iff_id_eq_zero _).2
  ext z
  obtain ⟨x, rfl⟩ :=
    (directSumShiftWindowComplex k N).moduleCat_homologyπ_surjective 0 z
  exact directSumShiftWindowHomologyZero_cycleClass k N x

end CochainComplex.NegativeCyclic
