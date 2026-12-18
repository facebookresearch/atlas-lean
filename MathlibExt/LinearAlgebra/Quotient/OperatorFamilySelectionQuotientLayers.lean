/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.OperatorFamilyNativeQuotientComposition

/-!
# Forgetting and refining actual simultaneous operator-kernel equations

Selecting a subfamily of actual endomorphisms weakens the common-kernel equations
and gives the precise containment needed for the native quotient map. A
surjective selector retains all equations, so its quotient comparison is an
actual identity-induced isomorphism. Empty source or target families are handled
by the same native intersections and explicit containment, not by special models.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExt.RelationKernelLattice

universe uR vM uJ uK uL

variable {R : Type uR} [Ring R] {M : Type vM} [AddCommGroup M] [Module R M]
  {J : Type uJ} {K : Type uK} {L : Type uL}

/-- **An actual operator subfamily weakens the original simultaneous kernel equations.**
For a:J→End M and selector r:K→J, ⋂ⱼker(aⱼ)≤⋂ₖker(a_{r(k)}).
Every target equation is one of the original equations, even for empty families.
This is the exact containment for forgetting equations in the native quotient layer.

Source: derived here.
-/
theorem simultaneousKernel_le_selected (a : J → Module.End R M) (r : K → J) :
    (⨅ j, (a j).ker) ≤ ⨅ k, (a (r k)).ker := by
  intro x hx
  rw [Submodule.mem_iInf] at hx ⊢
  intro k
  exact hx (r k)

/-- **A surjective selector preserves every original simultaneous kernel equation.**
For a:J→End M and r:K→J surjective, ⋂ₖker(a_{r(k)})=⋂ⱼker(aⱼ).
The forward direction chooses a preimage of each original equation, and the
reverse is the actual subfamily containment; no finite-index premise is needed.

Source: derived here.
-/
theorem simultaneousKernel_selected_eq_of_surjective
    (a : J → Module.End R M) (r : K → J) (hr : Function.Surjective r) :
    (⨅ k, (a (r k)).ker) = ⨅ j, (a j).ker := by
  apply le_antisymm
  · intro x hx
    rw [Submodule.mem_iInf] at hx ⊢
    intro j
    obtain ⟨k, rfl⟩ := hr j
    exact hx k
  · exact simultaneousKernel_le_selected a r

/-- **Forgetting actual operator equations has the native original quotient representative.**
For a,r, use native mapQ along id_M and the earned selected-family containment.
The original class [x] maps to the same [x] modulo the selected common kernel.
No independent quotient transport is defined, and the necessary containment is explicit.

Source: derived here.
-/
theorem simultaneousKernel_forget_mapQ_mk (a : J → Module.End R M) (r : K → J)
    (x : M) :
    Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (a (r k)).ker) LinearMap.id
        (by simpa only [Submodule.comap_id] using simultaneousKernel_le_selected a r)
        (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := rfl

/-- **Actual operator selection composition gives the same native forgetful quotient map.**
For r:K→J,s:L→K, forgetting to r then to s equals forgetting directly to
r∘s. All maps are native mapQ along the original identity of M; their kernel
containments come from the selected-family equations, not an expected quotient relation.

Source: derived here.
-/
theorem simultaneousKernel_forget_mapQ_comp (a : J → Module.End R M)
    (r : K → J) (s : L → K) :
    (Submodule.mapQ (⨅ k, (a (r k)).ker) (⨅ l, (a (r (s l))).ker) LinearMap.id
      (by simpa only [Submodule.comap_id] using
        simultaneousKernel_le_selected (fun k => a (r k)) s)).comp
      (Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (a (r k)).ker) LinearMap.id
        (by simpa only [Submodule.comap_id] using simultaneousKernel_le_selected a r)) =
      Submodule.mapQ (⨅ j, (a j).ker) (⨅ l, (a (r (s l))).ker) LinearMap.id
        (by simpa only [Submodule.comap_id] using simultaneousKernel_le_selected a (r ∘ s)) := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := (⨅ j, (a j).ker).mkQ_surjective q
  rfl

/-- **Surjective family selection has an actual original quotient equivalence.**
For a,r,hr, the original selected kernel equals the full kernel. Native
Submodule.quotEquivOfEq gives M/⋂ker a≅M/⋂ker(a∘r), keeping every
original representative and operator equation, without an expected isomorphism premise.

Source: derived here.
-/
def simultaneousKernelSelectedQuotientIso (a : J → Module.End R M)
    (r : K → J) (hr : Function.Surjective r) :
    (M ⧸ (⨅ j, (a j).ker)) ≃ₗ[R] (M ⧸ (⨅ k, (a (r k)).ker)) :=
  Submodule.quotEquivOfEq _ _ (simultaneousKernel_selected_eq_of_surjective a r hr).symm

/-- **The actual surjective-selection quotient equivalence keeps the original class.**
For a,r,hr and x:M, the selected quotient equivalence maps [x] to [x].
This is the native equality-of-submodule quotient characteristic and retains
the original carrier without a new selector-dependent quotient model.

Source: derived here.
-/
@[simp]
theorem simultaneousKernelSelectedQuotientIso_mk (a : J → Module.End R M)
    (r : K → J) (hr : Function.Surjective r) (x : M) :
    simultaneousKernelSelectedQuotientIso a r hr (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk x := rfl

/-- **Surjective selection reflects the zero original quotient class.**
For a,r,hr, the original native forgetful quotient map sends [x] to zero
iff [x] was zero modulo the original full common kernel. This uses the exact
surjective-selection kernel equality, not a faithful coefficient functor assumption.

Source: derived here.
-/
theorem simultaneousKernel_forget_mapQ_zero_iff (a : J → Module.End R M)
    (r : K → J) (hr : Function.Surjective r) (x : M) :
    Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (a (r k)).ker) LinearMap.id
        (by simpa only [Submodule.comap_id] using simultaneousKernel_le_selected a r)
        (Submodule.Quotient.mk x) = 0 ↔
      (Submodule.Quotient.mk x : M ⧸ (⨅ j, (a j).ker)) = 0 := by
  change (Submodule.Quotient.mk x : M ⧸ (⨅ k, (a (r k)).ker)) = 0 ↔ _
  rw [Submodule.Quotient.eq_zero_iff_mem, Submodule.Quotient.eq_zero_iff_mem,
    simultaneousKernel_selected_eq_of_surjective a r hr]

end MathlibExt.RelationKernelLattice
