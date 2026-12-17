/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.CompatibleLeadingCycleLifts

/-!
# Original total homology grades from compatible leading-cycle lifts

Let $Z$ be the original total-cycle module, $D$ the original total boundaries and
$T$ the next-filtration cycles. The actual homology filtration step is
$Z/D$, with next step $(D+T)/D$. An original leading projection $p:Z\to L$
followed by quotienting by original incoming boundary classes $B\subseteq L$
is surjective under the actual compatible-window lifting condition.
The kernel is identified by two explicit original representative conditions:
original boundaries and next-filtration cycles have boundary leading classes,
and any cycle with boundary leading class is a sum of one of each.
The native first and third isomorphism theorems then identify the actual
successive homology quotient with $L/B$.

No expected graded isomorphism or convergence result is a hypothesis.

Source: derived here.
-/

@[expose] public noncomputable section

open LinearMap

namespace Submodule

variable {R : Type*} [Ring R]
  {Z E : Type*} [AddCommGroup Z] [Module R Z] [AddCommGroup E] [Module R E]
  (p : Z →ₗ[R] E) (L : Submodule R E) (hp : ∀ z : Z, p z ∈ L)
  (B : Submodule R L) (D T : Submodule R Z)

local notation "pL" => LinearMap.originalLeadingCycleMap p L hp
local notation "pB" => LinearMap.originalLeadingCycleQuotientMap p L hp B

/-- **Original boundaries and next-step cycles lie in the actual kernel.**
If original total boundaries and next-filtration cycles have leading coordinate
in the original incoming-boundary submodule $B$, then their sum lies in
$\ker(p_B)$.

Source: derived here. -/
lemma originalBoundaryNextStep_le_leadingKernel
    (hD : ∀ z ∈ D, pL z ∈ B) (hT : ∀ z ∈ T, pL z ∈ B) :
    D ⊔ T ≤ LinearMap.ker pB := by
  apply sup_le
  · intro z hz
    exact (LinearMap.originalLeadingCycleQuotientMap_mem_ker p L hp B z).2 (hD z hz)
  · intro z hz
    exact (LinearMap.originalLeadingCycleQuotientMap_mem_ker p L hp B z).2 (hT z hz)

/-- **Original boundary representative decomposition gives the reverse kernel
inclusion.** If any original cycle whose leading coordinate belongs to $B$ is a
sum of an original total boundary and a next-filtration cycle, then the actual
kernel lies in their sum. This is an explicit representative condition.

Source: derived here. -/
lemma originalLeadingKernel_le_boundaryNextStep
    (hdecompose : ∀ z : Z, pL z ∈ B →
      ∃ d ∈ D, ∃ t ∈ T, z = d + t) :
    LinearMap.ker pB ≤ D ⊔ T := by
  intro z hz
  obtain ⟨d, hd, t, ht, hzt⟩ := hdecompose z
    ((LinearMap.originalLeadingCycleQuotientMap_mem_ker p L hp B z).1 hz)
  rw [hzt]
  exact (D ⊔ T).add_mem (le_sup_left hd) (le_sup_right ht)

/-- **The exact original kernel is boundary plus next filtration.** The two
original representative conditions identify $\ker(p_B)$ with $D+T$; no desired
quotient isomorphism is assumed.

Source: derived here. -/
lemma originalLeadingKernel_eq_boundaryNextStep
    (hD : ∀ z ∈ D, pL z ∈ B) (hT : ∀ z ∈ T, pL z ∈ B)
    (hdecompose : ∀ z : Z, pL z ∈ B → ∃ d ∈ D, ∃ t ∈ T, z = d + t) :
    LinearMap.ker pB = D ⊔ T :=
  le_antisymm (originalLeadingKernel_le_boundaryNextStep p L hp B D T hdecompose)
    (originalBoundaryNextStep_le_leadingKernel p L hp B D T hD hT)

variable (W : ℕ → Type*) [∀ r, AddCommGroup (W r)] [∀ r, Module R (W r)]
  (bond : ∀ r, W (r + 1) →ₗ[R] W r) (lead : ∀ r, W r →ₗ[R] E)

/-- **Computed original cycle quotient comparison.** Compatible finite
representatives and their actual total-cycle lifts give surjectivity of $p_B$.
Original boundary/next-step decomposition gives its exact kernel. The resulting
map $Z/(D+T)\cong L/B$ retains the original leading-coordinate quotient.

Source: derived here. -/
def originalCycleBoundaryGradeIso
    (hfinite : ∀ e : L, ∃ w : ∀ r, W r,
      LinearMap.CompatibleLeadingRepresentatives W bond lead (e : E) w)
    (htotal : ∀ (e : L) (w : ∀ r, W r),
      LinearMap.CompatibleLeadingRepresentatives W bond lead (e : E) w →
        ∃ z : Z, p z = (e : E))
    (hD : ∀ z ∈ D, pL z ∈ B) (hT : ∀ z ∈ T, pL z ∈ B)
    (hdecompose : ∀ z : Z, pL z ∈ B → ∃ d ∈ D, ∃ t ∈ T, z = d + t) :
    (Z ⧸ (D ⊔ T)) ≃ₗ[R] L ⧸ B :=
  (Submodule.quotEquivOfEq _ _ (originalLeadingKernel_eq_boundaryNextStep p L hp B D T
    hD hT hdecompose).symm).trans
    (LinearMap.originalLeadingCycleQuotientIso_of_compatible_representatives
      p L hp W bond lead B hfinite htotal)

/-- **The actual successive original homology quotient.** The original homology
filtration step is $Z/D$ and its next step is the image of $D+T$ under the actual
quotient map $Z\to Z/D$.

Source: derived here. -/
abbrev OriginalHomologySuccessiveGrade := (Z ⧸ D) ⧸ (D ⊔ T).map D.mkQ

/-- **Computed comparison for the actual successive homology quotient.**
Native third-isomorphism comparison carries the original successive quotient to
$Z/(D+T)$, and the original-cycle comparison carries that quotient to $L/B$.
All maps come from the original quotient and leading projection.

Source: derived here. -/
def originalHomologySuccessiveGradeIso
    (hfinite : ∀ e : L, ∃ w : ∀ r, W r,
      LinearMap.CompatibleLeadingRepresentatives W bond lead (e : E) w)
    (htotal : ∀ (e : L) (w : ∀ r, W r),
      LinearMap.CompatibleLeadingRepresentatives W bond lead (e : E) w →
        ∃ z : Z, p z = (e : E))
    (hD : ∀ z ∈ D, pL z ∈ B) (hT : ∀ z ∈ T, pL z ∈ B)
    (hdecompose : ∀ z : Z, pL z ∈ B → ∃ d ∈ D, ∃ t ∈ T, z = d + t) :
    OriginalHomologySuccessiveGrade D T ≃ₗ[R] L ⧸ B :=
  (Submodule.quotientQuotientEquivQuotient D (D ⊔ T) le_sup_left).trans
    (originalCycleBoundaryGradeIso p L hp B D T W bond lead hfinite htotal hD hT hdecompose)

/-- **Successive homology grade from actual finite-window lifts.** In addition
to the original boundary representative conditions, assume every surviving
leading coordinate has a compatible finite family, and every such family is
realized by the actual original total projections $\mathrm{cut}_r$. This stronger
coordinate-lifting hypothesis supplies the original-cycle map surjectivity and
therefore the actual successive homology quotient comparison.

Source: derived here. -/
def originalHomologySuccessiveGradeIso_of_actual_window_lifts
    (cut : ∀ r, Z →ₗ[R] W r) (hcut : ∀ r z, lead r (cut r z) = p z)
    (hfinite : ∀ e : L, ∃ w : ∀ r, W r,
      LinearMap.CompatibleLeadingRepresentatives W bond lead (e : E) w)
    (hlift : ∀ (e : L) (w : ∀ r, W r),
      LinearMap.CompatibleLeadingRepresentatives W bond lead (e : E) w →
        ∃ z : Z, ∀ r, cut r z = w r)
    (hD : ∀ z ∈ D, pL z ∈ B) (hT : ∀ z ∈ T, pL z ∈ B)
    (hdecompose : ∀ z : Z, pL z ∈ B → ∃ d ∈ D, ∃ t ∈ T, z = d + t) :
    OriginalHomologySuccessiveGrade D T ≃ₗ[R] L ⧸ B := by
  apply originalHomologySuccessiveGradeIso p L hp B D T W bond lead hfinite
  · intro e w hw
    obtain ⟨z, hz⟩ := hlift e w hw
    refine ⟨z, ?_⟩
    calc
      p z = lead 0 (cut 0 z) := (hcut 0 z).symm
      _ = lead 0 (w 0) := by rw [hz 0]
      _ = (e : E) := hw.2 0
  · exact hD
  · exact hT
  · exact hdecompose

end Submodule
