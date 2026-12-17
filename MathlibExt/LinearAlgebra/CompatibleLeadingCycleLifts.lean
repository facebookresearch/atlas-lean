/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Compatible finite representatives and original leading-cycle quotients

Let $Z$ be the module of original total cycles and let $E$ be an original
leading-cycle ambient module. The original projection $p:Z\to E$ takes values
in the submodule $L$ of classes surviving every finite window. Each window has
an actual representative module $W_r$, a bonding map and a leading projection.
If every element of $L$ has a compatible family of window representatives, and
such families lift to original total cycles with the same leading coordinate,
then the actual leading-cycle map is surjective. Quotienting by original
boundary classes gives the corresponding first-isomorphism comparison.

The hypotheses describe finite representatives and their actual coordinates;
no graded isomorphism, convergence or vanishing connecting map is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

namespace LinearMap

variable {R : Type*} [Ring R]
  {Z E : Type*} [AddCommGroup Z] [Module R Z] [AddCommGroup E] [Module R E]
  (p : Z →ₗ[R] E) (L : Submodule R E) (hp : ∀ z : Z, p z ∈ L)
  (W : ℕ → Type*) [∀ r, AddCommGroup (W r)] [∀ r, Module R (W r)]
  (bond : ∀ r, W (r + 1) →ₗ[R] W r) (lead : ∀ r, W r →ₗ[R] E)

/-- **An actual compatible family of finite representatives.** The family
retains its original window values, satisfies the actual bonding equations,
and has the same specified original leading coordinate at every finite depth.

Source: derived here. -/
def CompatibleLeadingRepresentatives (e : E) (w : ∀ r, W r) : Prop :=
  (∀ r, bond r (w (r + 1)) = w r) ∧ (∀ r, lead r (w r) = e)

/-- **The actual original leading-cycle map.** Restrict the original projection
$p$ to the genuine submodule $L$ containing its values. Its underlying value is
still the original leading coordinate.

Source: derived here. -/
def originalLeadingCycleMap : Z →ₗ[R] L := p.codRestrict L hp

/-- **Surjectivity from compatible finite representatives.** Assume each
$e\in L$ has an actual compatible family $w_r$, and each such family lifts to an
original total cycle $z$ with $p(z)=e$. Then the original leading-cycle map is
surjective. These are explicit representative-lifting hypotheses.

Source: derived here. -/
lemma originalLeadingCycleMap_surjective_of_compatible_representatives
    (hfinite : ∀ e : L, ∃ w : ∀ r, W r,
      CompatibleLeadingRepresentatives W bond lead (e : E) w)
    (htotal : ∀ (e : L) (w : ∀ r, W r),
      CompatibleLeadingRepresentatives W bond lead (e : E) w → ∃ z : Z, p z = (e : E)) :
    Function.Surjective (originalLeadingCycleMap p L hp) := by
  intro e
  obtain ⟨w, hw⟩ := hfinite e
  obtain ⟨z, hz⟩ := htotal e w hw
  refine ⟨z, ?_⟩
  apply Subtype.ext
  exact hz

/-- **Original total-to-window projections.** Each actual original cycle $z$
projects to its finite-window representative through $\mathrm{cut}_r$, whose
leading coordinate is still exactly $p(z)$.

Source: derived here. -/
lemma originalLeadingCycleMap_surjective_of_actual_window_lifts
    (cut : ∀ r, Z →ₗ[R] W r) (hcut : ∀ r z, lead r (cut r z) = p z)
    (hfinite : ∀ e : L, ∃ w : ∀ r, W r,
      CompatibleLeadingRepresentatives W bond lead (e : E) w)
    (hlift : ∀ (e : L) (w : ∀ r, W r),
      CompatibleLeadingRepresentatives W bond lead (e : E) w →
        ∃ z : Z, ∀ r, cut r z = w r) :
    Function.Surjective (originalLeadingCycleMap p L hp) := by
  apply originalLeadingCycleMap_surjective_of_compatible_representatives p L hp W bond lead hfinite
  intro e w hw
  obtain ⟨z, hz⟩ := hlift e w hw
  refine ⟨z, ?_⟩
  calc
    p z = lead 0 (cut 0 z) := (hcut 0 z).symm
    _ = lead 0 (w 0) := by rw [hz 0]
    _ = (e : E) := hw.2 0

variable (B : Submodule R L)

/-- **The actual map to the surviving-cycle quotient.** Compose the original
leading projection with the quotient by the specified original boundary
submodule $B\subseteq L$.

Source: derived here. -/
def originalLeadingCycleQuotientMap : Z →ₗ[R] L ⧸ B :=
  B.mkQ.comp (originalLeadingCycleMap p L hp)

/-- **The quotient reader retains the original coordinate.** For an actual
original total cycle $z$, its quotient value is the class of its original
leading coordinate in $L/B$.

Source: derived here. -/
@[simp]
lemma originalLeadingCycleQuotientMap_apply (z : Z) :
    originalLeadingCycleQuotientMap p L hp B z =
      Submodule.Quotient.mk (originalLeadingCycleMap p L hp z) := rfl

/-- **Surjectivity of the original surviving-cycle quotient map.** The explicit
compatible-representative hypotheses remain sufficient after quotienting by
original boundaries, since the native quotient map is surjective.

Source: derived here. -/
lemma originalLeadingCycleQuotientMap_surjective_of_compatible_representatives
    (hfinite : ∀ e : L, ∃ w : ∀ r, W r,
      CompatibleLeadingRepresentatives W bond lead (e : E) w)
    (htotal : ∀ (e : L) (w : ∀ r, W r),
      CompatibleLeadingRepresentatives W bond lead (e : E) w → ∃ z : Z, p z = (e : E)) :
    Function.Surjective (originalLeadingCycleQuotientMap p L hp B) := by
  intro q
  obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective q
  obtain ⟨z, hz⟩ := originalLeadingCycleMap_surjective_of_compatible_representatives
    p L hp W bond lead hfinite htotal e
  exact ⟨z, by simp only [originalLeadingCycleQuotientMap_apply, hz]⟩

/-- **The actual kernel consists of original cycles with boundary leading
coordinate.** This is an exact description using the original projection and
original boundary submodule, rather than an expected graded quotient equality.

Source: derived here. -/
lemma originalLeadingCycleQuotientMap_mem_ker (z : Z) :
    z ∈ ker (originalLeadingCycleQuotientMap p L hp B) ↔
      originalLeadingCycleMap p L hp z ∈ B := by
  rw [LinearMap.mem_ker, originalLeadingCycleQuotientMap_apply, Submodule.Quotient.mk_eq_zero]

/-- **Computed quotient of original total cycles.** The native first
isomorphism theorem, with surjectivity earned from compatible representatives,
identifies $Z/\ker(p_B)$ with the actual surviving-cycle quotient $L/B$.
No target isomorphism is supplied as a hypothesis.

Source: derived here. -/
def originalLeadingCycleQuotientIso_of_compatible_representatives
    (hfinite : ∀ e : L, ∃ w : ∀ r, W r,
      CompatibleLeadingRepresentatives W bond lead (e : E) w)
    (htotal : ∀ (e : L) (w : ∀ r, W r),
      CompatibleLeadingRepresentatives W bond lead (e : E) w → ∃ z : Z, p z = (e : E)) :
    (Z ⧸ ker (originalLeadingCycleQuotientMap p L hp B)) ≃ₗ[R] L ⧸ B :=
  (originalLeadingCycleQuotientMap p L hp B).quotKerEquivOfSurjective
    (originalLeadingCycleQuotientMap_surjective_of_compatible_representatives
      p L hp W bond lead B hfinite htotal)

/-- **The computed quotient comparison retains original leading classes.**
The class of an original total cycle $z$ is sent to its original leading class
modulo $B$, with no replacement representative map.

Source: derived here. -/
lemma originalLeadingCycleQuotientIso_apply
    (hfinite : ∀ e : L, ∃ w : ∀ r, W r,
      CompatibleLeadingRepresentatives W bond lead (e : E) w)
    (htotal : ∀ (e : L) (w : ∀ r, W r),
      CompatibleLeadingRepresentatives W bond lead (e : E) w → ∃ z : Z, p z = (e : E))
    (z : Z) :
    originalLeadingCycleQuotientIso_of_compatible_representatives
        p L hp W bond lead B hfinite htotal (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (originalLeadingCycleMap p L hp z) := rfl

end LinearMap
