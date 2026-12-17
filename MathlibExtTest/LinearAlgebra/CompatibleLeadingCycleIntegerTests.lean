/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.OriginalCycleHomologyGradeComparison
import Mathlib.Tactic

/-!
# Actual integer compatible representatives and leading quotient classes

Take original cycles $Z=\mathbb Z\times\mathbb Z$ with leading coordinate the
first factor. Each finite window is the same actual pair, with identity bonding,
so a compatible family is realized by its depth-zero pair. The original leading
boundary submodule is $3\mathbb Z$. The quotient reader is surjective and
kills the original triple-boundary and next-coordinate cycles. These are a
positive lifting control, not a claimed original CE construction.

Source: derived here.
-/

@[expose] public noncomputable section

namespace CompatibleLeadingCycleInteger

/-- **Original total-cycle module.** Use $Z=\mathbb Z\times\mathbb Z$.

Source: derived here. -/
abbrev Z := ℤ × ℤ
/-- **Original leading-coordinate module.** Use $E=\mathbb Z$.

Source: derived here. -/
abbrev E := ℤ

/-- **Original leading projection.** The actual map is $(a,b)\mapsto a$.

Source: derived here. -/
def leading : Z →ₗ[ℤ] E := LinearMap.fst ℤ ℤ ℤ
/-- **All surviving leading coordinates.** Use $L=\top\subseteq E$.

Source: derived here. -/
abbrev L : Submodule ℤ E := ⊤
/-- **The original projection takes values in $L$.** Every integer lies in $\top$.

Source: derived here. -/
def values : ∀ z : Z, leading z ∈ L := fun _ => trivial
/-- **Actual finite-window representative module.** At every depth, $W_r=Z$.

Source: derived here. -/
abbrev W (_ : ℕ) := Z
/-- **Actual window bonding.** Each map $W_{r+1}\to W_r$ is the identity.

Source: derived here. -/
def bonding (r : ℕ) : W (r + 1) →ₗ[ℤ] W r := LinearMap.id
/-- **Original finite leading coordinate.** Every $W_r\to E$ is $(a,b)\mapsto a$.

Source: derived here. -/
def windowLeading (r : ℕ) : W r →ₗ[ℤ] E := leading
/-- **Actual total-to-window cut.** Every map $Z\to W_r$ is the identity.

Source: derived here. -/
def cut (r : ℕ) : Z →ₗ[ℤ] W r := LinearMap.id

/-- **Every original leading coordinate has compatible actual representatives.**
The constant family $(e,0)$ satisfies the identity bonding and original leading
projection at every finite depth.

Source: derived here. -/
lemma finite_representatives (e : L) : ∃ w : ∀ r, W r,
    LinearMap.CompatibleLeadingRepresentatives W bonding windowLeading (e : E) w := by
  refine ⟨fun _ => ((e : ℤ), 0), ?_⟩
  constructor
  · intro r
    rfl
  · intro r
    rfl

/-- **Every actual compatible family lifts to the original pair.** Identity
bonding makes the family constant. Its depth-zero value is an actual original
cycle realizing every original finite cut.

Source: derived here. -/
lemma actual_family_lift (e : L) (w : ∀ r, W r)
    (hw : LinearMap.CompatibleLeadingRepresentatives W bonding windowLeading (e : E) w) :
    ∃ z : Z, ∀ r, cut r z = w r := by
  refine ⟨w 0, ?_⟩
  intro r
  change w 0 = w r
  induction r with
  | zero => rfl
  | succ r ih => exact ih.trans (hw.1 r).symm

/-- **The actual total projection retains its original leading coordinate.**
Each cut is the identity on the original pair, so the coordinate condition is
proved by the original concrete maps.

Source: derived here. -/
lemma cut_leading : ∀ r z, windowLeading r (cut r z) = leading z := by
  intro r z
  rfl

/-- **The original leading-cycle map is onto.** The actual compatible family
and total-cut lifting proofs establish the new criterion on these concrete
integer modules.

Source: derived here. -/
lemma leading_surjective :
    Function.Surjective (LinearMap.originalLeadingCycleMap leading L values) :=
  LinearMap.originalLeadingCycleMap_surjective_of_actual_window_lifts
    leading L values W bonding windowLeading cut cut_leading finite_representatives
      actual_family_lift

/-- **Original incoming-boundary classes.** Use actual triples in the leading
integer module, as the span of the original class three.

Source: derived here. -/
def B : Submodule ℤ L := Submodule.span ℤ {⟨3, trivial⟩}

/-- **The actual quotient reader is surjective.** The original compatible
representatives remain sufficient after quotienting by the actual triple
boundary classes.

Source: derived here. -/
lemma quotient_surjective :
    Function.Surjective (LinearMap.originalLeadingCycleQuotientMap leading L values B) := by
  intro q
  obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective q
  obtain ⟨z, hz⟩ := leading_surjective e
  exact ⟨z, by simp only [LinearMap.originalLeadingCycleQuotientMap_apply, hz]⟩

/-- **The original triple-boundary cycle maps to zero.** The actual pair $(3,0)$
has its original leading value in the specified boundary submodule.

Source: derived here. -/
lemma triple_boundary_zero :
    LinearMap.originalLeadingCycleQuotientMap leading L values B (3, 0) = 0 := by
  rw [LinearMap.originalLeadingCycleQuotientMap_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (by rfl)

/-- **The original second coordinate is invisible to the leading quotient.**
The actual cycle $(0,1)$ has zero original leading coordinate, without changing
its original total-cycle value.

Source: derived here. -/
lemma next_coordinate_zero :
    LinearMap.originalLeadingCycleQuotientMap leading L values B (0, 1) = 0 := by
  rw [LinearMap.originalLeadingCycleQuotientMap_apply]
  change Submodule.Quotient.mk (0 : L) = 0
  rfl

end CompatibleLeadingCycleInteger
