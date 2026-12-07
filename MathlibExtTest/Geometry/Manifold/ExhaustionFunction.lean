/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Geometry.Manifold.Instances.Real
public import MathlibExt.Geometry.Manifold.ExhaustionFunction

/-!
# Tests for smooth exhaustion functions and the extension lemma
-/

@[expose] public section

open Set
open scoped Manifold ContDiff

namespace MathlibExtTest.Geometry.Manifold.ExhaustionFunction

-- The real line carries a smooth positive exhaustion function.
example : ∃ f : ℝ → ℝ, ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f ∧ (∀ x, 0 < f x) ∧
    ∀ c : ℝ, IsCompact (f ⁻¹' Iic c) :=
  exists_contMDiff_pos_isCompact_preimage_Iic 𝓘(ℝ) ℝ

-- A second-countable manifold modelled on a finite-dimensional space is σ-compact, so the
-- theorem applies to it.
example {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ (∀ x, 0 < f x) ∧ ∀ c : ℝ, IsCompact (f ⁻¹' Iic c) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  exact exists_contMDiff_pos_isCompact_preimage_Iic I M

-- The absolute value on the closed half-line `[0, ∞)` extends to a smooth function on `ℝ`
-- supported in `(-1, ∞)`: near each point of the half-line, the identity is a local smooth
-- extension.
example : ∃ f' : ℝ → ℝ, ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f' ∧ EqOn f' (fun x : ℝ ↦ |x|) (Ici 0) ∧
    tsupport f' ⊆ Ioi (-1) :=
  exists_contMDiff_eqOn_tsupport_subset 𝓘(ℝ) (A := Ici (0 : ℝ)) (U := Ioi (-1 : ℝ))
    (f := fun x : ℝ ↦ |x|) isClosed_Ici isOpen_Ioi
    (fun x (hx : 0 ≤ x) ↦ show -1 < x by linarith)
    (fun _ _ ↦ ⟨univ, Filter.univ_mem, fun x : ℝ ↦ x, contMDiff_id.contMDiffOn,
      fun x hx ↦ (abs_of_nonneg (show 0 ≤ x from hx.2)).symm⟩)

-- Order `0` on a manifold with boundary, the interval `[0, 1]`: a continuous function
-- extends from a closed set to a continuous map with support in any open neighbourhood.
example {A U : Set (Icc (0 : ℝ) 1)} (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U)
    (f : Icc (0 : ℝ) 1 → ℝ) (hf : ContMDiff (𝓡∂ 1) 𝓘(ℝ) 0 f) :
    ∃ f' : Icc (0 : ℝ) 1 → ℝ, ContMDiff (𝓡∂ 1) 𝓘(ℝ) 0 f' ∧ EqOn f' f A ∧
      tsupport f' ⊆ U :=
  exists_contMDiff_eqOn_tsupport_subset (𝓡∂ 1) (n := 0) hA hU hAU
    (fun _ _ ↦ ⟨univ, Filter.univ_mem, f, hf.contMDiffOn, fun _ _ ↦ rfl⟩)

-- Edge case: on the empty set every function extends, with empty support.
example (f : ℝ → ℝ) : ∃ f' : ℝ → ℝ, ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 f' ∧ EqOn f' f ∅ ∧
    tsupport f' ⊆ ∅ :=
  exists_contMDiff_eqOn_tsupport_subset 𝓘(ℝ) (n := 2) isClosed_empty isOpen_empty
    (empty_subset _) (fun _ h ↦ h.elim)

end MathlibExtTest.Geometry.Manifold.ExhaustionFunction
