/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Geometry.Manifold.Algebra.SMul
public import MathlibExt.Geometry.Manifold.SmoothHomotopy

/-!
# Tests for smooth homotopies

Straight-line homotopies between maps into a vector space (smooth and of order `0`), relative to
the set where the two maps agree; reflexivity and the equivalence relation; a negative example; a
homotopy that is only smooth near `ℝ × [0, 1]`; and the passage to continuous homotopies.
-/

@[expose] public section

open Set
open scoped Manifold ContDiff

namespace MathlibExtTest.Geometry.Manifold.SmoothHomotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For any order `n` (including `0`), any two `Cⁿ` maps into a vector space are `Cⁿ`-homotopic,
relative to the set where they agree, through the straight-line homotopy
`(x, t) ↦ (1 - t) • f x + t • g x`. -/
theorem straightLine {n : WithTop ℕ∞} {f g : M → F} (hf : ContMDiff I 𝓘(ℝ, F) n f)
    (hg : ContMDiff I 𝓘(ℝ, F) n g) :
    Manifold.ContMDiffHomotopicRel I 𝓘(ℝ, F) n f g {x | f x = g x} := by
  refine ⟨fun p ↦ (1 - p.2) • f p.1 + p.2 • g p.1, ?_, fun x ↦ by simp, fun x ↦ by simp,
    fun a (ha : f a = g a) t ↦ ?_⟩
  · have h1 : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) n fun p : M × ℝ ↦ 1 - p.2 :=
      (contDiff_const.sub contDiff_id : ContDiff ℝ n fun t : ℝ ↦ 1 - t).contMDiff.comp
        contMDiff_snd
    exact (h1.smul (hf.comp contMDiff_fst)).add (contMDiff_snd.smul (hg.comp contMDiff_fst))
  · simp only [← ha]
    rw [← add_smul, sub_add_cancel, one_smul]

-- Reflexivity, used directly.
example {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (A : Set M) :
    Manifold.ContMDiffHomotopicRel I 𝓘(ℝ, F) ∞ f f A :=
  .refl hf A

-- The relation on smooth maps `M → F` relative to a set is an equivalence relation.
example (A : Set M) :
    Equivalence fun f g : C^∞⟮I, M; 𝓘(ℝ, F), F⟯ ↦
      Manifold.ContMDiffHomotopicRel I 𝓘(ℝ, F) ∞ f g A :=
  Manifold.contMDiffHomotopicRel_equivalence I 𝓘(ℝ, F) ⊤ A

-- Two smooth maps `ℝ → ℝ`, `x ↦ x ^ 2` and `x ↦ x`, agree on `{0, 1}`; the straight-line
-- homotopy between them, composed with its reverse, is a smooth homotopy from `x ↦ x ^ 2` to
-- itself relative to `{0, 1}`.
example : Manifold.ContMDiffHomotopicRel 𝓘(ℝ) 𝓘(ℝ) ∞ (fun x : ℝ ↦ x ^ 2) (fun x ↦ x ^ 2)
    {x : ℝ | x ^ 2 = x} := by
  have h : Manifold.ContMDiffHomotopicRel 𝓘(ℝ) 𝓘(ℝ) ∞ (fun x : ℝ ↦ x ^ 2) id
      {x : ℝ | x ^ 2 = x} :=
    straightLine (contDiff_id.pow 2).contMDiff contMDiff_id
  exact h.trans h.symm

-- Order `0`: continuous maps `ℝ → ℝ`, with the straight-line homotopy.
example {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Manifold.ContMDiffHomotopicRel 𝓘(ℝ) 𝓘(ℝ) 0 f g {x | f x = g x} :=
  straightLine (contMDiff_zero_iff.mpr hf) (contMDiff_zero_iff.mpr hg)

-- A negative example: the constant maps `0` and `1` on `ℝ` are not homotopic relative to `{0}`,
-- since a homotopy relative to a set keeps the two ends equal on it (`eqOn`).
example : ¬ Manifold.ContMDiffHomotopicRel 𝓘(ℝ) 𝓘(ℝ) ∞ (fun _ : ℝ ↦ (0 : ℝ)) (fun _ ↦ 1)
    {0} := fun h ↦ by
  simpa using h.eqOn (mem_singleton (0 : ℝ))

-- A homotopy that is only smooth near `ℝ × [0, 1]`: `(x, t) ↦ x / (2 - t)` is smooth on the open
-- set `{t < 2}` and joins `x ↦ x / 2` to `id`, relative to `{0}`.
example : Manifold.ContMDiffHomotopicRel 𝓘(ℝ) 𝓘(ℝ) ∞ (fun x : ℝ ↦ x / 2) id {0} := by
  refine .of_contMDiffOn (F := fun p : ℝ × ℝ ↦ p.1 / (2 - p.2)) (U := {p | p.2 < 2})
    (isOpen_lt continuous_snd continuous_const) (fun p hp ↦ ?_) ?_ (fun x ↦ by simp)
    (fun x ↦ by norm_num) (fun a ha t _ ↦ by simp [mem_singleton_iff.mp ha])
  · show p.2 < 2
    linarith [hp.2.2]
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    refine ContDiffOn.contMDiffOn ?_
    exact contDiffOn_fst.div (contDiffOn_const.sub contDiffOn_snd) fun p hp ↦ by
      have : p.2 < 2 := hp
      linarith

-- Conversely, a smooth homotopy is in particular smooth on an open set containing `M × [0, 1]`.
example {f g : M → F} {A : Set M} (h : Manifold.ContMDiffHomotopicRel I 𝓘(ℝ, F) ∞ f g A) :
    ∃ H : M × ℝ → F, ∃ U : Set (M × ℝ), IsOpen U ∧ univ ×ˢ Icc (0 : ℝ) 1 ⊆ U ∧
      ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ H U ∧ (∀ x, H (x, 0) = f x) ∧ (∀ x, H (x, 1) = g x) ∧
        ∀ a ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, H (a, t) = f a :=
  Manifold.contMDiffHomotopicRel_iff_exists_contMDiffOn.mp h

-- A smooth homotopy gives a continuous homotopy relative to the same set.
example {f g : M → F} (h : Manifold.ContMDiffHomotopicRel I 𝓘(ℝ, F) ∞ f g (∅ : Set M)) :
    Nonempty (ContinuousMap.Homotopy ⟨f, h.contMDiff_left.continuous⟩
      ⟨g, h.contMDiff_right.continuous⟩) :=
  h.nonempty_homotopyRel.map fun H ↦ H.toHomotopy

end MathlibExtTest.Geometry.Manifold.SmoothHomotopy
