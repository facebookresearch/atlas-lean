/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Topology.Homotopy.Basic

import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth homotopies

Let `M` and `N` be manifolds over `ℝ` with models `I` and `I'`, and let `n ∈ ℕ∞ ∪ {ω}`. Two maps
`f g : M → N` are `Cⁿ`-homotopic relative to a set `A ⊆ M` (`Manifold.ContMDiffHomotopicRel`) if
there is a single `Cⁿ` map `H : M × ℝ → N`, for the product model `I.prod 𝓘(ℝ)`, with
`H (x, 0) = f x`, `H (x, 1) = g x` and `H (a, t) = f a` for all `a ∈ A` and all `t : ℝ`.

Another common definition only asks for a map `M × ℝ → N` that is `Cⁿ` on an open set containing
`M × [0, 1]`, has the same values at times `0` and `1`, and is fixed on `A × [0, 1]`. For `n ∈ ℕ∞`
the two definitions relate the same pairs of maps
(`Manifold.contMDiffHomotopicRel_iff_exists_contMDiffOn`): precomposing with
`(x, t) ↦ (x, Real.smoothTransition t)`, which takes values in `M × [0, 1]` and fixes the times
`0` and `1`, turns such a map into one that is `Cⁿ` on all of `M × ℝ` and fixed on `A` for all
times (`Manifold.ContMDiffHomotopicRel.of_contMDiffOn`).

The main result, `Manifold.contMDiffHomotopicRel_equivalence`, says that `Cⁿ`-homotopy relative
to `A` is an equivalence relation on `C^n⟮I, M; I', N⟯` for `n ∈ ℕ∞`. Transitivity reparametrises
time with `Real.smoothTransition`, so that the two homotopies are constant near the gluing time.
`Manifold.ContMDiffHomotopicRel.nonempty_homotopyRel` gives Mathlib's continuous
`ContinuousMap.HomotopyRel` by restricting time to `[0, 1]`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, Lemma 6.28.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set
open scoped Topology Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] (n : WithTop ℕ∞)

/-- Two maps `f g : M → N` are `Cⁿ`-homotopic relative to `A ⊆ M` if there is a `Cⁿ` map
`H : M × ℝ → N`, for the product model `I.prod 𝓘(ℝ)`, with `H (x, 0) = f x` and `H (x, 1) = g x`
for every `x : M`, and `H (a, t) = f a` for every `a ∈ A` and every `t : ℝ`. By
`Manifold.ContMDiffHomotopicRel.of_contMDiffOn`, for `n ∈ ℕ∞` it is enough to have such a map
that is `Cⁿ` on an open set containing `M × [0, 1]` and fixed on `A × [0, 1]`. -/
def ContMDiffHomotopicRel (f g : M → N) (A : Set M) : Prop :=
  ∃ F : M × ℝ → N, ContMDiff (I.prod 𝓘(ℝ)) I' n F ∧ (∀ x, F (x, 0) = f x) ∧
    (∀ x, F (x, 1) = g x) ∧ ∀ a ∈ A, ∀ t : ℝ, F (a, t) = f a

variable {I I' n}

namespace ContMDiffHomotopicRel

variable {A : Set M} {f g k : M → N}

/-- Reflexivity: a `Cⁿ` map `f : M → N` is `Cⁿ`-homotopic to itself relative to any `A ⊆ M`. -/
theorem refl (hf : ContMDiff I I' n f) (A : Set M) : ContMDiffHomotopicRel I I' n f f A :=
  ⟨fun p ↦ f p.1, hf.comp contMDiff_fst, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The end map of a `Cⁿ` homotopy agrees with its start map on the fixed set `A`. -/
theorem eqOn (h : ContMDiffHomotopicRel I I' n f g A) : EqOn g f A := fun a ha ↦ by
  obtain ⟨F, -, -, h1, hA⟩ := h
  rw [← h1 a, hA a ha 1]

/-- Symmetry: if `f` is `Cⁿ`-homotopic to `g` relative to `A`, then `g` is `Cⁿ`-homotopic to `f`
relative to `A`. -/
theorem symm (h : ContMDiffHomotopicRel I I' n f g A) : ContMDiffHomotopicRel I I' n g f A := by
  have hgf := h.eqOn
  obtain ⟨F, hF, h0, h1, hA⟩ := h
  refine ⟨fun p ↦ F (p.1, 1 - p.2),
    hF.comp (contMDiff_fst.prodMk
      ((contDiff_const.sub contDiff_id : ContDiff ℝ n fun t : ℝ ↦ 1 - t).contMDiff.comp
        contMDiff_snd)), fun x ↦ ?_,
    fun x ↦ ?_, fun a ha t ↦ ?_⟩
  · simp [h1 x]
  · simp [h0 x]
  · simp only [hA a ha, hgf ha]

/-- The start map of a `Cⁿ` homotopy is `Cⁿ`. -/
theorem contMDiff_left (h : ContMDiffHomotopicRel I I' n f g A) : ContMDiff I I' n f := by
  obtain ⟨F, hF, h0, -, -⟩ := h
  have := hF.comp (contMDiff_id.prodMk (contMDiff_const (c := (0 : ℝ))))
  simpa [Function.comp_def, h0] using this

/-- The end map of a `Cⁿ` homotopy is `Cⁿ`. -/
theorem contMDiff_right (h : ContMDiffHomotopicRel I I' n f g A) : ContMDiff I I' n g :=
  h.symm.contMDiff_left

/-- Transitivity: for `m ∈ ℕ∞`, if `f` is `Cᵐ`-homotopic to `g` and `g` to `k`, both relative to
`A`, then `f` is `Cᵐ`-homotopic to `k` relative to `A`. -/
theorem trans {m : ℕ∞} (h₁ : ContMDiffHomotopicRel I I' m f g A)
    (h₂ : ContMDiffHomotopicRel I I' m g k A) : ContMDiffHomotopicRel I I' m f k A := by
  have hg : ContMDiff I I' m g := h₁.contMDiff_right
  have hgf := h₁.eqOn
  obtain ⟨F₁, hF₁, h₁₀, h₁₁, h₁A⟩ := h₁
  obtain ⟨F₂, hF₂, h₂₀, h₂₁, h₂A⟩ := h₂
  set s := Real.smoothTransition
  have hs₁ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) m fun t ↦ s (4 * t) :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).contMDiff
  have hs₂ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) m fun t ↦ s (4 * t - 3) :=
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff
  -- reparametrised homotopies, constant equal to `g` near the gluing time `1 / 2`
  set G₁ : M × ℝ → N := fun p ↦ F₁ (p.1, s (4 * p.2))
  set G₂ : M × ℝ → N := fun p ↦ F₂ (p.1, s (4 * p.2 - 3))
  have hG₁ : ContMDiff (I.prod 𝓘(ℝ)) I' m G₁ :=
    hF₁.comp (contMDiff_fst.prodMk (hs₁.comp contMDiff_snd))
  have hG₂ : ContMDiff (I.prod 𝓘(ℝ)) I' m G₂ :=
    hF₂.comp (contMDiff_fst.prodMk (hs₂.comp contMDiff_snd))
  have hG₁g : ∀ p : M × ℝ, 1 / 4 ≤ p.2 → G₁ p = g p.1 := fun p hp ↦ by
    simp only [G₁, s, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * p.2), h₁₁]
  have hG₂g : ∀ p : M × ℝ, p.2 ≤ 3 / 4 → G₂ p = g p.1 := fun p hp ↦ by
    simp only [G₂, s, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * p.2 - 3 ≤ 0),
      h₂₀]
  refine ⟨fun p ↦ if p.2 ≤ 1 / 2 then G₁ p else G₂ p, fun p ↦ ?_, fun x ↦ ?_, fun x ↦ ?_,
    fun a ha t ↦ ?_⟩
  · rcases lt_trichotomy p.2 (1 / 2) with hp | hp | hp
    · refine hG₁.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hp] with q hq
      exact ite_eq_left (le_of_lt (show q.2 < 1 / 2 from hq))
    · refine (hg.comp contMDiff_fst).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
          (show (1 / 4 : ℝ) < p.2 by rw [hp]; norm_num),
        (isOpen_lt continuous_snd continuous_const).mem_nhds
          (show p.2 < (3 / 4 : ℝ) by rw [hp]; norm_num)] with q hq₁ hq₂
      split_ifs
      · exact hG₁g q (le_of_lt hq₁)
      · exact hG₂g q (le_of_lt hq₂)
    · refine hG₂.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hp] with q hq
      exact ite_eq_right (not_le.mpr (show 1 / 2 < q.2 from hq))
  · simp [G₁, s, Real.smoothTransition.zero, h₁₀]
  · simp only [G₂, s]
    norm_num [h₂₁]
  · dsimp only
    split_ifs
    · exact h₁A a ha _
    · simp only [G₂, h₂A a ha, hgf ha]

/-- **Homotopies on a neighbourhood of `M × [0, 1]`.** Let `m ∈ ℕ∞` and let `F : M × ℝ → N` be
`Cᵐ` on an open set `U` containing `M × [0, 1]`, with `F (x, 0) = f x` and `F (x, 1) = g x` for
every `x : M`, and `F (a, t) = f a` for every `a ∈ A` and `t ∈ [0, 1]`. Then `f` and `g` are
`Cᵐ`-homotopic relative to `A`: the map `(x, t) ↦ F (x, Real.smoothTransition t)` is a witness. -/
theorem of_contMDiffOn {m : ℕ∞} {F : M × ℝ → N} {U : Set (M × ℝ)} (hU : IsOpen U)
    (hUsub : univ ×ˢ Icc (0 : ℝ) 1 ⊆ U) (hF : ContMDiffOn (I.prod 𝓘(ℝ)) I' m F U)
    (h0 : ∀ x, F (x, 0) = f x) (h1 : ∀ x, F (x, 1) = g x)
    (hA : ∀ a ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, F (a, t) = f a) : ContMDiffHomotopicRel I I' m f g A := by
  have hs : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t ↦
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hφ : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) m
      fun p : M × ℝ ↦ (p.1, Real.smoothTransition p.2) :=
    contMDiff_fst.prodMk (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_snd)
  refine ⟨fun p ↦ F (p.1, Real.smoothTransition p.2), fun p ↦ ?_, fun x ↦ ?_, fun x ↦ ?_,
    fun a ha t ↦ hA a ha _ (hs t)⟩
  · exact (hF.contMDiffAt (hU.mem_nhds (hUsub ⟨mem_univ _, hs p.2⟩))).comp p (hφ p)
  · simp [Real.smoothTransition.zero, h0]
  · simp [Real.smoothTransition.one, h1]

/-- A `Cⁿ` homotopy relative to `A` between `f` and `g` gives a continuous homotopy relative to
`A` between `f` and `g`, seen as continuous maps, by restricting time to `[0, 1]`. -/
theorem nonempty_homotopyRel (h : ContMDiffHomotopicRel I I' n f g A) :
    Nonempty (ContinuousMap.HomotopyRel ⟨f, h.contMDiff_left.continuous⟩
      ⟨g, h.contMDiff_right.continuous⟩ A) := by
  obtain ⟨F, hF, h0, h1, hA⟩ := h
  exact ⟨{
    toFun := fun p ↦ F (p.2, p.1)
    continuous_toFun := hF.continuous.comp (continuous_snd.prodMk
      (continuous_subtype_val.comp continuous_fst))
    map_zero_left := h0
    map_one_left := h1
    prop' := fun t x hx ↦ hA x hx t }⟩

end ContMDiffHomotopicRel

/-- **Two forms of the definition.** For `m ∈ ℕ∞`, `f` and `g` are `Cᵐ`-homotopic relative to `A`
if and only if there are an open set `U` containing `M × [0, 1]` and a map `F : M × ℝ → N` that is
`Cᵐ` on `U`, with `F (x, 0) = f x` and `F (x, 1) = g x` for every `x : M`, and `F (a, t) = f a` for
every `a ∈ A` and `t ∈ [0, 1]`. -/
theorem contMDiffHomotopicRel_iff_exists_contMDiffOn {m : ℕ∞} {f g : M → N} {A : Set M} :
    ContMDiffHomotopicRel I I' m f g A ↔
      ∃ F : M × ℝ → N, ∃ U : Set (M × ℝ), IsOpen U ∧ univ ×ˢ Icc (0 : ℝ) 1 ⊆ U ∧
        ContMDiffOn (I.prod 𝓘(ℝ)) I' m F U ∧ (∀ x, F (x, 0) = f x) ∧ (∀ x, F (x, 1) = g x) ∧
          ∀ a ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, F (a, t) = f a := by
  refine ⟨fun ⟨F, hF, h0, h1, hA⟩ ↦ ⟨F, univ, isOpen_univ, subset_univ _, hF.contMDiffOn, h0, h1,
    fun a ha t _ ↦ hA a ha t⟩, fun ⟨F, U, hU, hUsub, hF, h0, h1, hA⟩ ↦ ?_⟩
  exact .of_contMDiffOn hU hUsub hF h0 h1 hA

variable (I I') in
/-- **Smooth homotopy is an equivalence relation.** For manifolds `M`, `N` over `ℝ`, `m ∈ ℕ∞` and
`A ⊆ M`, being `Cᵐ`-homotopic relative to `A` is an equivalence relation on the `Cᵐ` maps
`C^m⟮I, M; I', N⟯`. -/
theorem contMDiffHomotopicRel_equivalence (m : ℕ∞) (A : Set M) :
    Equivalence fun f g : C^m⟮I, M; I', N⟯ ↦ ContMDiffHomotopicRel I I' m f g A :=
  ⟨fun f ↦ .refl f.contMDiff A, .symm, .trans⟩

end Manifold
