/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth inverses on open ranges and local ball lifts

An injective local `C^n` diffeomorphism between charted topological spaces over normed models
has its set-theoretic inverse `C^n` on its open range. Any bundled `C^n` map into that range
has a unique smooth lift. The inverse uses `Function.invFun` and assumes its source is
nonempty; no regularity outside the range is asserted.

For a local `C^n` diffeomorphism at one point of a real charted space, with `n : ℕ∞`
(finite or smooth), a bundled smooth map from a real inner-product space admits a local
factorization after precomposition by a
positive-radius `OpenPartialHomeomorph.univBall` chart. Global injectivity is not required.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff Manifold

universe u𝕜 uE uF uG uH uH' uH'' uM uN uP

variable {𝕜 : Type u𝕜} [NontriviallyNormedField 𝕜]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type uG} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H : Type uH} [TopologicalSpace H] {H' : Type uH'} [TopologicalSpace H']
  {H'' : Type uH''} [TopologicalSpace H'']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F H'}
  {K : ModelWithCorners 𝕜 G H''}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace H' N]
  {P : Type uP} [TopologicalSpace P] [ChartedSpace H'' P]
  {n : WithTop ℕ∞}

namespace IsLocalDiffeomorph

variable {f : M → N} [Nonempty M]

/-- For charted topological spaces `M, N` with normed models `I, J` over a nontrivially
normed field, `[Nonempty M]`, `hf : IsLocalDiffeomorph I J n f`, injective `f`, and
`y ∈ Set.range f`, `Function.invFun f` is `C^n` at `y` with source model `J` and target
model `I`. The order and carrier universes are arbitrary and independent. -/
lemma contMDiffAt_invFun_range (hf : IsLocalDiffeomorph I J n f) (hinj : Function.Injective f)
    {y : N} (hy : y ∈ Set.range f) : ContMDiffAt J I n (Function.invFun f) y := by
  obtain ⟨x, rfl⟩ := hy
  let hlocal := hf x
  refine hlocal.contMDiffAt_localInverse.congr_of_eventuallyEq ?_
  refine Filter.eventuallyEq_of_mem
    (hlocal.localInverse_open_source.mem_nhds hlocal.localInverse_mem_source) ?_
  intro z hz
  apply hinj
  have hzrange : z ∈ Set.range f :=
    ⟨hlocal.localInverse z, hlocal.localInverse_right_inv hz⟩
  exact (Function.invFun_eq hzrange).trans (hlocal.localInverse_right_inv hz).symm

/-- For charted topological spaces `M, N` over normed models `I, J` over a nontrivially
normed field, `[Nonempty M]`, `hf : IsLocalDiffeomorph I J n f` and injective `f : M → N`,
`ContMDiffOn J I n (Function.invFun f) (Set.range f)`. No smoothness outside the open
range is claimed. -/
lemma contMDiffOn_invFun_range (hf : IsLocalDiffeomorph I J n f) (hinj : Function.Injective f) :
    ContMDiffOn J I n (Function.invFun f) (Set.range f) :=
  fun _ hy ↦ (hf.contMDiffAt_invFun_range hinj hy).contMDiffWithinAt

/-- For charted spaces `M, N, P` over normed models `I, J, K` over a nontrivially normed
field, `[Nonempty M]`, an injective local `C^n` diffeomorphism `f : M → N`, and a bundled
`g : C^n⟮K, P; J, N⟯` with `∀ x, g x ∈ range f`, the bundled lift
`C^n⟮K, P; I, M⟯` has function `Function.invFun f ∘ g`. -/
def lift (hf : IsLocalDiffeomorph I J n f) (hinj : Function.Injective f)
    (g : C^n⟮K, P; J, N⟯) (hg : ∀ x, g x ∈ Set.range f) : C^n⟮K, P; I, M⟯ :=
  ⟨Function.invFun f ∘ g,
    (hf.contMDiffOn_invFun_range hinj).comp_contMDiff g.contMDiff hg⟩

/-- For charted spaces `M, N, P` over normed models `I, J, K` over a nontrivially normed
field, `[Nonempty M]`, `hf : IsLocalDiffeomorph I J n f`, injective `f : M → N`,
`g : C^n⟮K, P; J, N⟯` and `hg : ∀ x, g x ∈ range f`,
`f (hf.lift hinj g hg x) = g x` for every `x : P`. -/
lemma lift_apply_comp (hf : IsLocalDiffeomorph I J n f) (hinj : Function.Injective f)
    (g : C^n⟮K, P; J, N⟯) (hg : ∀ x, g x ∈ Set.range f) (x : P) :
    f (hf.lift hinj g hg x) = g x := Function.invFun_eq (hg x)

/-- For charted spaces `M, N, P` over normed models `I, J, K` over a nontrivially normed
field, `[Nonempty M]`, `hf : IsLocalDiffeomorph I J n f`, injective `f : M → N`,
`g : C^n⟮K, P; J, N⟯` and `hg : ∀ x, g x ∈ range f`, any bundled
`h : C^n⟮K, P; I, M⟯` with `∀ x, f (h x) = g x` equals `hf.lift hinj g hg`. -/
lemma lift_unique (hf : IsLocalDiffeomorph I J n f) (hinj : Function.Injective f)
    (g : C^n⟮K, P; J, N⟯) (hg : ∀ x, g x ∈ Set.range f) (h : C^n⟮K, P; I, M⟯)
    (hh : ∀ x, f (h x) = g x) : h = hf.lift hinj g hg := by
  apply ContMDiffMap.ext
  intro x
  apply hinj
  exact (hh x).trans (hf.lift_apply_comp hinj g hg x).symm

end IsLocalDiffeomorph

namespace IsLocalDiffeomorphAt

universe uV uEM uEN uHM uHN uSource uTarget

variable {EM : Type uEM} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {EN : Type uEN} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HM : Type uHM} [TopologicalSpace HM] {HN : Type uHN} [TopologicalSpace HN]
  {IM : ModelWithCorners ℝ EM HM} {IN : ModelWithCorners ℝ EN HN}
  {Source : Type uSource} [TopologicalSpace Source] [ChartedSpace HM Source]
  {Target : Type uTarget} [TopologicalSpace Target] [ChartedSpace HN Target]
  {V : Type uV} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For real charted spaces `Source, Target` with normed models `IM, IN`, an inner-product
space `V`, an order `n : ℕ∞` (finite or smooth), `f : Source → Target`, `y : Source`,
`x : V`, a bundled
`g : C^n⟮𝓘(ℝ, V), V; IN, Target⟯` with `f y = g x`, and
`hf : IsLocalDiffeomorphAt IM IN n f y`, there are `r > 0` and
`q : C^n⟮𝓘(ℝ, V), V; IM, Source⟯` such that
`∀ z, g (OpenPartialHomeomorph.univBall x r z) = f (q z)`.
Global injectivity, finite dimensionality and completeness are not required. -/
lemma exists_ballLift {n : ℕ∞} {f : Source → Target} {y : Source}
    (hf : IsLocalDiffeomorphAt IM IN n f y)
    (g : C^n⟮𝓘(ℝ, V), V; IN, Target⟯) (x : V) (hxy : f y = g x) :
    ∃ r : ℝ, 0 < r ∧ ∃ q : C^n⟮𝓘(ℝ, V), V; IM, Source⟯,
      ∀ z, g (OpenPartialHomeomorph.univBall x r z) = f (q z) := by
  have hx : g x ∈ hf.localInverse.source := by
    rw [← hxy]
    exact hf.localInverse_mem_source
  have hopen : IsOpen (g ⁻¹' hf.localInverse.source) :=
    hf.localInverse_open_source.preimage g.contMDiff.continuous
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hx
  have hrange : Set.range (OpenPartialHomeomorph.univBall x r) = Metric.ball x r := by
    rw [← Set.image_univ, ← OpenPartialHomeomorph.univBall_source x r,
      (OpenPartialHomeomorph.univBall x r).image_source_eq_target,
      OpenPartialHomeomorph.univBall_target x hr]
  have hmaps (z : V) : g (OpenPartialHomeomorph.univBall x r z) ∈ hf.localInverse.source :=
    hball (hrange ▸ (show OpenPartialHomeomorph.univBall x r z ∈
      Set.range (OpenPartialHomeomorph.univBall x r) from ⟨z, rfl⟩))
  let ball : C^n⟮𝓘(ℝ, V), V; 𝓘(ℝ, V), V⟯ :=
    ⟨OpenPartialHomeomorph.univBall x r, OpenPartialHomeomorph.contDiff_univBall.contMDiff⟩
  let q : C^n⟮𝓘(ℝ, V), V; IM, Source⟯ :=
    ⟨hf.localInverse ∘ (g.comp ball),
      hf.contMDiffOn_localInverse.comp_contMDiff (g.comp ball).contMDiff hmaps⟩
  exact ⟨r, hr, q, fun z ↦ (hf.localInverse_right_inv (hmaps z)).symm⟩

end IsLocalDiffeomorphAt
