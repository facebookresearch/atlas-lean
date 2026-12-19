/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Tactic

/-! # Maximal domains of extension inside the closure -/

public noncomputable section

open Filter Set Function Topology TopologicalSpace

namespace ExtensionDomain

variable {X Y : Type*} [TopologicalSpace X]
local notation "trace(" A "," x ")" => Filter.comap (Subtype.val : A → _) (nhds x)

/-- **The one-sided limit locus of a partial map.**

For $f:A\to Y$, take the points $x$ in the closure of $A$ for which $f(a)$ has a limit
in $Y$ as $a\in A$ approaches $x$. Points outside the closure are excluded, even when
the empty approach filter would satisfy a formal convergence condition there.

Source: Locus defined here for the extension problem. C. B. Switzer,
[*Weak Baumgartner Axioms and Universal Spaces*](https://arxiv.org/pdf/2502.10029v2), §1.1,
Fact 1.6(1), p. 4, records Kuratowski's classical existence statement for Polish spaces. -/
@[expose] def locus [TopologicalSpace Y] {A : Set X} (f : A → Y) : Set X :=
  {x | x ∈ closure A ∧ ∃ y, Tendsto f trace(A,x) (𝓝 y)}

private lemma trace_inc {A B : Set X} (h : A ⊆ B) (x : B) :
    comap (inclusion h) (𝓝 x) = trace(A,x.val) := by rw [nhds_subtype, comap_comap]; rfl

private lemma along_extension [TopologicalSpace Y] {A S : Set X} (h : A ⊆ S)
    {f : A → Y} (g : C(S, Y)) (eq : ∀ a, g (inclusion h a) = f a) (x : S) :
    Tendsto f trace(A,x.val) (𝓝 (g x)) := by
  rw [← trace_inc h x, ← show g ∘ inclusion h = f from funext eq]
  exact (g.continuous.tendsto x).comp tendsto_comap

/-- **Continuous extension to the entire limit locus.**

A continuous map $f:A\to Y$ into a regular Hausdorff space extends continuously to its
one-sided limit locus. At each point the extension is the limit along $A$. Every other
continuous extension on $A\subseteq S\subseteq\overline A$ has $S$ inside that locus
and agrees there with the displayed map. No completeness or countability is assumed.

Source: Maximality inside the closure derived here using Mathlib's dense-inducing extension
API. C. B. Switzer, [*Weak Baumgartner Axioms and Universal Spaces*](https://arxiv.org/pdf/2502.10029v2),
§1.1, Fact 1.6(1), p. 4, states the classical Polish-space existence theorem, not maximality. -/
theorem greatest [TopologicalSpace Y] [T3Space Y] {A : Set X} (f : C(A, Y)) :
    ∃ (h : A ⊆ locus f) (F : C(locus f, Y)),
      (∀ x : locus f, Tendsto f trace(A,x.val) (𝓝 (F x))) ∧
      (∀ a, F (inclusion h a) = f a) ∧
      ∀ {S : Set X} (i : A ⊆ S), S ⊆ closure A → ∀ g : C(S, Y),
        (∀ a, g (inclusion i a) = f a) → ∃ j : S ⊆ locus f, ∀ x, F (inclusion j x) = g x := by
  have h : A ⊆ locus f := fun x hx ↦ ⟨subset_closure hx, f ⟨x, hx⟩, by
    exact (nhds_subtype (x := (⟨x, hx⟩ : A))) ▸ f.continuous.tendsto ⟨x, hx⟩⟩
  let i := inclusion h
  have di : IsDenseInducing i := ⟨(IsEmbedding.inclusion h).isInducing,
    (denseRange_inclusion_iff h).mpr (fun _ hx ↦ hx.1)⟩
  have conv (x : locus f) : ∃ y, Tendsto f (comap i (𝓝 x)) (𝓝 y) := by
    rw [show comap i (𝓝 x) = _ from trace_inc h x]; exact x.prop.2
  let F : C(locus f, Y) := ⟨di.extend f, di.continuous_extend conv⟩
  have lim (x : locus f) : Tendsto f trace(A,x.val) (𝓝 (F x)) := by
    obtain ⟨y, hy⟩ := conv x; change Tendsto f _ (𝓝 (di.extend f x))
    rw [di.extend_eq_of_tendsto hy, ← trace_inc h x]; exact hy
  refine ⟨h, F, lim, di.extend_eq f.continuous, ?_⟩
  intro S incl cl g eq; have j : S ⊆ locus f := fun x hx ↦
    ⟨cl hx, g ⟨x, hx⟩, along_extension incl g eq ⟨x, hx⟩⟩
  refine ⟨j, fun x ↦ ?_⟩; let := mem_closure_iff_comap_neBot.mp (cl x.prop)
  exact tendsto_nhds_unique (lim (inclusion j x)) (along_extension incl g eq x)

/-- **Small local images characterize existence of a limit.**

At a point of $\overline A$, a map $A\to Y$ into a complete pseudometric space has a limit
along $A$ exactly when for every positive tolerance the point has an open neighborhood
in which all pairs of values on $A$ are closer than that tolerance. Neither continuity
on $A$ nor metrizability of the source is needed for this pointwise test.

Source: Small-image criterion derived here from Mathlib's complete-filter convergence test.
C. B. Switzer, [*Weak Baumgartner Axioms and Universal Spaces*](https://arxiv.org/pdf/2502.10029v2),
§1.1, Fact 1.6(1), p. 4, gives the Polish-space extension context only. -/
theorem small_images {Y : Type*} [PseudoMetricSpace Y] [CompleteSpace Y] {A : Set X}
    (f : A → Y) {x : X} (hx : x ∈ closure A) : x ∈ locus f ↔
    ∀ ε > 0, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ a b : A, a.val ∈ U → b.val ∈ U → dist (f a) (f b) < ε := by
  let := mem_closure_iff_comap_neBot.mp hx
  change (_ ∧ ∃ _, _) ↔ _; rw [and_iff_right hx, ← cauchy_map_iff_exists_tendsto,
    Metric.uniformity_basis_dist.cauchy_iff,
    and_iff_right (inferInstance : NeBot (map f trace(A,x)))]
  constructor
  · intro H ε pos; obtain ⟨V, hV, diam⟩ := H ε pos
    obtain ⟨U, ⟨hxU, op⟩, sub⟩ := ((nhds_basis_opens x).comap (Subtype.val : A → X)).mem_iff.mp
      (show f ⁻¹' V ∈ trace(A,x) from hV)
    exact ⟨U, op, hxU, fun a b ha hb ↦ diam _ (sub ha) _ (sub hb)⟩
  · intro H ε pos; obtain ⟨U, op, mem, diam⟩ := H ε pos
    refine ⟨f '' (Subtype.val ⁻¹' U), ?_, ?_⟩
    · apply mem_map.mpr; exact mem_of_superset (preimage_mem_comap (op.mem_nhds mem))
        (subset_preimage_image ..)
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact diam a b ha hb

/-- **The limit locus is relatively $G_\delta$ in the closure.**

When $Y$ is completely pseudometrizable, the one-sided limit locus of any map $A\to Y$ is the
intersection of $\overline A$ with a $G_\delta$ set of the ambient source. In particular
it is itself an ambient $G_\delta$ whenever $\overline A$ is $G_\delta$. The function
need not be continuous to have this description of the points where a limit exists.

Source: Description of the whole locus derived here. For the classical continuous-extension
existence theorem of Kuratowski in Polish spaces, see C. B. Switzer,
[*Weak Baumgartner Axioms and Universal Spaces*](https://arxiv.org/pdf/2502.10029v2), §1.1,
Fact 1.6(1), p. 4. -/
theorem delta [TopologicalSpace Y] [IsCompletelyPseudoMetrizableSpace Y] {A : Set X} (f : A → Y) :
    (∃ G : Set X, IsGδ G ∧ locus f = closure A ∩ G) ∧ (IsGδ (closure A) → IsGδ (locus f)) := by
  let := upgradeIsCompletelyPseudoMetrizable Y
  let ok (n : ℕ) (U : Set X) := ∀ a b : A, a.val ∈ U → b.val ∈ U → dist (f a) (f b) < 1/((n:ℝ)+1)
  let V (n : ℕ) := ⋃₀ {U : Set X | IsOpen U ∧ ok n U}
  have gd : IsGδ (⋂ n, V n) := .iInter_of_isOpen fun _ ↦ isOpen_sUnion fun _ h ↦ h.1
  have eq : locus f = closure A ∩ ⋂ n, V n := by
    ext x; constructor
    · intro h; refine ⟨h.1, mem_iInter.mpr fun n ↦ ?_⟩
      obtain ⟨U, op, mem, diam⟩ := (small_images f h.1).mp h (1/((n:ℝ)+1)) (by positivity)
      exact ⟨U, ⟨op, diam⟩, mem⟩
    · rintro ⟨hx, all⟩; apply (small_images f hx).mpr; intro ε pos
      obtain ⟨n,lt⟩ := exists_nat_one_div_lt pos; obtain ⟨U,⟨op,diam⟩,mem⟩ := mem_iInter.mp all n
      exact ⟨U, op, mem, fun a b ha hb ↦ (diam a b ha hb).trans lt⟩
  exact ⟨⟨_, gd, eq⟩, fun h ↦ eq ▸ h.inter gd⟩

end ExtensionDomain
