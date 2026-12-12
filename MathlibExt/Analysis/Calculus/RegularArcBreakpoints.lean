/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Order.Compact

/-!
# Common break values for piecewise regular paths

Two piecewise regular paths with the same trace admit a common finite set of marked values.
All visits to these values give finite subdivisions of both parameter intervals, including for
paths that visit a point more than once.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace RegularArcBreakpoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A subdivision into regular continuously differentiable pieces.**
A finite set $D\subseteq[a,b]$ containing both endpoints subdivides a path $f$ into regular
pieces if on the closed interval between each pair of consecutive points of $D$ the path is
$C^1$ and its derivative relative to that interval is nowhere zero. At a shared endpoint the
two pieces use their own one-sided derivatives.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.2, Definition
9.2.1, p. 71. The set-of-cut-times encoding and real normed-space target are derived here. -/
def IsRegularSubdivision (f : ℝ → E) (a b : ℝ) (D : Set ℝ) : Prop :=
  D.Finite ∧ D ⊆ Icc a b ∧ a ∈ D ∧ b ∈ D ∧ ∀ u ∈ D, ∀ v ∈ D, u < v → Disjoint (Ioo u v) D →
    ContDiffOn ℝ 1 f (Icc u v) ∧ ∀ t ∈ Icc u v, derivWithin f (Icc u v) t ≠ 0

private theorem finite_fiber {K : Set ℝ} (hK : IsCompact K) {f : ℝ → E}
    (hd : ∀ t ∈ K, ∃ w ≠ 0, HasDerivWithinAt f w K t) (y : E) : (K ∩ f ⁻¹' {y}).Finite := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : ContinuousOn f K := fun t ht => ((hd t ht).choose_spec.2).continuousWithinAt
  have hcomp : IsCompact (K ∩ f ⁻¹' {y}) := by
    have H := ((isClosed_singleton (x := y)).preimage hc.domRestrict).isCompact.image
      (continuous_subtype_val (p := (· ∈ K)))
    rwa [← Subtype.image_preimage_val K (f ⁻¹' {y})]
  apply hcomp.finite
  apply IsDiscrete.of_nhdsWithin
  intro t ht
  obtain ⟨w, hw, hf⟩ := hd t ht.1
  obtain ⟨N, hN, hsep⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (hf.eventually_ne (c := y) hw)
  apply le_pure_iff.mpr
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨N, hN, ?_⟩
  intro z hz
  by_contra hn
  exact hsep ⟨hz.1, hz.2.1, hn⟩ hz.2.2

/-- **A regular curve on a compact parameter set has finite preimages of finite sets.**
Let $K\subseteq\mathbb R$ be compact. Suppose $f:K\to E$ has a nonzero derivative relative to
$K$ at every point, with $E$ a real normed space. For any finite subset $P\subseteq E$, the
set of all $t\in K$ for which $f(t)\in P$ is finite. Neither injectivity nor continuity of the
velocity is required.

Source: The common marked-value problem is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.2, Exercise 9.2.10, p. 81. This
finite-preimage result on an arbitrary compact parameter set is derived here. -/
theorem finite_visits {K : Set ℝ} (hK : IsCompact K) {f : ℝ → E}
    (hd : ∀ t ∈ K, ∃ w ≠ 0, HasDerivWithinAt f w K t) {P : Set E} (hP : P.Finite) :
    (K ∩ f ⁻¹' P).Finite := by
  apply (hP.biUnion (fun y _ => finite_fiber hK hd y)).subset
  exact fun t ht => mem_iUnion₂.mpr ⟨f t, ht.2, ht.1, rfl⟩

private theorem enclosing {D : Set ℝ} (hD : D.Finite) {a b u v : ℝ} (ha : a ∈ D) (hb : b ∈ D)
    (hau : a ≤ u) (hvb : v ≤ b) (hgap : Disjoint (Ioo u v) D) :
    ∃ l ∈ D, ∃ r ∈ D, l ≤ u ∧ v ≤ r ∧ Disjoint (Ioo l r) D := by
  let L := D ∩ Iic u
  let R := D ∩ Ici v
  have hl := (hD.inter_of_left (Iic u)).isCompact.isGreatest_sSup ⟨a, ha, hau⟩
  have hr := (hD.inter_of_left (Ici v)).isCompact.isLeast_sInf ⟨b, hb, hvb⟩
  refine ⟨sSup L, hl.1.1, sInf R, hr.1.1, hl.1.2, hr.1.2, disjoint_left.mpr ?_⟩
  intro z hz hzd
  by_cases hzu : z ≤ u
  · exact hz.1.not_ge (hl.2 ⟨hzd, hzu⟩)
  by_cases hvz : v ≤ z
  · exact hz.2.not_ge (hr.2 ⟨hzd, hvz⟩)
  exact disjoint_left.mp hgap ⟨lt_of_not_ge hzu, lt_of_not_ge hvz⟩ hzd

private theorem piecewise_visits {f : ℝ → E} {a b : ℝ} {D : Set ℝ}
    (h : IsRegularSubdivision f a b D) {P : Set E} (hP : P.Finite) :
    (Icc a b ∩ f ⁻¹' P).Finite := by
  rcases h with ⟨hf, -, ha, hb, hreg⟩
  let Q := {p ∈ D ×ˢ D | p.1 < p.2 ∧ Disjoint (Ioo p.1 p.2) D}
  have hQ : Q.Finite := (hf.prod hf).subset (sep_subset _ _)
  have hpiece (p : ℝ × ℝ) (hp : p ∈ Q) : (Icc p.1 p.2 ∩ f ⁻¹' P).Finite := by
    obtain ⟨hc, hn⟩ := hreg _ hp.1.1 _ hp.1.2 hp.2.1 hp.2.2
    exact finite_visits isCompact_Icc
      (fun t ht => ⟨_, hn t ht, (hc.differentiableOn one_ne_zero t ht).hasDerivWithinAt⟩) hP
  apply (hf.union (hQ.biUnion hpiece)).subset
  intro t ht
  by_cases htd : t ∈ D
  · exact Or.inl htd
  obtain ⟨l, hl, r, hr, hlt, htr, hgap⟩ := enclosing hf ha hb ht.1.1 ht.1.2 (by simp)
  have hlt' : l < t := lt_of_le_of_ne hlt (fun he => htd (he ▸ hl))
  exact Or.inr (mem_iUnion₂.mpr ⟨(l, r), ⟨⟨hl, hr⟩, hlt'.trans_le htr, hgap⟩, ⟨hlt, htr⟩, ht.2⟩)

private theorem subdivide {f : ℝ → E} {a b : ℝ} {D : Set ℝ} (h : IsRegularSubdivision f a b D)
    {B : Set ℝ} (hf : B.Finite) (hm : D ⊆ B) (hB : B ⊆ Icc a b) : IsRegularSubdivision f a b B := by
  rcases h with ⟨hD, -, ha, hb, hreg⟩
  refine ⟨hf, hB, hm ha, hm hb, fun u hu v hv huv hgap => ?_⟩
  obtain ⟨l, hl, r, hr, hlu, hvr, hgap'⟩ :=
    enclosing hD ha hb (hB hu).1 (hB hv).2 (hgap.mono_right hm)
  obtain ⟨hc, hn⟩ := hreg _ hl _ hr (hlu.trans_lt (huv.trans_le hvr)) hgap'
  have hsub := Icc_subset_Icc hlu hvr
  refine ⟨hc.mono hsub, fun t ht => ?_⟩
  rw [derivWithin_subset hsub (uniqueDiffOn_Icc huv t ht)
    (hc.differentiableOn one_ne_zero t (hsub ht))]
  exact hn t (hsub ht)

/-- **Common marked values give regular subdivisions of two paths with the same trace.**
Let $f$ and $g$ traverse the same subset of a real normed space, on intervals $[a,b]$ and
$[c,d]$ respectively. Suppose finite cut sets $D_f,D_g$ subdivide them into regular $C^1$ pieces.
There is a finite set $P$ in the common trace such that the times of all visits to $P$ form
regular subdivisions for both paths and contain all the original cut times. One may use exactly
$P=f(D_f)\cup g(D_g)$, with no injectivity assumption.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§9.2, Exercise 9.2.10, p. 81, using Definition 9.2.1, p. 71. The explicit union formula,
refinement of the given subdivisions, and real normed-space target are derived here. -/
theorem common_marked_values {f g : ℝ → E} {a b c d : ℝ} {D₁ D₂ : Set ℝ}
    (hf : IsRegularSubdivision f a b D₁) (hg : IsRegularSubdivision g c d D₂)
    (htrace : f '' Icc a b = g '' Icc c d) :
    ∃ P : Set E, P = f '' D₁ ∪ g '' D₂ ∧ P.Finite ∧ P ⊆ f '' Icc a b ∧
      D₁ ⊆ Icc a b ∩ f ⁻¹' P ∧ D₂ ⊆ Icc c d ∩ g ⁻¹' P ∧
      IsRegularSubdivision f a b (Icc a b ∩ f ⁻¹' P) ∧
      IsRegularSubdivision g c d (Icc c d ∩ g ⁻¹' P) := by
  let P := f '' D₁ ∪ g '' D₂
  have hP : P.Finite := (hf.1.image f).union (hg.1.image g)
  have h₁ : D₁ ⊆ Icc a b ∩ f ⁻¹' P := fun x hx => ⟨hf.2.1 hx, Or.inl ⟨x, hx, rfl⟩⟩
  have h₂ : D₂ ⊆ Icc c d ∩ g ⁻¹' P := fun x hx => ⟨hg.2.1 hx, Or.inr ⟨x, hx, rfl⟩⟩
  refine ⟨P, rfl, hP, union_subset (image_mono hf.2.1) ((image_mono hg.2.1).trans htrace.ge),
    h₁, h₂, subdivide hf (piecewise_visits hf hP) h₁ inter_subset_left,
    subdivide hg (piecewise_visits hg hP) h₂ inter_subset_left⟩

end RegularArcBreakpoints
