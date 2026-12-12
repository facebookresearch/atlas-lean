/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.ClusterPt
public import Mathlib.Order.Filter.TendstoCofinite
public import Mathlib.Topology.Order

/-!
# Reindexing and the values at infinitely repeated indices

For an arbitrary index map, finite exceptions in the source can discard only finitely many
visited indices and can never discard an entire infinite fiber. This describes both the image
of the cofinite filter and the cluster values after reindexing.
-/

public section

open Set Function Topology

namespace Filter

variable {α β : Type*}

private lemma mem_restricted_cofinite {R S : Set β} :
    S ∈ (cofinite : Filter β) ⊓ 𝓟 R ↔ (Sᶜ ∩ R).Finite := by
  rw [mem_inf_principal, mem_cofinite]
  have he : {x | x ∈ R → x ∈ S}ᶜ = Sᶜ ∩ R := by ext x; simp [and_comm]
  rw [he]

/-- **The image of the cofinite filter under an arbitrary index map.**
For $p:A\to B$, write $R=p(A)$ and let $H$ be the indices in $B$ with infinite fiber.
The image of the cofinite filter is the supremum of the cofinite filter restricted to $R$
and the principal filter on $H$. Equivalently, a set is in the image filter precisely when
it contains $H$ and omits only finitely many members of $R$.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.3, Exercise 7.3.5, p. 277,
https://www.jirka.org/ra/, poses preservation of a sequence limit for an injective index map.
The decomposition allows both omitted and repeated indices. -/
theorem map_cofinite_eq_sup_infinite_fibers (p : α → β) :
    map p cofinite = (cofinite ⊓ 𝓟 (range p)) ⊔ 𝓟 {b | (p ⁻¹' {b}).Infinite} := by
  classical
  ext S
  rw [mem_map, mem_cofinite, ← preimage_compl, mem_sup, mem_restricted_cofinite, mem_principal]
  constructor
  · intro h
    refine ⟨image_preimage_eq_inter_range (f := p) ▸ h.image p, ?_⟩
    intro b hb
    by_contra hn
    exact hb (h.subset (preimage_mono (singleton_subset_iff.mpr hn)))
  · rintro ⟨hfin, hheavy⟩
    have hf : ∀ b ∈ Sᶜ ∩ range p, (p ⁻¹' {b}).Finite := by
      intro b hb
      exact not_infinite.mp (fun hi ↦ hb.1 (hheavy hi))
    simpa only [preimage_inter, preimage_range, inter_univ] using hfin.preimage' hf

/-- **Cluster values after reindexing split into two sources.**
Let $p:A\to B$ select indices of a family $u:B\to X$ with topological codomain. A point is a
cluster value of $u\circ p$ along the cofinite filter exactly when it is a cluster value along
the cofinite filter restricted to the visited indices, or belongs to the closure of the values
$u(b)$ for which $p$ visits $b$ infinitely often. No separation axiom on $X$ is needed.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.3, Exercise 7.3.5, p. 277,
https://www.jirka.org/ra/, asks about a convergent metric-space sequence with no repeated
indices, rather than the cluster values for an arbitrary reindexing. -/
theorem mapClusterPt_comp_cofinite_iff {X : Type*} [TopologicalSpace X] (p : α → β)
    (u : β → X) (x : X) : MapClusterPt x cofinite (u ∘ p) ↔
      MapClusterPt x (cofinite ⊓ 𝓟 (range p)) u ∨
        x ∈ closure (u '' {b | (p ⁻¹' {b}).Infinite}) := by
  simp only [mapClusterPt_def, ← map_map, map_cofinite_eq_sup_infinite_fibers p, Filter.map_sup,
    map_principal, clusterPt_sup, mem_closure_iff_clusterPt]

/-- **Boolean limit tests characterize reindexings that preserve and reflect cofinite limits.**
For $p:A\to B$, every Boolean-valued family on $B$ converges to true along the cofinite filter
if and only if its reindexing does so, exactly when $p$ misses only finitely many indices of
$B$ and every fiber of $p$ is finite. Under these conditions the image filter equals the full
cofinite filter, so the same equivalence holds for every target space and proposed limit.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.3, Exercise 7.3.5, p. 277,
https://www.jirka.org/ra/, poses the forward preservation implication for injective reindexings.
The two-sided universal criterion is not assumed in the exercise. -/
theorem cofinite_reindex_boolean_tests_iff (p : α → β) :
    (∀ u : β → Bool, Tendsto (u ∘ p) cofinite (𝓝 true) ↔ Tendsto u cofinite (𝓝 true)) ↔
      (range p)ᶜ.Finite ∧ ∀ b, (p ⁻¹' {b}).Finite := by
  classical
  have htest : (∀ u : β → Bool, Tendsto (u ∘ p) cofinite (𝓝 true) ↔
      Tendsto u cofinite (𝓝 true)) ↔ map p cofinite = cofinite := by
    constructor
    · intro h
      ext S
      have hh := h (fun b ↦ decide (b ∈ S))
      rw [mem_map, mem_cofinite, mem_cofinite]
      change {i | p i ∉ S}.Finite ↔ {b | b ∉ S}.Finite
      simpa [nhds_discrete, tendsto_pure, Function.comp_def] using hh
    · intro hf u
      rw [← tendsto_map'_iff, hf]
  rw [htest]
  constructor
  · intro h
    refine ⟨mem_cofinite.mp (h ▸ (range_mem_map (m := p) (f := cofinite))), ?_⟩
    exact (tendstoCofinite_iff_finite_preimage_singleton p).mp ⟨h.le⟩
  · rintro ⟨hr, hf⟩
    rw [map_cofinite_eq_sup_infinite_fibers, inf_eq_left.mpr (le_principal_iff.mpr hr)]
    have he : {b | (p ⁻¹' {b}).Infinite} = ∅ := eq_empty_iff_forall_notMem.mpr fun b h ↦ h (hf b)
    simp [he]

end Filter
