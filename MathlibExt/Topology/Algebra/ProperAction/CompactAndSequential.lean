/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.ProperAction.CompactlyGenerated
public import Mathlib.Topology.Sequences

/-!
# Proper actions: compact groups, orbit maps and the sequence criterion

This file complements Mathlib's theory of proper group actions (`ProperSMul`):

* the continuous action of a compact group on a Hausdorff space is proper
  (`ProperSMul.of_compactSpace`);
* for a proper action, every orbit map `g ↦ g • x` is a proper map
  (`ProperSMul.isProperMap_orbitMap`), and every stabilizer is compact
  (`ProperSMul.isCompact_stabilizer`);
* if `X × X` is compactly coherent and `X` is Hausdorff, a continuous action is proper if and only
  if for every compact `K ⊆ X` the set of `g` with `g • K ∩ K` nonempty is compact
  (`MulAction.properSMul_iff_isCompact_setOfPred_smul_inter_self_nonempty`);
* for a continuous action of a pseudometrizable group on a first-countable Hausdorff space,
  properness is equivalent to the sequence criterion: whenever `xᵢ → x` and `gᵢ • xᵢ → y`, some
  subsequence of `(gᵢ)` converges (`MulAction.properSMul_iff_exists_subseq_tendsto`,
  `MulAction.tfae_properSMul`).

Additive versions are generated with `to_additive`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Proposition 21.5, Corollary 21.6,
  Proposition 21.7 (properness of orbit maps) and Corollary 21.8 (compactness of stabilizers).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Filter Topology Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [TopologicalSpace X]

/-- The continuous action of a compact group `G` on a Hausdorff space `X` is proper. -/
@[to_additive /-- The continuous action of a compact additive group `G` on a Hausdorff space `X` is
proper. -/]
instance (priority := 100) ProperSMul.of_compactSpace [CompactSpace G] [ContinuousSMul G X]
    [T2Space X] : ProperSMul G X := by
  refine properSMul_iff_continuousSMul_ultrafilter_tendsto.mpr
    ⟨inferInstance, fun 𝒰 x₁ x₂ hxx => ?_⟩
  obtain ⟨g, -, hg⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map Prod.fst) (by simp)
  have hg' : Tendsto (Prod.fst : G × X → G) 𝒰 (𝓝 g) := hg
  refine ⟨g, tendsto_nhds_unique (f := fun gx : G × X => gx.1 • gx.2) (l := (𝒰 : Filter (G × X)))
    (hg'.smul ((continuous_snd.tendsto _).comp hxx)) ((continuous_fst.tendsto _).comp hxx), hg'⟩

/-- For a proper action of `G` on `X`, every orbit map `g ↦ g • x` is a proper map. -/
@[to_additive /-- For a proper action of `G` on `X`, every orbit map `g ↦ g +ᵥ x` is a proper
map. -/]
theorem ProperSMul.isProperMap_orbitMap [ProperSMul G X] (x : X) :
    IsProperMap fun g : G => g • x := by
  refine isProperMap_iff_ultrafilter.mpr ⟨by fun_prop, fun 𝒰 y hy => ?_⟩
  have hmap : Tendsto (fun gx : G × X => (gx.1 • gx.2, gx.2)) (𝒰.map fun g => (g, x))
      (𝓝 (y, x)) := by
    rw [Ultrafilter.coe_map, tendsto_map'_iff]
    exact hy.prodMk_nhds tendsto_const_nhds
  obtain ⟨g, hgx, hg⟩ :=
    (properSMul_iff_continuousSMul_ultrafilter_tendsto.mp ‹_›).2 _ y x hmap
  rw [Ultrafilter.coe_map, tendsto_map'_iff] at hg
  exact ⟨g, hgx, hg⟩

/-- For a proper action of `G` on `X`, the stabilizer of every point is compact. -/
@[to_additive /-- For a proper action of `G` on `X`, the stabilizer of every point is compact. -/]
theorem ProperSMul.isCompact_stabilizer [ProperSMul G X] (x : X) :
    IsCompact (MulAction.stabilizer G x : Set G) := by
  have h := (isProperMap_orbitMap (G := G) x).isCompact_preimage (isCompact_singleton (x := x))
  convert h using 1
  ext g
  simp [MulAction.mem_stabilizer_iff]

/-- Let `G` act continuously on a Hausdorff space `X` such that `X × X` is compactly coherent (for
example, `X` first-countable or locally compact). Then the action is proper if and only if, for
every compact set `K ⊆ X`, the set of `g : G` such that `g • K` meets `K` is compact. -/
@[to_additive /-- Let `G` act continuously on a Hausdorff space `X` such that `X × X` is compactly
coherent (for example, `X` first-countable or locally compact). Then the action is proper if and
only if, for every compact set `K ⊆ X`, the set of `g : G` such that `g +ᵥ K` meets `K` is
compact. -/]
theorem MulAction.properSMul_iff_isCompact_setOfPred_smul_inter_self_nonempty [ContinuousSMul G X]
    [CompactlyCoherentSpace (X × X)] [T2Space X] :
    ProperSMul G X ↔ ∀ {K : Set X}, IsCompact K → IsCompact {g : G | (g • K ∩ K).Nonempty} := by
  refine ⟨fun _ K hK => ProperSMul.isCompact_setOfPred_inter_nonempty hK hK, fun h => ⟨?_⟩⟩
  refine isProperMap_iff_isCompact_preimage.mpr ⟨by fun_prop, fun {L} hL => ?_⟩
  set K := Prod.fst '' L ∪ Prod.snd '' L
  have hK : IsCompact K := (hL.image continuous_fst).union (hL.image continuous_snd)
  refine ((h hK).prod hK).of_isClosed_subset (hL.isClosed.preimage (by fun_prop)) ?_
  rintro ⟨g, x⟩ hgx
  exact ⟨⟨g • x, smul_mem_smul_set (Or.inr ⟨_, hgx, rfl⟩), Or.inl ⟨_, hgx, rfl⟩⟩,
    Or.inr ⟨_, hgx, rfl⟩⟩

/-- Sequence criterion, forward direction. Let `G` be a first-countable group acting properly on
`X`. If `xᵢ → x₀` and `gᵢ • xᵢ → y` in `X`, then some subsequence of `(gᵢ)` converges in `G`. -/
@[to_additive /-- Sequence criterion, forward direction. Let `G` be a first-countable additive group
acting properly on `X`. If `xᵢ → x₀` and `gᵢ +ᵥ xᵢ → y` in `X`, then some subsequence of `(gᵢ)`
converges in `G`. -/]
theorem ProperSMul.exists_subseq_tendsto [ProperSMul G X] [FirstCountableTopology G]
    {g : ℕ → G} {x : ℕ → X} {x₀ y : X} (hx : Tendsto x atTop (𝓝 x₀))
    (hgx : Tendsto (fun i => g i • x i) atTop (𝓝 y)) :
    ∃ g₀ : G, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (g ∘ φ) atTop (𝓝 g₀) := by
  set K := insert x₀ (range x) ∪ insert y (range fun i => g i • x i)
  have hK : IsCompact K := hx.isCompact_insert_range.union hgx.isCompact_insert_range
  have hmem : ∀ i, g i ∈ {h : G | (h • K ∩ K).Nonempty} := fun i =>
    ⟨g i • x i, smul_mem_smul_set (Or.inl (Or.inr ⟨i, rfl⟩)), Or.inr (Or.inr ⟨i, rfl⟩)⟩
  obtain ⟨g₀, -, φ, hφ, hg₀⟩ :=
    (ProperSMul.isCompact_setOfPred_inter_nonempty hK hK).tendsto_subseq hmem
  exact ⟨g₀, φ, hφ, hg₀⟩

/-- Sequence criterion, backward direction. Let a pseudometrizable group `G` act continuously on a
first-countable Hausdorff space `X`, and suppose that whenever `xᵢ → x₀` and `gᵢ • xᵢ → y` in `X`,
some subsequence of `(gᵢ)` converges in `G`. Then, for every compact set `K ⊆ X`, the set of
`g : G` such that `g • K` meets `K` is compact. -/
@[to_additive /-- Sequence criterion, backward direction. Let a pseudometrizable additive group `G`
act continuously on a first-countable Hausdorff space `X`, and suppose that whenever `xᵢ → x₀` and
`gᵢ +ᵥ xᵢ → y` in `X`, some subsequence of `(gᵢ)` converges in `G`. Then, for every compact set
`K ⊆ X`, the set of `g : G` such that `g +ᵥ K` meets `K` is compact. -/]
theorem MulAction.isCompact_setOfPred_smul_inter_self_nonempty_of_exists_subseq_tendsto
    [ContinuousSMul G X] [T2Space X] [FirstCountableTopology X]
    [TopologicalSpace.PseudoMetrizableSpace G]
    (h : ∀ (g : ℕ → G) (x : ℕ → X) (x₀ y : X), Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun i => g i • x i) atTop (𝓝 y) →
      ∃ g₀ : G, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (g ∘ φ) atTop (𝓝 g₀))
    {K : Set X} (hK : IsCompact K) : IsCompact {g : G | (g • K ∩ K).Nonempty} := by
  refine IsSeqCompact.isCompact fun u hu => ?_
  choose k hkK hukK using fun n => mem_smul_set.mp (hu n).choose_spec.1
  have hukK' : ∀ n, u n • k n ∈ K := fun n => (hukK n).symm ▸ (hu n).choose_spec.2
  obtain ⟨a, haK, φ, hφ, ha⟩ := hK.tendsto_subseq hkK
  obtain ⟨b, hbK, ψ, hψ, hb⟩ := hK.tendsto_subseq fun n => hukK' (φ n)
  obtain ⟨g₀, χ, hχ, hg₀⟩ := h (u ∘ φ ∘ ψ) (k ∘ φ ∘ ψ) a b (ha.comp hψ.tendsto_atTop) hb
  refine ⟨g₀, ⟨b, ?_, hbK⟩, φ ∘ ψ ∘ χ, hφ.comp (hψ.comp hχ), hg₀⟩
  have hlim : Tendsto (fun n => (u ∘ φ ∘ ψ ∘ χ) n • (k ∘ φ ∘ ψ ∘ χ) n) atTop (𝓝 (g₀ • a)) :=
    hg₀.smul ((ha.comp hψ.tendsto_atTop).comp hχ.tendsto_atTop)
  have heq : g₀ • a = b := tendsto_nhds_unique hlim (hb.comp hχ.tendsto_atTop)
  exact heq ▸ smul_mem_smul_set haK

/-- Sequence criterion for proper actions. Let a pseudometrizable group `G` act continuously on a
first-countable Hausdorff space `X`. Then the action is proper if and only if, whenever `xᵢ → x₀`
and `gᵢ • xᵢ → y` in `X`, some subsequence of `(gᵢ)` converges in `G`. -/
@[to_additive /-- Sequence criterion for proper actions. Let a pseudometrizable additive group `G`
act continuously on a first-countable Hausdorff space `X`. Then the action is proper if and only if,
whenever `xᵢ → x₀` and `gᵢ +ᵥ xᵢ → y` in `X`, some subsequence of `(gᵢ)` converges in `G`. -/]
theorem MulAction.properSMul_iff_exists_subseq_tendsto [ContinuousSMul G X] [T2Space X]
    [FirstCountableTopology X] [TopologicalSpace.PseudoMetrizableSpace G] :
    ProperSMul G X ↔ ∀ (g : ℕ → G) (x : ℕ → X) (x₀ y : X), Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun i => g i • x i) atTop (𝓝 y) →
      ∃ g₀ : G, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (g ∘ φ) atTop (𝓝 g₀) :=
  ⟨fun _ _ _ _ _ hx hgx => ProperSMul.exists_subseq_tendsto hx hgx, fun h =>
    properSMul_iff_isCompact_setOfPred_smul_inter_self_nonempty.mpr fun hK =>
      isCompact_setOfPred_smul_inter_self_nonempty_of_exists_subseq_tendsto h hK⟩

/-- Characterisations of proper actions. Let a pseudometrizable group `G` act continuously on a
first-countable Hausdorff space `X`. The following are equivalent:
1. the action is proper;
2. whenever `xᵢ → x₀` and `gᵢ • xᵢ → y` in `X`, some subsequence of `(gᵢ)` converges in `G`;
3. for every compact set `K ⊆ X`, the set of `g : G` such that `g • K` meets `K` is compact. -/
@[to_additive /-- Characterisations of proper actions. Let a pseudometrizable additive group `G` act
continuously on a first-countable Hausdorff space `X`. The following are equivalent:
1. the action is proper;
2. whenever `xᵢ → x₀` and `gᵢ +ᵥ xᵢ → y` in `X`, some subsequence of `(gᵢ)` converges in `G`;
3. for every compact set `K ⊆ X`, the set of `g : G` such that `g +ᵥ K` meets `K` is compact. -/]
theorem MulAction.tfae_properSMul [ContinuousSMul G X] [T2Space X] [FirstCountableTopology X]
    [TopologicalSpace.PseudoMetrizableSpace G] :
    List.TFAE [ProperSMul G X,
      ∀ (g : ℕ → G) (x : ℕ → X) (x₀ y : X), Tendsto x atTop (𝓝 x₀) →
        Tendsto (fun i => g i • x i) atTop (𝓝 y) →
        ∃ g₀ : G, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (g ∘ φ) atTop (𝓝 g₀),
      ∀ {K : Set X}, IsCompact K → IsCompact {g : G | (g • K ∩ K).Nonempty}] := by
  tfae_have 1 ↔ 2 := properSMul_iff_exists_subseq_tendsto
  tfae_have 1 ↔ 3 := properSMul_iff_isCompact_setOfPred_smul_inter_self_nonempty
  tfae_finish
