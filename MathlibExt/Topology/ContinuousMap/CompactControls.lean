/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Sets.Compacts
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.Metrizable.Uniformity

/-! # Countable compact controls for the ordinary compact-open topology -/

public section
open Filter Set Topology TopologicalSpace OnePoint Uniformity
namespace ContinuousMap.CompactControls
variable {X Y : Type*} [TopologicalSpace X]

private lemma uniformity_countable [UniformSpace Y] [(𝓤 Y).IsCountablyGenerated]
    (K : ℕ → Compacts X) (cof : IsCofinal (range K)) : (𝓤 C(X, Y)).IsCountablyGenerated := by
  obtain ⟨V, hV⟩ := (𝓤 Y).exists_antitone_basis
  have h := hV.toHasBasis.compactConvergenceUniformity (α := X)
  let U (p : ℕ × ℕ) := {fg : C(X, Y) × C(X, Y) | ∀ x ∈ K p.1, (fg.1 x, fg.2 x) ∈ V p.2}
  apply (show (𝓤 C(X, Y)).HasBasis (fun _ : ℕ × ℕ => True) U from ?_).isCountablyGenerated
  apply h.to_hasBasis
  · rintro ⟨A, j⟩ ⟨hc, _⟩
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := cof ⟨A, hc⟩
    exact ⟨(n, j), trivial, fun _ hu x hx => hu x (hn hx)⟩
  · rintro ⟨n, j⟩ -; exact ⟨(K n, j), ⟨(K n).isCompact, trivial⟩, Subset.rfl⟩

/-- **Countable character at the zero map detects a cofinal sequence of compact sets.**
Let $X$ be a completely regular Hausdorff space. In the compact-open topology on the continuous
maps $X\to[0,1]$, the constant zero map has a countable neighborhood base if and only if there
are compact sets $K_n\subseteq X$, $n\ge0$, such that every compact subset of $X$ lies in
some $K_n$. Neither monotonicity nor nesting inside successive interiors is required.

Source: Derived here in connection with the metrization exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, Problem 25.13x, p. 136, which asks to prove metrizability for a bounded metric target
when $X$ is a union of compact sets $X_i\subseteq\operatorname{int}X_{i+1}$. -/
theorem at_zero_iff [T35Space X] :
    (𝓝 (const X (0 : unitInterval))).IsCountablyGenerated ↔
      ∃ K : ℕ → Compacts X, IsCofinal (range K) := by
  constructor
  · intro h
    obtain ⟨A, ok, B⟩ := ((𝓝 (0 : unitInterval)).basis_sets.nhds_continuousMapConst
      (X := X)).exists_antitone_subbasis
    let K (n : ℕ) : Compacts X := ⟨(A n).1, (ok n).1⟩
    refine ⟨K, fun L => ?_⟩
    have N := eventually_mapsTo (f := const X (0 : unitInterval)) L.isCompact
      isClosed_singleton.isOpen_compl (U := ({1} : Set unitInterval)ᶜ)
      (fun _ _ => (zero_ne_one : (0 : unitInterval) ≠ 1))
    obtain ⟨n, hn⟩ := B.mem_iff.mp N
    refine ⟨K n, mem_range_self n, fun x hx => ?_⟩
    by_contra hout
    obtain ⟨f, hf, fx, fK⟩ :=
      CompletelyRegularSpace.completely_regular x (K n) (K n).isCompact.isClosed hout
    let g : C(X, unitInterval) := ⟨unitInterval.symm ∘ f, unitInterval.continuous_symm.comp hf⟩
    have hg : MapsTo g (A n).1 (A n).2 := by
      intro y hy; change unitInterval.symm (f y) ∈ _
      rw [show f y = 1 from fK hy, unitInterval.symm_one]
      exact mem_of_mem_nhds (ok n).2
    have gx : g x = 1 := by change unitInterval.symm (f x) = 1; rw [fx, unitInterval.symm_zero]
    exact hn hg hx gx
  · rintro ⟨K, cof⟩
    have := uniformity_countable (Y := unitInterval) K cof
    infer_instance

/-- **Metrizability of the interval mapping space is equivalent to hemicompactness.**
For a completely regular Hausdorff space $X$, the compact-open space $C(X,[0,1])$ is metrizable
if and only if some sequence of compact subsets of $X$ contains every compact subset in one of
its terms. This hypothesis does not require local compactness or specify a final topology on $X$.

Source: Derived here in connection with the metrization exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, Problem 25.13x, p. 136, which asks to prove a sufficient condition, not this equivalence. -/
theorem metrizable_iff [T35Space X] : MetrizableSpace C(X, unitInterval) ↔
    ∃ K : ℕ → Compacts X, IsCofinal (range K) := by
  constructor
  · intro h; exact at_zero_iff.mp inferInstance
  · rintro ⟨K, cof⟩; have := uniformity_countable (Y := unitInterval) K cof
    exact UniformSpace.metrizableSpace

private lemma cocompact_iff : (cocompact X).IsCountablyGenerated ↔
    ∃ K : ℕ → Compacts X, IsCofinal (range K) := by
  constructor
  · intro h
    obtain ⟨s, hs, hB⟩ := (hasBasis_cocompact (X := X)).exists_antitone_subbasis
    refine ⟨fun n => ⟨s n, hs n⟩, fun L => ?_⟩
    obtain ⟨n, hn⟩ := hB.mem_iff.mp L.isCompact.compl_mem_cocompact
    exact ⟨⟨s n, hs n⟩, ⟨n, rfl⟩, compl_subset_compl.mp hn⟩
  · rintro ⟨K, cof⟩
    suffices hb : (cocompact X).HasBasis (fun _ : ℕ => True) (fun n => (K n : Set X)ᶜ) from
      hb.isCountablyGenerated
    apply hasBasis_cocompact.to_hasBasis
    · intro s hs; obtain ⟨_, ⟨n, rfl⟩, hn⟩ := cof ⟨s, hs⟩
      exact ⟨n, trivial, compl_subset_compl.mpr hn⟩
    · intro n _; exact ⟨_, (K n).isCompact, Subset.rfl⟩

/-- **The point at infinity and the compact-open zero function have countable character together.**
Let $X$ be completely regular and Hausdorff. The constant zero function in $C(X,[0,1])$ with
the compact-open topology has a countable neighborhood base if and only if the added point in
the one-point extension of $X$ has a countable neighborhood base. The one-point extension is
not required to be Hausdorff.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, Problem 25.13x, p. 136. The exercise does not assert a comparison at infinity. -/
theorem at_zero_iff_at_infty [T35Space X] :
    (𝓝 (const X (0 : unitInterval))).IsCountablyGenerated ↔
      (𝓝 (∞ : OnePoint X)).IsCountablyGenerated := by
  rw [at_zero_iff, ← cocompact_iff]
  constructor
  · intro h; rw [OnePoint.nhds_infty_eq, coclosedCompact_eq_cocompact]; infer_instance
  · intro h; have hh : (comap ((↑) : X → OnePoint X) (𝓝 ∞)).IsCountablyGenerated := inferInstance
    simpa only [OnePoint.comap_coe_nhds_infty, coclosedCompact_eq_cocompact] using hh

/-- **On the rational line, compact-open and pointwise maps differ in local countability.**
The space of continuous maps from $\mathbb Q$ to $[0,1]$ with the pointwise topology is first
countable. In the compact-open space of the same maps, the constant zero function has no
countable neighborhood base, and the space is not metrizable.

Source: Derived here as a contrast to the metrization exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, Problem 25.13x, p. 136. The exercise does not concern the rational line. -/
theorem rational_contrast : FirstCountableTopology {g : ℚ → unitInterval // Continuous g} ∧
    ¬ (𝓝 (const ℚ (0 : unitInterval))).IsCountablyGenerated ∧
      ¬ MetrizableSpace C(ℚ, unitInterval) := by
  have hn : ¬ ∃ K : ℕ → Compacts ℚ, IsCofinal (range K) :=
    fun h => Rat.not_countably_generated_cocompact (cocompact_iff.mpr h)
  refine ⟨?_, fun h => hn (at_zero_iff.mp h), fun h => hn (metrizable_iff.mp h)⟩
  have : FirstCountableTopology (ℚ → unitInterval) := inferInstance
  exact Topology.IsEmbedding.subtypeVal.firstCountableTopology

end ContinuousMap.CompactControls
