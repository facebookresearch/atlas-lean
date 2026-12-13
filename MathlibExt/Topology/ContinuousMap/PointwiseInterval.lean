/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Separation.GDelta
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Analysis.Real.Cardinality

/-! # Countability at the zero map for pointwise convergence -/

public section
open Set Filter Topology TopologicalSpace
namespace ContinuousMap.PointwiseInterval
variable {X : Type*} [TopologicalSpace X]

/- The subtype topology here is inherited from a product, not the compact-open topology. -/
private lemma finite_control {Y : Type*} [TopologicalSpace Y]
    (f : {g : X → Y // Continuous g}) {U : Set {g : X → Y // Continuous g}} (hU : U ∈ 𝓝 f) :
    ∃ F : Finset X, ∀ g : {g : X → Y // Continuous g}, EqOn g.val f.val F → g ∈ U := by
  rw [Topology.IsEmbedding.subtypeVal.isInducing.nhds_eq_comap f] at hU
  obtain ⟨t, ht, h⟩ := Filter.mem_comap.mp hU
  rw [nhds_pi, Filter.mem_pi'] at ht
  obtain ⟨F, A, hA, hsub⟩ := ht
  exact ⟨F, fun g hg => h (hsub fun x hx => (hg hx).symm ▸ mem_of_mem_nhds (hA x))⟩

private lemma bump [CompletelyRegularSpace X] {S : Set X} (hS : IsClosed S) {x : X} (hx : x ∉ S) :
    ∃ f : {g : X → unitInterval // Continuous g}, EqOn f.val 0 S ∧ f.val x = 1 := by
  obtain ⟨g, hg, gx, gS⟩ := CompletelyRegularSpace.completely_regular x S hS hx
  refine ⟨⟨unitInterval.symm ∘ g, unitInterval.continuous_symm.comp hg⟩, ?_, ?_⟩
  · intro y hy; change unitInterval.symm (g y) = 0; rw [gS hy]; exact unitInterval.symm_one
  · change unitInterval.symm (g x) = 1; rw [gx]; exact unitInterval.symm_zero

/-- **A countable local base at the pointwise zero map detects a countable domain.**
Let $X$ be completely regular and $T_1$. Give the continuous maps $X\to[0,1]$ the topology
of pointwise convergence. The constant zero map has a countable neighborhood base if and only
if $X$ is countable. Each neighborhood of zero contains all continuous functions vanishing
on some finite set. At any point outside that finite set, one of these functions takes the
value one.

Source: Derived here in solving the interval case posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, Problem 25.7x, p. 135. The general criterion is not the statement of that exercise. -/
theorem countable_basis_iff [T35Space X] :
    (𝓝 (⟨0, continuous_const⟩ : {g : X → unitInterval // Continuous g})).IsCountablyGenerated ↔
      Countable X := by
  let z : {g : X → unitInterval // Continuous g} := ⟨0, continuous_const⟩
  change (𝓝 z).IsCountablyGenerated ↔ _
  constructor
  · intro h
    obtain ⟨B, hB⟩ := (𝓝 z).exists_antitone_basis
    choose F hF using fun n => finite_control z (hB.mem n)
    let S : Set X := ⋃ n, (F n : Set X)
    have cnt : S.Countable := countable_iUnion fun n => (F n).countable_toSet
    suffices S = univ by exact countable_univ_iff.mp (this ▸ cnt)
    apply eq_univ_of_forall; intro x; by_contra hx
    let U := {f : {g : X → unitInterval // Continuous g} | f.val x ≠ 1}
    have op : IsOpen U := isClosed_singleton.isOpen_compl.preimage
      ((continuous_apply x).comp continuous_subtype_val)
    have uz : U ∈ 𝓝 z := op.mem_nhds (zero_ne_one : (0 : unitInterval) ≠ 1)
    obtain ⟨n, _, hn⟩ := hB.toHasBasis.mem_iff.mp uz
    have hn' : x ∉ (F n : Set X) := fun e => hx (mem_iUnion.mpr ⟨n, e⟩)
    obtain ⟨g, hg, gx⟩ := bump (F n).finite_toSet.isClosed hn'
    exact (hn (hF n g hg)) gx
  · intro h
    have : FirstCountableTopology (X → unitInterval) := inferInstance
    have : FirstCountableTopology {g : X → unitInterval // Continuous g} :=
      Topology.IsEmbedding.subtypeVal.firstCountableTopology
    exact FirstCountableTopology.nhds_generated_countable z

/-- **The pointwise zero singleton is a G-delta exactly on separable domains.**
Let $X$ be completely regular. In the pointwise topology on continuous maps $X\to[0,1]$,
the singleton consisting of the constant zero map is a $G_\delta$ set if and only if $X$ has
a countable dense subset. A continuous function vanishing on a dense set vanishes everywhere.
Conversely, if countably many open sets isolate the zero map, take the union of their finite
coordinate controls. A continuous function would distinguish any point outside the closure
of that countable union from the whole union, so the union must be dense.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, Problem 25.7x, p. 135. The exercise concerns the two interval mapping spaces,
not this general criterion. -/
theorem singleton_isGδ_iff [CompletelyRegularSpace X] :
    IsGδ ({(⟨0, continuous_const⟩ : {g : X → unitInterval // Continuous g})} : Set _) ↔
      SeparableSpace X := by
  let z : {g : X → unitInterval // Continuous g} := ⟨0, continuous_const⟩
  change IsGδ {z} ↔ _
  constructor
  · intro h
    obtain ⟨U, op, he⟩ := h.eq_iInter_nat
    have hz (n : ℕ) : z ∈ U n := by
      have hz := mem_singleton z; rw [he] at hz; exact mem_iInter.mp hz n
    choose F hF using fun n => finite_control z ((op n).mem_nhds (hz n))
    let S : Set X := ⋃ n, (F n : Set X)
    refine ⟨S, countable_iUnion fun n => (F n).countable_toSet, ?_⟩
    intro x; by_contra hx
    obtain ⟨g, hg, gx⟩ := bump isClosed_closure hx
    have hall : g ∈ ⋂ n, U n := mem_iInter.mpr fun n => hF n g
      (hg.mono fun y hy => subset_closure (mem_iUnion.mpr ⟨n, hy⟩))
    rw [← he] at hall
    have eg : g = z := hall
    subst g; exact zero_ne_one gx
  · intro h
    obtain ⟨S, cnt, hd⟩ := exists_countable_dense X
    have eq : {z} = ⋂ x ∈ S, {g : {f : X → unitInterval // Continuous f} | g.val x = 0} := by
      ext g; simp only [mem_singleton_iff, mem_iInter, mem_ofPred_eq]
      constructor
      · rintro rfl _ _; rfl
      · intro hx; apply Subtype.ext
        exact Continuous.ext_on hd g.property z.property (fun x hxS => hx x hxS)
    rw [eq]
    apply IsGδ.biInter cnt
    intro x _
    change IsGδ ((fun g : {f : X → unitInterval // Continuous f} => g.val x) ⁻¹' {0})
    exact (isClosed_singleton (x := (0 : unitInterval))).isGδ.preimage
      ((continuous_apply x).comp continuous_subtype_val)

/-- **Pointwise and compact-open spaces of continuous interval maps are not homeomorphic.**
On the set of continuous self-maps of $[0,1]$, the compact-open topology is metrizable,
whereas the pointwise topology has no countable neighborhood base at the constant zero map.
Thus no homeomorphism exists between the two spaces, even one that moves the zero map.

Source: Posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, Problem 25.7x, p. 135 (compact-open and pointwise topologies are defined just above). -/
theorem not_homeomorphic :
    ¬ Nonempty (C(unitInterval, unitInterval) ≃ₜ
      {g : unitInterval → unitInterval // Continuous g}) := by
  rintro ⟨e⟩
  have := e.symm.isEmbedding.firstCountableTopology
  have h : Countable unitInterval := countable_basis_iff.mp inferInstance
  exact (not_le_of_gt zero_lt_one) (Cardinal.Real.Icc_countable_iff.mp (Set.countable_coe_iff.mp h))

end ContinuousMap.PointwiseInterval
