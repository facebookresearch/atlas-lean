/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Tactic

/-! # Countable coordinates separating the fibers of a compact Hausdorff map -/

public noncomputable section

open Topology TopologicalSpace Set Function unitInterval

namespace RelativeDiagonal

variable {X Y : Type*} [TopologicalSpace X]

local notation "Pairs(" f ")" => Subtype (fun p : _ × _ ↦ f (Prod.fst p) = f (Prod.snd p))
local notation "Diag(" f ")" =>
  Set.ofPred (fun p : Pairs(f) ↦ Prod.fst (Subtype.val p) = Prod.snd (Subtype.val p))

private lemma compact_pairs [CompactSpace X] [TopologicalSpace Y] [T2Space Y] {f : X → Y}
    (hf : Continuous f) : CompactSpace Pairs(f) :=
  isCompact_iff_compactSpace.mp
    (isClosed_eq (hf.comp continuous_fst) (hf.comp continuous_snd)).isCompact

/-- **The relative diagonal and the unequal pairs in a fiber.**

Let $f:X\to Y$ be continuous from a compact Hausdorff space into a Hausdorff space. In the
subspace of $X\times X$ consisting of pairs with equal image under $f$, the diagonal is a
countable intersection of open sets exactly when its complement is a countable union of
compact sets. No surjectivity assumption is made.

Source: Derived here for the relative diagonal. The classical absolute metrization result of
Šneĭder is recalled by A. Bella and S. Spadaro,
[*A note on rank 2 diagonals*](https://arxiv.org/pdf/1811.02386), §1, p. 1. -/
theorem sigma_compact_iff [CompactSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} (hf : Continuous f) : IsGδ Diag(f) ↔ IsSigmaCompact (Diag(f)ᶜ) := by
  let := compact_pairs hf
  constructor
  · intro h; obtain ⟨U, ho, he⟩ := h.eq_iInter_nat
    rw [he, compl_iInter]
    exact isSigmaCompact_iUnion_of_isCompact _ fun n ↦ (ho n).isClosed_compl.isCompact
  · rintro ⟨K, hk, he⟩
    have eq : Diag(f) = ⋂ n, (K n)ᶜ := by rw [← compl_iUnion, he, compl_compl]
    rw [eq]; exact IsGδ.iInter_of_isOpen fun n ↦ (hk n).isClosed.isOpen_compl

/-- **Choosing countably many coordinates to separate points in the same fiber.**

Let $X$ be a completely regular Hausdorff space and $f$ any function on $X$. Give pairs of
points with the same $f$-value the subspace topology from $X\times X$. If the locus of unequal
pairs is Lindelöf, there is a sequence of continuous functions $X\to[0,1]$ that separates every
such pair. No topology on the codomain or compactness of $X$ is required.

Source: Derived here for the relative diagonal. For context on ordinary countable embedding and
metrization theorems see O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§16, 16.Yx–Zx, p. 91; those problems do not concern fiberwise separation. -/
theorem countable_coordinates [T35Space X] (f : X → Y) (h : IsLindelof (Diag(f)ᶜ)) :
    ∃ u : ℕ → C(X, I), ∀ x y, f x = f y → x ≠ y → ∃ n, u n x ≠ u n y := by
  let U (g : C(X, I)) := {p : Pairs(f) | g p.val.1 ≠ g p.val.2}
  have ho (g : C(X, I)) : IsOpen (U g) :=
    (isClosed_eq (g.continuous.comp (continuous_fst.comp continuous_subtype_val))
      (g.continuous.comp (continuous_snd.comp continuous_subtype_val))).isOpen_compl
  have hc : Diag(f)ᶜ ⊆ ⋃ g, U g := by
    intro p hp
    obtain ⟨g, hg, hn⟩ := separatesPoints_continuous_of_t35Space_Icc
      (show p.val.1 ≠ p.val.2 from hp)
    exact mem_iUnion.mpr ⟨⟨g, hg⟩, hn⟩
  obtain ⟨u, hu⟩ := h.indexed_countable_subcover U ho hc
  refine ⟨u, fun x y hxy hn ↦ ?_⟩
  exact mem_iUnion.mp (hu (show (⟨(x,y), hxy⟩ : Pairs(f)) ∈ Diag(f)ᶜ from hn))

private lemma coords_delta (f : X → Y) {g : X → ℕ → I} (hg : Continuous g)
    (hinj : Injective (fun x ↦ (f x, g x))) : IsGδ Diag(f) := by
  let j (p : Pairs(f)) := (g p.val.1, g p.val.2)
  have hc : Continuous j := (hg.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (hg.comp (continuous_snd.comp continuous_subtype_val))
  have he : Diag(f) = j ⁻¹' diagonal (ℕ → I) := by
    ext p; change p.val.1 = p.val.2 ↔ g p.val.1 = g p.val.2
    exact ⟨congrArg g, fun h ↦ hinj (Prod.ext p.prop h)⟩
  rw [he]; exact IsGδ.preimage hc isClosed_diagonal.isGδ

private lemma cube_of_lindelof [T35Space X] (f : X → Y) (h : IsLindelof (Diag(f)ᶜ)) :
    ∃ g : C(X, ℕ → I), Injective (fun x ↦ (f x, g x)) := by
  obtain ⟨u, hu⟩ := countable_coordinates f h
  let g : C(X, ℕ → I) := ⟨fun x n ↦ u n x, continuous_pi fun n ↦ (u n).continuous⟩
  refine ⟨g, fun {x y} he ↦ ?_⟩
  by_contra hn
  obtain ⟨n, hne⟩ := hu x y (congrArg Prod.fst he) hn
  exact hne (congrFun (congrArg Prod.snd he) n)

/-- **Embedding a compact Hausdorff space in a Hilbert cube over a prescribed base.**

Let $f:X\to Y$ be continuous with $X$ compact Hausdorff and $Y$ Hausdorff. There is a continuous
map $g:X\to[0,1]^{\mathbb N}$ such that $x\mapsto(f(x),g(x))$ is a closed embedding if and
only if the diagonal is a countable intersection of open sets relative to the space of pairs
$(x,x')$ with $f(x)=f(x')$. The base $Y$ need not be metrizable, and $f$ need not be onto.

Source: Derived here; the constant-map case gives the classical Šneĭder theorem, as recalled in
A. Bella and S. Spadaro, [*A note on rank 2 diagonals*](https://arxiv.org/pdf/1811.02386),
§1, p. 1. -/
theorem embedding_iff [CompactSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} (hf : Continuous f) : IsGδ Diag(f) ↔
    ∃ g : C(X, ℕ → I), IsClosedEmbedding (fun x ↦ (f x, g x)) := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := cube_of_lindelof f (((sigma_compact_iff hf).mp h).isLindelof)
    exact ⟨g, (hf.prodMk g.continuous).isClosedEmbedding hg⟩
  · rintro ⟨g, h⟩; exact coords_delta f g.continuous h.injective

/-- **Lindelöfness of unequal pairs in a fiber.**

For a continuous map $f$ from a compact Hausdorff space $X$ into a Hausdorff space, consider
all ordered pairs $(x,y)$ with $f(x)=f(y)$. In this pair space the diagonal is a countable
intersection of open sets if and only if its complement is Lindelöf: every open cover of the
unequal pairs has a countable subcover.

Source: Derived here for the relative diagonal. The absolute compact Hausdorff theorem of
Šneĭder is stated in A. Bella and S. Spadaro,
[*A note on rank 2 diagonals*](https://arxiv.org/pdf/1811.02386), §1, p. 1. -/
theorem lindelof_iff [CompactSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} (hf : Continuous f) : IsGδ Diag(f) ↔ IsLindelof (Diag(f)ᶜ) := by
  refine ⟨fun h ↦ ((sigma_compact_iff hf).mp h).isLindelof, fun h ↦ ?_⟩
  obtain ⟨g, hg⟩ := cube_of_lindelof f h
  exact coords_delta f g.continuous hg

/-- **Šneĭder's metrization theorem for compact Hausdorff spaces.**

A compact Hausdorff space $X$ is metrizable exactly when its diagonal in $X\times X$ is a
countable intersection of open sets in the product topology.

Source: V. Šneĭder's classical theorem (1945), as stated by A. Bella and S. Spadaro,
[*A note on rank 2 diagonals*](https://arxiv.org/pdf/1811.02386), §1, p. 1 (reference [14]).
O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§16, 16.Yx–Zx, p. 91, discuss second-countable embedding and metrization instead. -/
theorem sneider [CompactSpace X] [T2Space X] : IsGδ (diagonal X) ↔ MetrizableSpace X := by
  constructor
  · intro h
    let f : X → Unit := fun _ ↦ ()
    have hd : IsGδ Diag(f) := IsGδ.preimage continuous_subtype_val h
    obtain ⟨u, hu⟩ := countable_coordinates f ((lindelof_iff (f := f) continuous_const).mp hd)
    exact Metric.PiNatEmbed.TopologicalSpace.MetrizableSpace.of_countable_separating
      (fun n ↦ (u n : X → I)) (fun n ↦ (u n).continuous) (fun {x y} hxy ↦ hu x y rfl hxy)
  · intro h; exact isClosed_diagonal.isGδ

end RelativeDiagonal
