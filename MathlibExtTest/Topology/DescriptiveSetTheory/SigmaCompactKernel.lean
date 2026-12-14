/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.DescriptiveSetTheory.ClosedBaireCopies
import MathlibExt.Topology.DescriptiveSetTheory.BaireSpaceCharacterization
import Mathlib.Topology.Category.LightProfinite.Sequence
import Mathlib.Tactic

open Set Filter Topology TopologicalSpace Function PiNat PolishKernel

namespace PolishKernelTest

local notation "Seq" => (ℕ → ℕ)

-- A terminal zero stops the word forever; a word without a zero is an infinite branch.
private def words : Set Seq := {x | ∀ i j, i ≤ j → x i = 0 → x j = 0}
private def live : Set words := {x | ∀ i, x.val i ≠ 0}

private lemma word_closed : IsClosed words := by
  have eq : words = ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {x : Seq | x i ≠ 0} ∪ {x | x j = 0} := by
    ext x; simp only [words, mem_ofPred_eq, mem_iInter, mem_union]; grind
  rw [eq]; refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
  exact ((isClosed_discrete {n : ℕ | n ≠ 0}).preimage (continuous_apply (A := fun _ : ℕ ↦ ℕ) i)).union
    (isClosed_singleton.preimage (continuous_apply (A := fun _ : ℕ ↦ ℕ) j))

private def grow (a : Seq) : words := ⟨fun i ↦ a i + 1,fun _ _ _ eq ↦ (Nat.succ_ne_zero _ eq).elim⟩
private lemma full : range grow = live := by
  ext w; constructor
  · rintro ⟨a,rfl⟩ i; exact Nat.succ_ne_zero _
  · intro hw; refine ⟨fun i ↦ w.val i - 1,Subtype.ext (funext fun i ↦ ?_)⟩
    change w.val i - 1 + 1 = w.val i; have := hw i; omega
private lemma grows : IsClosedEmbedding grow := by
  let back (w : words) (i : ℕ) := w.val i - 1
  have cg : Continuous grow := by unfold grow; fun_prop
  have cb : Continuous back := continuous_pi fun i ↦
    (continuous_of_discreteTopology (f := fun n : ℕ ↦ n-1)).comp
      ((continuous_apply (A := fun _ : ℕ ↦ ℕ) i).comp continuous_subtype_val)
  have emb : IsEmbedding grow := (show LeftInverse back grow from fun x ↦ funext fun _ ↦ rfl).isEmbedding cb cg
  refine ⟨emb,?_⟩; rw [full]; have eq : live = ⋂ i, {w : words | w.val i ≠ 0} := by ext; simp [live]
  rw [eq]; apply isClosed_iInter; intro i
  exact (isClosed_discrete {n : ℕ | n ≠ 0}).preimage
    (show Continuous (fun w : words ↦ w.val i) from (continuous_apply i).comp continuous_subtype_val)

private lemma terminal_open {w : words} {n : ℕ} (stop : w.val n = 0) : IsOpen ({w} : Set words) := by
  have eq : ({w} : Set words) = Subtype.val ⁻¹' cylinder w.val (n+1) := by
    ext t; constructor
    · rintro rfl; exact self_mem_cylinder t.val _
    · intro ht; have same := mem_cylinder_iff.mp ht
      apply Subtype.ext; funext i; by_cases h : i < n+1
      · exact same i h
      · have ni : n ≤ i := by omega
        exact (t.prop n i ni ((same n (by omega)).trans stop)).trans (w.prop n i ni stop).symm
  rw [eq]; exact (isOpen_cylinder (fun _ ↦ ℕ) w.val _).preimage continuous_subtype_val

private lemma word_kernel : kernel words = live := by
  apply subset_antisymm
  · intro w k n stop; exact k {w} (terminal_open stop) (mem_singleton w) isCompact_singleton.isSigmaCompact
  · rw [← full]; exact closed_range grows

private lemma dense_stopped : Dense liveᶜ := by
  apply dense_iff_inter_open.mpr; intro U ou ne; obtain ⟨w,hw⟩ := ne
  obtain ⟨V,ov,eq⟩ := isOpen_induced_iff.mp ou
  obtain ⟨_,⟨a,n,rfl⟩,wc,sub⟩ := (isTopologicalBasis_cylinders (fun _ ↦ ℕ)).exists_subset_of_mem_open
    (show w ∈ Subtype.val ⁻¹' V from eq ▸ hw) ov
  let z (i : ℕ) := if i < n then w.val i else 0
  have zw : z ∈ words := by
    intro i j le zi; by_cases jn : j < n
    · have ip := lt_of_le_of_lt le jn
      exact (show z j = 0 by simpa [z,jn] using w.prop i j le (by simpa [z,ip] using zi))
    · simp [z,jn]
  let t : words := ⟨z,zw⟩
  have uv : t.val ∈ V := sub (mem_cylinder_iff.mpr fun i lt ↦ by
    simpa [t,z,lt] using mem_cylinder_iff.mp wc i lt)
  exact ⟨t,eq ▸ uv,fun h ↦ h n (by simp [t,z])⟩

private lemma count_stopped : liveᶜ.Countable := by
  let prefixWord (n : ℕ) (a : Fin n → ℕ) (i : ℕ) := if h : i < n then a ⟨i,h⟩ else 0
  let D := ⋃ n, range (prefixWord n)
  have cd : D.Countable := countable_iUnion fun _ ↦ countable_range _
  apply (cd.preimage (Subtype.val_injective (p := (· ∈ words)))).mono
  intro w h; change ¬ ∀ n, w.val n ≠ 0 at h; push Not at h; obtain ⟨n, hn⟩ := h
  apply mem_iUnion.mpr; refine ⟨n,fun i ↦ w.val i,funext fun i ↦ ?_⟩
  by_cases h : i < n
  · simp [prefixWord,h]
  · simp [prefixWord,h,w.prop n i (by omega) hn]

-- A closed nowhere dense kernel can be nonempty and itself an entire Baire space;
-- isolated finite words are dense, so this is not a disjoint topological sum.
example : PolishSpace words ∧ kernel words = live ∧ (kernel words)ᶜ.Countable ∧
    Dense (kernel words)ᶜ ∧ Nonempty (Seq ≃ₜ kernel words) ∧
    ∀ w : words, w ∉ kernel words → IsOpen ({w} : Set words) := by
  rw [word_kernel]
  refine ⟨word_closed.polishSpace,rfl,count_stopped,dense_stopped,?_,?_⟩
  · rw [← full]; exact ⟨grows.isEmbedding.toHomeomorph⟩
  · intro w h; change ¬ ∀ n, w.val n ≠ 0 at h; push Not at h; obtain ⟨n,hn⟩ := h; exact terminal_open hn

-- Reuse the existing Alexandrov–Urysohn theorem for the *whole kernel* when
-- it happens to be zero-dimensional; the ambient space need not be zero-dimensional.
open MathlibExt.Topology.DescriptiveSetTheory.BaireSpaceCharacterizationWanted in
example {X : Type*} [TopologicalSpace X] [PolishSpace X] (no : ¬ IsSigmaCompact (univ : Set X))
    (zero : IsZeroDimensionalSpace (kernel X)) : Nonempty (kernel X ≃ₜ Seq) := by
  let := (exterior X).1.polishSpace
  let := ((nonempty_iff_ne_empty.mpr (fun k ↦ no ((dichotomy X).2.mpr k)))).to_subtype
  exact baire_space_characterization zero (nowhere X).2

-- Baire space embeds in a compact space, and is closed in its own image,
-- but no copy of it can be closed in this ambient compact product.
example : MetrizableSpace (ℕ → OnePoint ℕ) ∧ (∃ f : Seq → ℕ → OnePoint ℕ, IsEmbedding f ∧ ¬ IsClosed (range f)) ∧
    ¬ ∃ f : Seq → ℕ → OnePoint ℕ, IsClosedEmbedding f := by
  have no : ¬ ∃ f : Seq → ℕ → OnePoint ℕ, IsClosedEmbedding f := by
    rintro ⟨f,e⟩; have k := closed_range e (mem_range_self (f := f) (fun _ ↦ 0))
    exact k univ isOpen_univ trivial isCompact_univ.isSigmaCompact
  let f (a : Seq) (n : ℕ) : OnePoint ℕ := a n
  have emb : IsEmbedding f := IsEmbedding.piMap (A := fun _ : ℕ ↦ ℕ)
    (B := fun _ : ℕ ↦ OnePoint ℕ) fun _ ↦ OnePoint.isOpenEmbedding_coe.isEmbedding
  let : PolishSpace (OnePoint ℕ) := LightProfinite.isClosedEmbedding_natUnionInftyEmbedding.polishSpace
  have pol : PolishSpace (ℕ → OnePoint ℕ) := inferInstanceAs (PolishSpace (∀ _ : ℕ, OnePoint ℕ))
  exact ⟨inferInstance,⟨f,emb,fun c ↦ no ⟨f,⟨emb,c⟩⟩⟩,no⟩

-- In a non-zero-dimensional space even a marked point in the connected factor
-- cannot be removed from its closed Baire copy. Each vertical slice is closed.
example (a : Seq) (t : ℝ) {U : Set (Seq × ℝ)} (o : IsOpen U) (h : (a,t) ∈ U) :
    ∃ f : Seq → Seq × ℝ, IsClosedEmbedding f ∧ f (fun _ ↦ 0) = (a,t) ∧ range f ⊆ U := by
  have emb : IsClosedEmbedding (fun b : Seq ↦ (b,t)) := by
    refine ⟨isEmbedding_prodMkLeft t, ?_⟩
    have eq : range (fun b : Seq ↦ (b,t)) = Prod.snd ⁻¹' ({t} : Set ℝ) := by
      ext ⟨b,u⟩; simp [eq_comm]
    rw [eq]; exact isClosed_singleton.preimage continuous_snd
  exact (marked _).mp (closed_range emb ⟨a,rfl⟩) U o h

end PolishKernelTest
