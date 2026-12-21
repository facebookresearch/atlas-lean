/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.BranchSpace
public import Mathlib.Data.Stream.Init
import Mathlib.Topology.DiscreteSubset
import Mathlib.Tactic

/-! # The binary tree branch space -/

public noncomputable section

open Set Topology TopologicalSpace

namespace BranchSpace

local notation "L" => Sum.inl (α := List Bool) (β := Stream' Bool)
local notation "R" => Sum.inr (α := List Bool) (β := Stream' Bool)
local notation "branches" => fun w : Stream' Bool ↦ range (fun n : ℕ ↦ Stream'.take n w)

private lemma infinite_prefixes (w : Stream' Bool) : (branches w).Infinite :=
  infinite_range_of_injective fun i j he ↦ by
    simpa [Stream'.length_take] using congrArg List.length he

private lemma prefixes_ad : Pairwise fun u v ↦ (branches u ∩ branches v).Finite := by
  intro u v huv
  obtain ⟨k, hk⟩ := Function.ne_iff.mp huv
  apply ((finite_Iic k).image (fun n ↦ u.take n)).subset
  rintro _ ⟨⟨n, rfl⟩, m, he⟩
  have he' : m = n := by simpa [Stream'.length_take] using congrArg List.length he
  subst m; refine ⟨n, ?_, rfl⟩
  change n ≤ k
  by_contra! hn
  have hopt := congrArg (fun l : List Bool ↦ l[k]?) he
  simp only [Stream'.getElem?_take hn, Option.some.injEq] at hopt
  exact hk hopt.symm

/-- **A separable branch space with an uncountable closed discrete subspace.**

Take all finite binary words as isolated points. For each infinite binary sequence adjoin a
point whose basic neighborhoods contain that point and all but finitely many of its finite
prefixes. The resulting space is separable and locally compact Hausdorff. The subspace of
infinite sequences is closed and discrete, and is not separable in its own topology.

Source: An example of nonhereditary separability is posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §16, Problem 16.5, p. 88; it
does not prescribe this construction. The classical binary prefix family is that of V. de
Oliveira Rodrigues, V. dos Santos Ronchim and P. Szeptycki,
[*Special sets of reals and weak forms of normality on Isbell–Mrówka spaces*](https://arxiv.org/pdf/2112.09830v1),
(2021), §1, p. 1 (the space), and Definition 2.1, p. 3 (the branches), taking all binary
sequences. -/
theorem binary_example : let _ := topology branches
    SeparableSpace (List Bool ⊕ Stream' Bool) ∧ T2Space (List Bool ⊕ Stream' Bool) ∧
      LocallyCompactSpace (List Bool ⊕ Stream' Bool) ∧ IsClosed (range R) ∧
      DiscreteTopology (range R) ∧ ¬ SeparableSpace (range R) := by
  let := topology branches
  have ht := (hausdorff_iff branches).1.mpr prefixes_ad
  have hcore : DenseRange L := by
    rintro (d | i)
    · exact subset_closure (mem_range_self d)
    · apply mem_closure_iff.mpr
      intro U ho hu; by_contra hn
      apply infinite_prefixes i
      apply (ho i hu).subset
      intro d hd; exact ⟨hd, fun hm ↦ hn ⟨L d, hm, mem_range_self d⟩⟩
  refine ⟨SeparableSpace.of_denseRange L hcore, ht, (hausdorff_iff branches).2, ?_, ?_, ?_⟩
  · apply isOpen_compl_iff.mp; intro i hi
    exact (hi (mem_range_self i)).elim
  · apply discreteTopology_subtype_iff'.mpr
    rintro _ ⟨i, rfl⟩; refine ⟨insert (R i) (range L), ?_, ?_⟩
    · intro j _; apply finite_empty.subset; rintro d ⟨_, hn⟩
      exact (hn (mem_insert_of_mem _ (mem_range_self d))).elim
    · ext z; cases z <;> simp
  · intro hs
    have hh := ((separable_iff branches (range R)).mp hs).2
    have hc : (univ : Set (Stream' Bool)).Countable := hh.mono (by simp)
    have : Countable (ℕ → Bool) := countable_univ_iff.mp hc
    obtain ⟨f, hf⟩ := countable_iff_exists_surjective.mp this
    obtain ⟨b, hb⟩ := Function.exists_fixed_point_of_surjective f hf Bool.not
    exact Bool.not_ne_self b hb

end BranchSpace
