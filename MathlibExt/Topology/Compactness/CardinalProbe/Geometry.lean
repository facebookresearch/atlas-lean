/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactness.CardinalProbe.Detection
import Mathlib.Tactic

/-!
# The finite-tag probe is not a one-point compactification
-/

public noncomputable section
open Set Function Filter Topology TopologicalSpace Cardinal
open scoped Cardinal
namespace Topology.CardinalProbe

universe u v w

variable {I : Type u}
attribute [local instance] tailTopology

lemma tag_set_open (S : Set (Option (Finset I))) (h : none ∉ S) : IsOpen S := by
  apply isOpen_iff_mem_nhds.mpr; rintro (_|F) hx
  · exact (h hx).elim
  · rw [at_tag]; exact hx

lemma clopen_tail (F : Finset I) : IsClopen (tail F) :=
  ⟨isOpen_compl_iff.mp (tag_set_open _ (by simp [tail])), open_tail F⟩

private lemma away_finite {S : Set (Option (Finset I))} (c : IsCompact S)
    (none_out : none ∉ S) : S.Finite := by
  apply c.finite; constructor; apply discreteTopology_iff_isOpen_singleton.mpr; rintro ⟨q, hq⟩
  have op : IsOpen ({q} : Set (Option (Finset I))) :=
    tag_set_open _ (fun eq => none_out (eq.symm ▸ hq))
  convert op.preimage (continuous_subtype_val (p := (· ∈ S))) using 1; ext; simp [Subtype.ext_iff]

/-- **A compact subset of the finite-tag probe has only finitely many points outside each tail.**
Here $P_I$ is the set of finite subsets of $I$ together with one extra point $\infty$; every
finite subset is an isolated point, and the neighborhoods of $\infty$ are exactly the sets
that contain $\infty$ and, for some finite $F\subseteq I$, every finite $G\supseteq F$.
For finite $F\subseteq I$, the tail of $F$ is $T_F=\{\infty\}\cup\{G : F\subseteq G\}$. A subset
$S$ of $P_I$ is compact if and only if $S$ is finite when it does not contain $\infty$, and
$S\setminus T_F$ is finite for every finite $F\subseteq I$.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, 20.18–20.19, printed p. 109, for context on closed projections with a compact factor.
The cardinal test here is derived. -/
theorem compact_tags (S : Set (Option (Finset I))) : IsCompact S ↔
    (none ∉ S → S.Finite) ∧ (∀ F : Finset I, (S \ tail F).Finite) := by
  classical
  constructor
  · intro c; refine ⟨away_finite c, fun F => ?_⟩
    apply away_finite (c.inter_right (clopen_tail F).isOpen.isClosed_compl)
    simp [tail]
  · rintro ⟨outside, fin⟩; by_cases hn : none ∈ S
    · apply isCompact_of_finite_subcover; intro J U op cov
      obtain ⟨j, hj⟩ := mem_iUnion.mp (cov hn)
      obtain ⟨F, _, sub⟩ := at_limit.mem_iff.mp ((op j).mem_nhds hj)
      obtain ⟨T, hT⟩ := (fin F).isCompact.elim_finite_subcover U op (fun _ hx => cov hx.1)
      refine ⟨insert j T, ?_⟩; intro x hx; by_cases inside : x ∈ tail F
      · exact mem_iUnion₂.mpr ⟨j, Finset.mem_insert_self .., sub inside⟩
      · obtain ⟨i, hi, mem⟩ := mem_iUnion₂.mp (hT ⟨hx, inside⟩)
        exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hi, mem⟩
    · exact (outside hn).isCompact

lemma probe_noncompact (I : Type u) [Infinite I] : ¬ CompactSpace (Option (Finset I)) := by
  classical
  intro h; let a : I := Classical.arbitrary I
  have fin := ((compact_tags Set.univ).mp isCompact_univ).2 {a}
  let s (i : I) : Option (Finset I) := some {i}
  have inj : Injective s := fun _ _ e => Finset.singleton_injective (Option.some.inj e)
  apply Set.infinite_univ (α := I)
  apply (finite_singleton a).union (fin.preimage inj.injOn) |>.subset
  intro x _; by_cases eq : x = a
  · exact Or.inl eq
  · refine Or.inr ⟨trivial, fun H => ?_⟩
    exact eq (Finset.mem_singleton.mp (Finset.singleton_subset_iff.mp (H _ rfl))).symm

end Topology.CardinalProbe
