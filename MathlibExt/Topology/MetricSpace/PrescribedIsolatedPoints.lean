/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Order.CountableSeparating
import Mathlib.Topology.MetricSpace.TransferInstance
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Prescribing the isolated points of a metric on the naturals

Completeness restricts the possible isolated points on a countable set. For compact examples,
a convergent sequence with its limit provides one non-isolated point; products allow finite
or countably infinite sets of non-isolated points. Equivalences put the isolated points at the
specified labels.
-/

public section

open Set Filter Topology TopologicalSpace

namespace Metric

/-- **The isolated points are dense in a countable Baire space with closed points.**
In any countable $T_1$ Baire space, the set of points whose singleton is open is dense.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.1, Exercise 7.1.11(c), p. 263,
https://www.jirka.org/ra/, asks for a metric on the naturals with no isolated point; the
Baire-space obstruction is additional. -/
theorem dense_isolated_points_of_countable_baire (X : Type*) [TopologicalSpace X] [T1Space X]
    [Countable X] [BaireSpace X] : Dense {x : X | IsOpen ({x} : Set X)} := by
  let J := {x : X | ¬ IsOpen ({x} : Set X)}
  have hd (j : J) : Dense ({j.val}ᶜ : Set X) := by
    apply interior_eq_empty_iff_dense_compl.mp
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have he : x = j.val := interior_subset hx
    have hI : interior ({j.val} : Set X) = {j.val} := Subset.antisymm interior_subset
      (singleton_subset_iff.mpr (he ▸ hx))
    exact j.2 (hI ▸ isOpen_interior)
  apply (dense_iInter_of_isOpen (fun j : J ↦ isOpen_compl_singleton) hd).mono
  intro x hx
  by_contra h
  exact (mem_iInter.mp hx (⟨x, h⟩ : J)) rfl

private lemma infinite_isolated {X : Type*} [Countable X] [Infinite X] [MetricSpace X]
    [CompleteSpace X] : {x : X | IsOpen ({x} : Set X)}.Infinite := by
  by_contra hf
  have he := (not_infinite.mp hf).isClosed.dense_iff.mp (dense_isolated_points_of_countable_baire X)
  exact infinite_univ (he ▸ not_infinite.mp hf)

private lemma enat_compact : CompactSpace ℕ∞ := by
  apply isCompact_univ_iff.mp
  have h := ENat.tendsto_natCast_nhds_top.isCompact_insert_range
  have he : insert (⊤ : ℕ∞) (range (Nat.cast : ℕ → ℕ∞)) = univ := by
    apply eq_univ_of_forall
    exact ENat.recTopCoe (mem_insert ..) (fun n ↦ mem_insert_of_mem _ (mem_range_self n))
  rwa [he] at h

private lemma enat_isolated_iff (a : ℕ∞) : IsOpen ({a} : Set ℕ∞) ↔ a ≠ ⊤ := by
  refine ⟨fun ho he ↦ ?_, ENat.isOpen_singleton⟩
  subst a
  obtain ⟨n, hn⟩ := (ENat.tendsto_natCast_nhds_top.eventually
    (ho.mem_nhds (mem_singleton _))).exists
  exact ENat.natCast_ne_top n hn

private lemma prod_isolated_iff {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (a : A) (b : B) : IsOpen ({(a, b)} : Set (A × B)) ↔
      IsOpen ({a} : Set A) ∧ IsOpen ({b} : Set B) := by
  constructor
  · intro ho
    exact ⟨by simpa using isOpenMap_fst _ ho, by simpa using isOpenMap_snd _ ho⟩
  · rintro ⟨ha, hb⟩; simpa using ha.prod hb

private lemma transport_compact {X Y : Type*} [MetricSpace Y] [CompactSpace Y] (S : Set X)
    (T : Set Y) (e₁ : S ≃ T) (e₂ : ↥Sᶜ ≃ ↥Tᶜ) (ht : ∀ y, y ∈ T ↔ IsOpen ({y} : Set Y)) :
    ∃ d : MetricSpace X, letI := d; CompactSpace X ∧ ∀ n, n ∈ S ↔ IsOpen ({n} : Set X) := by
  classical
  let e := (Equiv.Set.sumCompl S).symm.trans ((e₁.sumCongr e₂).trans (Equiv.Set.sumCompl T))
  have hmem (x : X) : x ∈ S ↔ e x ∈ T := by
    obtain ⟨u, rfl⟩ := (Equiv.Set.sumCompl S).surjective x
    cases u with
    | inl a =>
      simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply]
      exact iff_of_true a.2 (e₁ a).2
    | inr b =>
      simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply]
      exact iff_of_false b.2 (e₂ b).2
  let d := e.metricSpace
  let _ := d
  let g : X ≃ᵢ Y := ⟨e, fun _ _ ↦ rfl⟩
  refine ⟨d, g.toHomeomorph.symm.compactSpace, fun n ↦ (hmem n).trans ((ht _).trans ?_)⟩
  have hi := g.toHomeomorph.isOpen_image (s := ({n} : Set X))
  rw [image_singleton] at hi
  exact hi

/-- **Prescribing the isolated points of a countably infinite compact metric space.**
For a given subset $S$ of a countably infinite set $X$, there is a metric making $X$ compact
with its isolated points exactly $S$ if and only if $S$ is infinite and is not all of $X$.
No pre-existing topology on $X$ is prescribed.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.1, Exercise 7.1.11, p. 263,
https://www.jirka.org/ra/, asks for separate metric examples; it does not prescribe a set of
isolated points under compactness. -/
theorem exists_compact_metric_isolated_iff {X : Type*} [Countable X] [Infinite X] (S : Set X) :
    (∃ d : MetricSpace X, letI := d; CompactSpace X ∧ ∀ n, n ∈ S ↔ IsOpen ({n} : Set X)) ↔
      S.Infinite ∧ S ≠ univ := by
  classical
  constructor
  · rintro ⟨d, hc, hs⟩
    let _ := d
    have he : S = {n : X | IsOpen ({n} : Set X)} := Set.ext hs
    refine ⟨he ▸ infinite_isolated, ?_⟩
    intro hall
    let _ : DiscreteTopology X := discreteTopology_iff_isOpen_singleton.mpr fun n ↦
      (hs n).mp (hall ▸ mem_univ n)
    exact infinite_univ (isCompact_univ (X := X)).finite_of_discrete
  · rintro ⟨hS, hnot⟩
    let _ : Infinite S := hS.to_subtype
    have hB : (Sᶜ : Set X).Nonempty := ssubset_univ_iff_nonempty_compl.mp
      (ssubset_iff_subset_ne.mpr ⟨subset_univ _, hnot⟩)
    let _ : Nonempty (Sᶜ : Set X) := hB.to_subtype
    let _ : MetricSpace ℕ∞ := metrizableSpaceMetric ℕ∞
    let _ : CompactSpace ℕ∞ := enat_compact
    by_cases hfin : (Sᶜ : Set X).Finite
    · let _ : Finite (Sᶜ : Set X) := hfin.to_subtype
      let B := (Sᶜ : Set X)
      let _ : TopologicalSpace B := ⊥
      let _ : DiscreteTopology B := ⟨rfl⟩
      let _ : MetricSpace B := metrizableSpaceMetric B
      let T := {p : B × ℕ∞ | p.2 ≠ ⊤}
      let b : B := Classical.choice inferInstance
      let inc (n : ℕ) : T := ⟨(b, n), ENat.natCast_ne_top n⟩
      let _ : Infinite T := Infinite.of_injective inc (fun a b he ↦
        ENat.natCast_inj.mp (congrArg (fun z : T ↦ z.val.2) he))
      let e₂ : B ≃ ↥Tᶜ := {
        toFun := fun b ↦ ⟨(b, ⊤), by simp [T]⟩
        invFun := fun y ↦ y.val.1
        left_inv := fun _ ↦ rfl
        right_inv := fun y ↦ Subtype.ext (Prod.ext rfl (not_not.mp y.2).symm) }
      apply transport_compact S T (Classical.choice nonempty_equiv_of_countable) e₂
      intro p
      rw [prod_isolated_iff, enat_isolated_iff]
      exact (and_iff_right (isOpen_discrete _)).symm
    · let _ : Infinite (Sᶜ : Set X) := (not_finite.mp hfin).to_subtype
      let T := {p : ℕ∞ × ℕ∞ | p.1 ≠ ⊤ ∧ p.2 ≠ ⊤}
      let inc (n : ℕ) : T := ⟨(n,n), ENat.natCast_ne_top _, ENat.natCast_ne_top _⟩
      let acc (n : ℕ) : ↥Tᶜ := ⟨(n, ⊤), by simp [T]⟩
      let _ : Infinite T := Infinite.of_injective inc (fun a b he ↦
        ENat.natCast_inj.mp (congrArg (fun z : T ↦ z.val.1) he))
      let _ : Infinite ↥Tᶜ := Infinite.of_injective acc (fun a b he ↦
        ENat.natCast_inj.mp (congrArg (fun z : ↥Tᶜ ↦ z.val.1) he))
      apply transport_compact S T (Classical.choice nonempty_equiv_of_countable)
        (Classical.choice nonempty_equiv_of_countable)
      intro p
      rw [prod_isolated_iff, enat_isolated_iff, enat_isolated_iff]
      rfl

/-- **Prescribing the isolated points of a countably infinite complete metric space.**
On a countably infinite set $X$ there exists a complete metric in which the open singletons
are exactly those labeled by $S\subseteq X$ if and only if $S$ is infinite.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.1, Exercise 7.1.11(c), p. 263,
https://www.jirka.org/ra/, asks for a metric with no isolated points, without a completeness
requirement. The complete-metric criterion is additional. -/
theorem exists_complete_metric_isolated_iff {X : Type*} [Countable X] [Infinite X] (S : Set X) :
    (∃ d : MetricSpace X, letI := d; CompleteSpace X ∧ ∀ n, n ∈ S ↔ IsOpen ({n} : Set X)) ↔
      S.Infinite := by
  constructor
  · rintro ⟨d, hc, hS⟩
    let _ := d
    have he : S = {n : X | IsOpen ({n} : Set X)} := Set.ext hS
    exact he ▸ infinite_isolated
  · intro hS
    by_cases h : S = univ
    · let e : X ≃ ℕ := Classical.choice nonempty_equiv_of_countable
      let d := e.metricSpace
      let _ := d
      let g : X ≃ᵢ ℕ := ⟨e, fun _ _ ↦ rfl⟩
      exact ⟨d, g.completeSpace, fun n ↦ iff_of_true (h ▸ mem_univ n)
        (g.toHomeomorph.isOpen_image.mp (isOpen_discrete _))⟩
    · obtain ⟨d, hc, he⟩ := (exists_compact_metric_isolated_iff S).mpr ⟨hS, h⟩
      let _ := d
      exact ⟨d, inferInstance, he⟩

end Metric
