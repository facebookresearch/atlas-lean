/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Category.LightProfinite.Sequence
import Mathlib.Topology.MetricSpace.Gluing
import Mathlib.Tactic

/-! # Arens' two-stage space and its sequential closures -/

public noncomputable section

open Set Filter Topology TopologicalSpace Function
open scoped OnePoint

namespace Arens

local notation "S₂" => Option (ℕ × Option ℕ)
local notation "apex" => (none : S₂)
local notation "mid" => fun i : ℕ ↦ (some (i, none) : S₂)
local notation "leaf" => fun i k : ℕ ↦ (some (i, some k) : S₂)

/-- **The identification map for the two-level Arens space.**

Take a disjoint topological sum of convergent sequences: one stem and one row for each natural
number. Send the stem limit to an apex and the $i$th stem term to the center of row $i$. The
limit of row $i$ goes to that same center; its $k$th term goes to the isolated leaf $(i,k)$.

Source: Presentation of the classical Arens space described by F. Lin and R. Shen,
[*On rectifiable spaces and paratopological groups*](https://arxiv.org/pdf/1110.0082v2) (2012),
Definition 2.3(2), p. 2. The identification map is made explicit here. -/
@[expose]
def paste : (Σ _ : Option ℕ, OnePoint ℕ) → S₂
  | ⟨none, z⟩ => OnePoint.elim z apex mid
  | ⟨some i, z⟩ => OnePoint.elim z (mid i) (leaf i)

/-- **The topology of Arens' two-level space.**

The leaves $(i,k)$ are isolated. A neighborhood of a row center $p_i$ contains a tail of its
row. A basic neighborhood of the apex consists of the apex and a neighborhood of $p_i$ for
every sufficiently large $i$; the cutoff inside each row can depend on $i$. Equivalently,
give the space the quotient topology from the disjoint sum of the stem and the rows.

Source: Classical Arens space $S_2$; F. Lin and R. Shen,
[*On rectifiable spaces and paratopological groups*](https://arxiv.org/pdf/1110.0082v2) (2012),
Definition 2.3(2), p. 2. -/
@[expose, instance_reducible]
def topology : TopologicalSpace S₂ := TopologicalSpace.coinduced paste inferInstance

attribute [local instance] topology

private lemma onto : Surjective paste := by
  rintro (_ | ⟨i, _ | k⟩)
  · exact ⟨⟨none, ∞⟩, rfl⟩
  · exact ⟨⟨none, OnePoint.some i⟩, rfl⟩
  · exact ⟨⟨some i, OnePoint.some k⟩, rfl⟩

private lemma quotient : IsQuotientMap paste := ⟨⟨rfl⟩, onto⟩

private lemma op (U : Set S₂) : IsOpen U ↔
    (apex ∈ U → ∀ᶠ i in atTop, mid i ∈ U) ∧ ∀ i, mid i ∈ U → ∀ᶠ k in atTop, leaf i k ∈ U := by
  change IsOpen (paste ⁻¹' U) ↔ _
  rw [isOpen_sigma_iff, Option.forall]
  simp only [OnePoint.isOpen_def, isOpen_discrete, and_true, isCompact_iff_finite,
    ← Nat.cofinite_eq_atTop, eventually_cofinite]
  rfl

private lemma closed (F : Set S₂) : IsClosed F ↔
    (apex ∉ F → (mid ⁻¹' F).Finite) ∧ ∀ i, mid i ∉ F → (leaf i ⁻¹' F).Finite := by
  rw [← isOpen_compl_iff, op, ← Nat.cofinite_eq_atTop]
  simp only [mem_compl_iff, eventually_cofinite, Classical.not_not]; rfl

private lemma stem_lim : Tendsto mid atTop (𝓝 apex) :=
  tendsto_nhds.mpr fun U hU hu ↦ ((op U).mp hU).1 hu

private lemma row_lim (i : ℕ) : Tendsto (leaf i) atTop (𝓝 (mid i)) :=
  tendsto_nhds.mpr fun U hU hu ↦ ((op U).mp hU).2 i hu

private lemma from_inf {u : ℕ → S₂} {x : S₂} {S : Set S₂} (hu : Tendsto u atTop (𝓝 x))
    (hh : (u ⁻¹' S).Infinite) : x ∈ seqClosure S := by
  obtain ⟨φ, hφ, hm⟩ := extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.mpr hh)
  exact ⟨u ∘ φ, hm, hu.comp hφ.tendsto_atTop⟩

private lemma closed_row (i : ℕ) : IsClosed (range (fun k : Option ℕ ↦ (some (i,k) : S₂))) := by
  rw [closed]; constructor
  · intro _; apply (finite_singleton i).subset; rintro j ⟨k, h⟩
    exact (congrArg Prod.fst (Option.some.inj h)).symm
  · intro j hj; apply finite_empty.subset; rintro k ⟨t, h⟩
    have he := congrArg Prod.fst (Option.some.inj h)
    exact (hj ⟨none, by simp_all⟩).elim

-- A sequence converging to the apex eventually avoids every individual closed row.
-- Its leaf values in each row therefore form a finite set, all of which may be excluded at once.
private lemma eventually_stem {u : ℕ → S₂} (hu : Tendsto u atTop (𝓝 apex)) :
    ∀ᶠ n in atTop, u n ∈ insert apex (range mid) := by
  let F := range u ∩ (range (fun z : ℕ × ℕ ↦ leaf z.1 z.2))
  have hF : IsClosed F := by
    apply (closed F).mpr; constructor
    · intro _; apply finite_empty.subset; rintro i ⟨_, z, h⟩; simp at h
    · intro i _
      have he := hu.eventually ((closed_row i).isOpen_compl.mem_nhds (by simp))
      rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at he
      have H : (leaf i) '' (leaf i ⁻¹' F) ⊆ u '' {n | ¬ u n ∈ (range (fun k : Option ℕ ↦
          (some (i,k) : S₂)))ᶜ} := by
        rintro _ ⟨k, ⟨⟨n, hn⟩, _⟩, rfl⟩
        exact ⟨n, fun h ↦ h (hn ▸ mem_range_self (some k)), hn⟩
      exact (finite_image_iff (f := leaf i) (by intro a _ b _ h; simpa using h)).mp
        ((he.image u).subset H)
  have ht := hu.eventually (hF.isOpen_compl.mem_nhds (by simp [F]))
  filter_upwards [ht] with n hn
  cases he : u n with
  | none => exact .inl rfl
  | some z => rcases z with ⟨i, _ | k⟩
              · exact .inr ⟨i, rfl⟩
              · exact (hn ⟨mem_range_self n, ⟨(i,k), he.symm⟩⟩).elim

/-- **Membership in one sequential closure in Arens' space.**

For any subset $A$ of $S_2$, the sequential closure retains exactly the leaves in $A$. It
contains a center $p_i$ exactly when $p_i\in A$ or row $i$ has infinitely many leaves in $A$.
It contains the apex exactly when the apex is already in $A$ or infinitely many centers belong
to $A$ itself.

Source: Computed here in the classical Arens space described by F. Lin and R. Shen,
[*On rectifiable spaces and paratopological groups*](https://arxiv.org/pdf/1110.0082v2) (2012),
Definition 2.3(2), p. 2 (the topology). -/
theorem sequential_membership (A : Set S₂) :
    (∀ i k, leaf i k ∈ seqClosure A ↔ leaf i k ∈ A) ∧
    (∀ i, mid i ∈ seqClosure A ↔ mid i ∈ A ∨ (leaf i ⁻¹' A).Infinite) ∧
    (apex ∈ seqClosure A ↔ apex ∈ A ∨ (mid ⁻¹' A).Infinite) := by
  classical
  constructor
  · intro i k; refine ⟨fun h ↦ ?_, fun h ↦ subset_seqClosure h⟩
    have ho : IsOpen ({leaf i k} : Set S₂) := (op _).mpr (by simp)
    obtain ⟨u, hs, hu⟩ := h
    obtain ⟨n, hn⟩ := (hu.eventually (ho.mem_nhds (mem_singleton _))).exists
    exact (show u n = leaf i k from hn) ▸ hs n
  constructor
  · intro i; refine ⟨fun h ↦ ?_, ?_⟩
    · by_contra! bad
      let U : Set S₂ := insert (mid i) (leaf i '' (leaf i ⁻¹' A)ᶜ)
      have ho : IsOpen U := by
        apply (op _).mpr; constructor
        · simp [U]
        · intro j hj; have eq : j = i := by simpa [U] using hj
          subst j; filter_upwards [show ∀ᶠ k in atTop, k ∉ leaf i ⁻¹' A from by
            rw [← Nat.cofinite_eq_atTop]; exact bad.2.compl_mem_cofinite] with k hk
          exact mem_insert_of_mem _ ⟨k, hk, rfl⟩
      obtain ⟨_, hu, hs⟩ := mem_closure_iff.mp (seqClosure_subset_closure h) U ho (mem_insert _ _)
      rcases hu with rfl | ⟨k, hk, rfl⟩
      · exact bad.1 hs
      · exact hk hs
    · rintro (hm | hi)
      · exact subset_seqClosure hm
      · exact from_inf (row_lim i) hi
  · refine ⟨fun h ↦ ?_, ?_⟩
    · obtain ⟨u, hs, hu⟩ := h
      by_contra! bad
      have he := eventually_stem hu
      have hm (i : ℕ) : ∀ᶠ n in atTop, u n ≠ mid i := by
        filter_upwards [hu.eventually ((closed_row i).isOpen_compl.mem_nhds (by simp))] with n hn
        exact fun e ↦ hn (e ▸ mem_range_self none)
      obtain ⟨n, hn, hne⟩ := (he.and ((eventually_all_finite bad.2).mpr fun i _ ↦ hm i)).exists
      rcases hn with eq | ⟨i, eq⟩
      · exact bad.1 (eq ▸ hs n)
      · exact hne i (show mid i ∈ A from eq.symm ▸ hs n) eq.symm
    · rintro (ha | hi)
      · exact subset_seqClosure ha
      · exact from_inf stem_lim hi

private lemma leaves (S : Set S₂) (i : ℕ) : leaf i ⁻¹' seqClosure S = leaf i ⁻¹' S :=
  Set.ext fun k ↦ (sequential_membership S).1 i k

private lemma centers (S : Set S₂) : mid ⁻¹' seqClosure S =
    mid ⁻¹' S ∪ {i | (leaf i ⁻¹' S).Infinite} :=
  Set.ext fun i ↦ (sequential_membership S).2.1 i

private lemma centers_stable (S : Set S₂) :
    mid ⁻¹' seqClosure (seqClosure S) = mid ⁻¹' seqClosure S := by
  rw [centers (seqClosure S)]; simp_rw [leaves]; rw [centers, union_assoc, union_self]

/-- **Two rounds of sequential closure in Arens' space.**

For every subset $A$ of the two-level Arens space $S_2$, its ordinary closure equals the
sequential closure of its sequential closure. The apex is in the ordinary closure precisely
when it already belongs to $A$ or infinitely many rows either have their center in $A$ or
contain infinitely many leaves of $A$.

Source: The classical order-two phenomenon for Arens' space, formalized here. F. Lin and
R. Shen, [*On rectifiable spaces and paratopological groups*](https://arxiv.org/pdf/1110.0082v2)
(2012), Definition 2.3(2), p. 2, gives the topology. The explicit closure test is derived here. -/
theorem two_rounds (S : Set S₂) : closure S = seqClosure (seqClosure S) ∧
    (apex ∈ closure S ↔ apex ∈ S ∨ (mid ⁻¹' S ∪ {i | (leaf i ⁻¹' S).Infinite}).Infinite) := by
  have all : closure S = seqClosure (seqClosure S) := by
    refine (closure_minimal (subset_seqClosure.trans subset_seqClosure)
      ((closed _).mpr ?_)).antisymm
      (seqClosure_subset_closure.trans (closure_minimal seqClosure_subset_closure isClosed_closure))
    constructor
    · intro ha; rw [centers_stable]
      exact not_infinite.mp fun h ↦ ha ((sequential_membership (seqClosure S)).2.2.mpr (.inr h))
    · intro i hi; rw [leaves, leaves]
      exact not_infinite.mp fun h ↦ hi (subset_seqClosure (((sequential_membership S).2.1 i).mpr
        (.inr h)))
  refine ⟨all, ?_⟩
  rw [all, (sequential_membership (seqClosure S)).2.2, (sequential_membership S).2.2, centers]
  simp [infinite_union]; tauto

/-- **The isolated leaves require a second round of sequential limits.**

In Arens' space $S_2$, take all isolated leaves and no row centers. Their ordinary closure
contains the apex, but no sequence of leaves converges to it.

Source: The classical order-two example for the topology specified in F. Lin and R. Shen,
[*On rectifiable spaces and paratopological groups*](https://arxiv.org/pdf/1110.0082v2) (2012),
Definition 2.3(2), p. 2. O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §16, 16.R–S, p. 90, discuss
ordinary and sequential closure, not Arens' space. -/
theorem leaves_require_two_rounds :
    let L := range (fun z : ℕ × ℕ ↦ leaf z.1 z.2); apex ∈ closure L ∧ apex ∉ seqClosure L := by
  let L := range (fun z : ℕ × ℕ ↦ leaf z.1 z.2)
  have hm : mid ⁻¹' L = ∅ := by ext i; simp [L]
  have hr (i : ℕ) : leaf i ⁻¹' L = univ := eq_univ_of_forall fun k ↦ ⟨(i,k), rfl⟩
  change apex ∈ closure L ∧ apex ∉ seqClosure L
  rw [(two_rounds L).2, (sequential_membership _).2.2, hm]; simp [hr, L, infinite_univ]

private lemma hausdorff : T2Space S₂ := by
  let c : S₂ → OnePoint ℕ × OnePoint ℕ := fun z ↦ match z with
    | none => (∞,∞)
    | some (i,t) => (OnePoint.some i, t)
  have inj : Injective c := by
    rintro (_ | ⟨i,t⟩) (_ | ⟨j,u⟩) he <;> simp_all [c, Prod.ext_iff]
  apply T2Space.of_injective_continuous inj
  apply quotient.continuous_iff.mpr; apply continuous_sigma
  rintro (_ | i)
  · have he : (fun z : OnePoint ℕ ↦ (c ∘ paste) ⟨none,z⟩) = fun z ↦ (z,∞) := by
      funext z; induction z using OnePoint.rec <;> rfl
    rw [he]; exact continuous_id.prodMk continuous_const
  · have he : (fun z : OnePoint ℕ ↦ (c ∘ paste) ⟨some i,z⟩) =
        fun z ↦ (OnePoint.some i,z) := by funext z; induction z using OnePoint.rec <;> rfl
    rw [he]; exact continuous_const.prodMk continuous_id

/-- **The Arens identification is quotient but not closed.**

From a disjoint topological sum of one convergent stem and countably many convergent rows,
identify each stem term with the limit of its row. The resulting map to $S_2$ is a quotient
map from a metrizable space onto a Hausdorff sequential space, but not a closed map.
Only the row centers are identified in pairs; the apex and each isolated leaf have a unique
representative.

Source: Derived here from the classical Arens construction in F. Lin and R. Shen,
[*On rectifiable spaces and paratopological groups*](https://arxiv.org/pdf/1110.0082v2) (2012),
Definition 2.3(2), p. 2. -/
theorem quotient_properties : MetrizableSpace (Σ _ : Option ℕ, OnePoint ℕ) ∧
    IsQuotientMap paste ∧ T2Space S₂ ∧ SequentialSpace S₂ ∧ ¬IsClosedMap paste ∧
    paste ⁻¹' {apex} = {⟨none, ∞⟩} ∧
    (∀ i, paste ⁻¹' {mid i} = {⟨none, OnePoint.some i⟩, ⟨some i, ∞⟩}) ∧
    ∀ i k, paste ⁻¹' {leaf i k} = {⟨some i, OnePoint.some k⟩} := by
  refine ⟨?_, quotient, hausdorff, quotient.sequentialSpace, ?_, ?_, ?_, ?_⟩
  · let := metrizableSpaceMetric (OnePoint ℕ)
    let : MetricSpace (Σ _ : Option ℕ, OnePoint ℕ) := Metric.Sigma.metricSpace
    infer_instance
  · let F := {z : Σ _ : Option ℕ, OnePoint ℕ | z.1 ≠ none ∧ z.2 = ∞}
    have hc : IsClosed F := by
      rw [isClosed_sigma_iff]; rintro (_ | i)
      · simp [F]
      · simp [F]
    have he : paste '' F = range mid := by
      ext z; constructor
      · rintro ⟨⟨i, t⟩, ⟨hi, rfl⟩, rfl⟩; cases i with
        | none => contradiction
        | some i => exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨⟨some i, ∞⟩, ⟨by simp, rfl⟩, rfl⟩
    intro h; have hm := h F hc; rw [he] at hm
    have ht := hm.mem_of_tendsto stem_lim (Eventually.of_forall (fun i ↦ mem_range_self i))
    simp at ht
  · ext ⟨n,t⟩; cases n <;> induction t using OnePoint.rec <;> simp [paste]
  · intro i; ext ⟨n,t⟩; cases n <;> induction t using OnePoint.rec <;> simp [paste]
  · intro i k; ext ⟨n,t⟩; cases n <;> induction t using OnePoint.rec <;> simp [paste]

end Arens
