/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1098.lean` (Formal Conjectures):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
Adapted portions: the definition `nonCommutingGraph` and the statement of `erdos_1098`, as
`uniformCliqueBound`.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.GroupTheory.Index


/-!
# Erdős Problem 1098

The non-commuting graph and the uniform clique bound for an arbitrary group whose
non-commuting cliques are all finite. The proof establishes finite index for the centre
and bounds each finite clique by that index.

Source: Erdos Problems #1098, https://www.erdosproblems.com/1098; formal-conjectures
ErdosProblems/1098.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1098.lean.

## References

* B. H. Neumann, *A problem of Paul Erdös on groups*, J. Austral. Math. Soc. Ser. A 21
  (1976), no. 4, 467–472, https://doi.org/10.1017/S1446788700019303
-/

@[expose] public section

namespace MathlibExt.GroupTheory.ErdosProblem1098Wanted

/-- The non-commuting graph of a group. -/
def nonCommutingGraph (G : Type*) [Group G] : SimpleGraph G where
  Adj g h := g * h ≠ h * g
  symm.symm := fun _ _ h => h.symm

/-- Neumann's theorem: no infinite clique forces a uniform finite clique
bound (established). -/
def uniformCliqueBound : Prop :=
  ∀ (G : Type*) [Group G],
    (∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite) →
      ∃ n : ℕ, ∀ s : Finset G, (nonCommutingGraph G).IsClique (s : Set G) →
        s.card ≤ n

private theorem no_noncommuting_sequence (G : Type*) [Group G]
    (h : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite)
    (f : ℕ → G) (hf : ∀ m n, m < n → ¬ Commute (f m) (f n)) : False := by
  have hi : Function.Injective f := by
    intro m n he
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · exact False.elim (hf m n hmn (he ▸ Commute.refl _))
    · rfl
    · exact False.elim (hf n m hnm (he ▸ Commute.refl _))
  apply Set.infinite_range_of_injective hi
  apply h
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
  change ¬ Commute (f m) (f n)
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · exact hf m n hmn
  · exact False.elim (hne rfl)
  · exact fun hc => hf n m hnm hc.symm

private theorem homogeneous_subsequence (r : ℕ → ℕ → Prop) :
    ∃ f : ℕ ↪o ℕ, (∀ m n, m < n → r (f m) (f n)) ∨
      (∀ m n, m < n → ¬ r (f m) (f n)) := by
  classical
  have step : ∀ s : {s : Set ℕ // s.Infinite},
      ∃ (v : ℕ) (b : Bool) (t : {s : Set ℕ // s.Infinite}),
        v ∈ s.1 ∧ t.1 ⊆ s.1 ∧ ∀ k ∈ t.1, v < k ∧ (r v k ↔ b = true) := by
    intro s
    obtain ⟨v, hv⟩ := s.2.nonempty
    let q := s.1 \ {k | k ≤ v}
    have hq : q.Infinite := s.2.sdiff (Set.finite_le_nat v)
    have hsplit : (q ∩ {k | r v k}).Infinite ∨ (q ∩ {k | ¬ r v k}).Infinite := by
      rw [← Set.infinite_union]
      simpa only [← Set.inter_union_distrib_left, ← Set.ofPred_or, or_not,
        Set.ofPred_true, Set.inter_univ] using hq
    rcases hsplit with ht | ht
    · refine ⟨v, true, ⟨_, ht⟩, hv, fun k hk => hk.1.1, ?_⟩
      intro k hk
      exact ⟨Nat.lt_of_not_ge hk.1.2, by simpa using hk.2⟩
    · refine ⟨v, false, ⟨_, ht⟩, hv, fun k hk => hk.1.1, ?_⟩
      intro k hk
      exact ⟨Nat.lt_of_not_ge hk.1.2, by simpa using hk.2⟩
  choose v b t hv ht hr using step
  let u : ℕ → {s : Set ℕ // s.Infinite} := Nat.rec ⟨Set.univ, Set.infinite_univ⟩
    (fun _ s => t s)
  have hu : Antitone (fun n => (u n).1) := antitone_nat_of_succ_le fun n => ht (u n)
  have hmono : StrictMono (fun n => v (u n)) := strictMono_nat_of_lt_succ fun n =>
    (hr (u n) _ (hv (u (n + 1)))).1
  have hrel (m n : ℕ) (hmn : m < n) : r (v (u m)) (v (u n)) ↔ b (u m) = true :=
    (hr (u m) _ (hu (Nat.succ_le_of_lt hmn) (hv (u n)))).2
  obtain ⟨g, hg | hg⟩ := Nat.exists_subseq_of_forall_mem_union
    (fun n => b (u n)) (s := {true}) (t := {false}) (by intro n; cases b (u n) <;> simp)
  · refine ⟨g.comp (OrderEmbedding.ofStrictMono _ hmono), Or.inl ?_⟩
    intro m n hmn
    simpa using (hrel (g m) (g n) (g.strictMono hmn)).2 (hg m)
  · refine ⟨g.comp (OrderEmbedding.ofStrictMono _ hmono), Or.inr ?_⟩
    intro m n hmn hc
    have hb := (hrel (g m) (g n) (g.strictMono hmn)).1 (by simpa using hc)
    have hb' : b (u (g m)) = false := hg m
    simp [hb'] at hb

private theorem centralizer_finiteIndex (G : Type*) [Group G]
    (h : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite) (x : G) :
    (Subgroup.centralizer {x}).FiniteIndex := by
  classical
  rw [Subgroup.finiteIndex_iff_finite_quotient]
  by_contra hn
  have : Infinite (G ⧸ Subgroup.centralizer {x}) := not_finite_iff_infinite.mp hn
  let e := Infinite.natEmbedding (G ⧸ Subgroup.centralizer {x})
  let f : ℕ → G := fun n => (e n).out
  have he (n : ℕ) : (QuotientGroup.mk (f n) : G ⧸ Subgroup.centralizer {x}) = e n :=
    Quotient.out_eq _
  obtain ⟨g, hg | hg⟩ := homogeneous_subsequence (fun m n => Commute (f m) (f n))
  · apply no_noncommuting_sequence G h (fun n => x * f (g n))
    intro m n hmn hc
    have hcomm := hg m n hmn
    have hx : f (g m) * x * f (g n) = f (g n) * x * f (g m) :=
      mul_left_cancel (by simpa only [mul_assoc] using hc.eq)
    have hmem : (f (g m))⁻¹ * f (g n) ∈ Subgroup.centralizer {x} := by
      rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]
      calc
        ((f (g m))⁻¹ * f (g n)) * x =
            (f (g m))⁻¹ * (f (g n) * x * f (g m)) * (f (g m))⁻¹ := by simp [mul_assoc]
        _ = (f (g m))⁻¹ * (f (g m) * x * f (g n)) * (f (g m))⁻¹ := by rw [hx]
        _ = x * (f (g n) * (f (g m))⁻¹) := by simp [mul_assoc]
        _ = x * ((f (g m))⁻¹ * f (g n)) := by rw [← hcomm.inv_left.eq]
    have hq : (QuotientGroup.mk (f (g m)) : G ⧸ Subgroup.centralizer {x}) =
        QuotientGroup.mk (f (g n)) := QuotientGroup.eq.mpr hmem
    rw [he, he] at hq
    exact hmn.ne (g.injective (e.injective hq))
  · exact no_noncommuting_sequence G h (fun n => f (g n)) hg

private theorem exists_commutative_centralizer (G : Type*) [Group G]
    (h : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite) :
    ∃ s : Set G, s.Finite ∧
      ∀ a ∈ Subgroup.centralizer s, ∀ b ∈ Subgroup.centralizer s, Commute a b := by
  classical
  by_contra hn
  simp only [not_exists, not_and, not_forall] at hn
  have hstep : ∀ t : Set (G × G), t.Finite →
      ∃ p : G × G, ¬ Commute p.1 p.2 ∧ ∀ q ∈ t,
        Commute p.1 q.1 ∧ Commute p.1 q.2 ∧ Commute p.2 q.1 ∧ Commute p.2 q.2 := by
    intro t ht
    obtain ⟨a, ha, b, hb, hab⟩ := hn (Prod.fst '' t ∪ Prod.snd '' t)
      ((ht.image _).union (ht.image _))
    refine ⟨(a, b), hab, fun q hq => ?_⟩
    exact ⟨(ha _ (Or.inl ⟨q, hq, rfl⟩)).symm,
      (ha _ (Or.inr ⟨q, hq, rfl⟩)).symm,
      (hb _ (Or.inl ⟨q, hq, rfl⟩)).symm,
      (hb _ (Or.inr ⟨q, hq, rfl⟩)).symm⟩
  obtain ⟨p, hp⟩ := Set.seq_of_forall_finite_exists hstep
  let a : ℕ → G := fun n => (p n).1
  let b : ℕ → G := fun n => (p n).2
  have hcross (m n : ℕ) (hmn : m < n) := (hp n).2 (p m) ⟨m, hmn, rfl⟩
  have haa (m n : ℕ) : Commute (a m) (a n) := by
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · exact (hcross m n hmn).1.symm
    · exact Commute.refl _
    · exact (hcross n m hnm).1
  have hbb (m n : ℕ) : Commute (b m) (b n) := by
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · exact (hcross m n hmn).2.2.2.symm
    · exact Commute.refl _
    · exact (hcross n m hnm).2.2.2
  have hab (m n : ℕ) (hmn : m ≠ n) : Commute (a m) (b n) := by
    rcases lt_trichotomy m n with hlt | rfl | hlt
    · exact (hcross m n hlt).2.2.1.symm
    · exact False.elim (hmn rfl)
    · exact (hcross n m hlt).2.1
  let q : ℕ → G := Nat.rec 1 (fun n q => q * b n)
  have hqb (m n : ℕ) : Commute (q m) (b n) := by
    induction m with
    | zero => exact Commute.one_left _
    | succ m ih => exact ih.mul_left (hbb m n)
  have hqq (m n : ℕ) : Commute (q m) (q n) := by
    induction n with
    | zero => exact Commute.one_right _
    | succ n ih => exact ih.mul_right (hqb m n)
  have haq (m n : ℕ) (hnm : n ≤ m) : Commute (a m) (q n) := by
    induction n with
    | zero => exact Commute.one_right _
    | succ n ih =>
      exact (ih (Nat.le_of_succ_le hnm)).mul_right
        (hab m n (Nat.ne_of_gt (Nat.lt_of_succ_le hnm)))
  have hnaq (m n : ℕ) (hmn : m < n) : ¬ Commute (a m) (q n) := by
    induction n with
    | zero => exact False.elim (Nat.not_lt_zero _ hmn)
    | succ n ih =>
      intro hc
      change Commute (a m) (q n * b n) at hc
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hmn) with rfl | hlt
      · apply (hp m).1
        simpa [mul_assoc] using (haq m m le_rfl).inv_right.mul_right hc
      · apply ih hlt
        simpa [mul_assoc] using hc.mul_right (hab m n hlt.ne).inv_right
  apply no_noncommuting_sequence G h (fun n => a n * q n)
  intro m n hmn hc
  have hq : Commute (q m) (a n * q n) :=
    (haq n m hmn.le).symm.mul_right (hqq m n)
  have ha : Commute (a m) (a n * q n) := by
    simpa [mul_assoc] using hc.mul_left hq.inv_left
  apply hnaq m n hmn
  simpa [mul_assoc] using (haa m n).inv_right.mul_right ha

private theorem finite_centralizer_finiteIndex (G : Type*) [Group G]
    (h : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite)
    (s : Set G) (hs : s.Finite) : (Subgroup.centralizer s).FiniteIndex := by
  have := hs.to_subtype
  rw [Subgroup.centralizer_eq_iInf, iInf_subtype']
  exact Subgroup.finiteIndex_iInf fun x : s => centralizer_finiteIndex G h x.1

private theorem center_finiteIndex (G : Type*) [Group G]
    (h : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite) :
    (Subgroup.center G).FiniteIndex := by
  classical
  obtain ⟨s, hs, hcomm⟩ := exists_commutative_centralizer G h
  let H := Subgroup.centralizer s
  have : H.FiniteIndex := finite_centralizer_finiteIndex G h s hs
  have : Finite (G ⧸ H) := inferInstance
  let t : Set G := Set.range (Quotient.out : G ⧸ H → G)
  have ht : t.Finite := Set.finite_range _
  have : (Subgroup.centralizer t).FiniteIndex := finite_centralizer_finiteIndex G h t ht
  apply Subgroup.finiteIndex_of_le (H := H ⊓ Subgroup.centralizer t)
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro g
  let y := (QuotientGroup.mk g : G ⧸ H).out
  have hy : y ∈ t := ⟨QuotientGroup.mk g, rfl⟩
  have hk : y⁻¹ * g ∈ H := QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
  have hxy : Commute x y := (hx.2 y hy).symm
  have hxk : Commute x (y⁻¹ * g) := hcomm x hx.1 _ hk
  simpa using (hxy.mul_right hxk).eq.symm

/--
Resolved true: Neumann proved that the non-commuting graph has no infinite clique iff the centre
has finite index n, and that cliques then have at most n vertices. uniformCliqueBound (no
infinite clique implies a uniform finite clique bound) follows directly, with the same
quantifiers, scope (an arbitrary group) and polarity as the source question. This records
external mathematics; no external Lean proof was replayed or imported by this migration. Source:
Erdos Problems #1098, https://www.erdosproblems.com/1098; formal-conjectures
ErdosProblems/1098.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1098.lean.
Moved from `OpenConjectures/GroupTheory/ErdosProblem1098`.
-/
public theorem uniformCliqueBound_holds : uniformCliqueBound := by
  classical
  intro G _ h
  have : (Subgroup.center G).FiniteIndex := center_finiteIndex G h
  refine ⟨(Subgroup.center G).index, fun s hs => ?_⟩
  have hi : Function.Injective
      (fun x : s => (QuotientGroup.mk (x : G) : G ⧸ Subgroup.center G)) := by
    intro x y hxy
    apply Subtype.ext
    by_contra hne
    have hc : (x : G)⁻¹ * y ∈ Subgroup.center G := QuotientGroup.eq.mp hxy
    have hcomm : Commute (x : G) ((x : G)⁻¹ * y) := Subgroup.mem_center_iff.mp hc x
    apply hs x.2 y.2 hne
    simpa using ((Commute.refl (x : G)).mul_right hcomm).eq
  simpa [Subgroup.index_eq_card] using Nat.card_le_card_of_injective _ hi

end MathlibExt.GroupTheory.ErdosProblem1098Wanted
