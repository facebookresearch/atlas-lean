/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.CherryDistribution
import all MathlibExt.Combinatorics.Enumerative.UnrootedBinaryTreeCount
import all Domains.Biology.ComputationalBiology.CherryDistribution
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Logic.Equiv.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# The PDA pitchfork mean

The mean number of pitchforks of a uniform unrooted binary phylogenetic tree
on `n ≥ 6` taxa is `n(n-1)(n-2) / (2 (2n-5) (2n-7))`. By linearity of
expectation over the three-element taxa sets, each such set is a pitchfork in
`3 (2n-9)‼` of the `(2n-5)‼` isomorphism classes: splitting by which pair
forms the cherry and contracting one of its taxa leaves a cherry condition on
two taxa in a smaller tree.

## Main results

* `WantedExt.Biology.Phylogenetics.UnrootedCherryDistributionWanted.pitchforkCount`:
  the number of pitchforks of an unrooted binary tree.
* `WantedExt.Biology.Phylogenetics.UnrootedCherryDistributionWanted.pitchforkClassesWith`:
  the isomorphism classes whose pitchfork count satisfies a predicate.
* `WantedExt.Biology.Phylogenetics.UnrootedCherryDistributionWanted.uniformPitchforkProb`:
  the uniform (PDA) probability that the pitchfork count satisfies a predicate.
* `WantedExt.Biology.Phylogenetics.UnrootedCherryDistributionWanted.pitchforkMean`:
  the mean pitchfork count under the uniform model.
* `WantedExt.Biology.Phylogenetics.UnrootedCherryDistributionWanted.pitchforkMean_eq`:
  the closed form for the mean.

Sources: Kwok Pui Choi, Ariadne Thompson and Taoyang Wu, "On cherry and
pitchfork distributions of random rooted and unrooted phylogenetic trees",
Theoretical Population Biology 132 (2020), 1-15,
https://doi.org/10.1016/j.tpb.2020.02.001; read in arXiv:2002.12643v1, whose
numbering is used here, https://doi.org/10.48550/arXiv.2002.12643.
-/

@[expose] public section

open private cluster_mem cluster_injective two_children cluster_nonempty cluster_child_ne
  exists_child_toward no_child_of_leaf degree_label label_ne_root adj_unique_of_degree_one
  cluster_label cluster_mono cluster_root
  from MathlibExt.Combinatorics.Enumerative.UnrootedBinaryTreeCount

open private contractHierarchy expandCluster expandHierarchy contractHierarchy_valid
  expandHierarchy_valid contract_expand expand_contract nat_card_hierarchyCherry finite_treeClass
  cherry_iff_cluster
  from Domains.Biology.ComputationalBiology.CherryDistribution

namespace WantedExt.Biology.Phylogenetics.UnrootedCherryDistributionWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open WantedExt.Biology.ComputationalBiology.CherryDistributionWanted
open scoped Nat

/-- The number of **pitchforks** of `T`: the three-element sets of taxa whose
leaves are the leaves of a subtree joined to the rest of the tree by a single
edge, that is, a cherry together with a third leaf on the neighbouring
vertex. For `n ≥ 5` taxa these are the subtrees with exactly three leaves. -/
noncomputable def pitchforkCount {X : Type} (T : UnrootedBinaryTree X) : ℕ :=
  Nat.card {s : Finset X // s.card = 3 ∧ ∃ u v : T.V, T.G.Adj u v ∧
    ∃ x ∈ s, (∀ y ∈ s, y ≠ x → T.G.Adj (T.label y : T.V) u) ∧
      T.G.Adj (T.label x : T.V) v}

/-- The isomorphism classes whose pitchfork count satisfies `P`. -/
def pitchforkClassesWith (n : ℕ) (P : ℕ → Prop) : Set (TreeClass n) :=
  {q | ∃ T : UnrootedBinaryTree (Fin n), Quot.mk _ T = q ∧ P (pitchforkCount T)}

/-- The probability, under the uniform (PDA) model on `n` taxa, that the
pitchfork count satisfies `P`. -/
noncomputable def uniformPitchforkProb (n : ℕ) (P : ℕ → Prop) : ℝ :=
  (Nat.card (pitchforkClassesWith n P) : ℝ) / Nat.card (TreeClass n)

/-- The mean number of pitchforks under the uniform model on `n` taxa. -/
noncomputable def pitchforkMean (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n.choose 3 + 1), (k : ℝ) * uniformPitchforkProb n (· = k)

private def pitchforkAt {X : Type} (T : UnrootedBinaryTree X) (s : Finset X) : Prop :=
  ∃ u v : T.V, T.G.Adj u v ∧ ∃ x ∈ s, (∀ y ∈ s, y ≠ x → T.G.Adj (T.label y : T.V) u) ∧
    T.G.Adj (T.label x : T.V) v

private theorem pitchforkAt_iso {X : Type} {T T' : UnrootedBinaryTree X}
    (h : T.Iso T') (s : Finset X) : pitchforkAt T s ↔ pitchforkAt T' s := by
  obtain ⟨e, he⟩ := h
  constructor
  · rintro ⟨u, v, huv, x, hx, hxu, hxv⟩
    refine ⟨e u, e v, e.map_adj_iff.mpr huv, x, hx, fun y hy hxy => ?_, ?_⟩
    · rw [← he y]
      exact e.map_adj_iff.mpr (hxu y hy hxy)
    · rw [← he x]
      exact e.map_adj_iff.mpr hxv
  · rintro ⟨u, v, huv, x, hx, hxu, hxv⟩
    refine ⟨e.symm u, e.symm v, ?_, x, hx, fun y hy hxy => ?_, ?_⟩
    · apply e.map_adj_iff.mp
      simpa only [e.apply_symm_apply] using huv
    · apply e.map_adj_iff.mp
      simpa only [he, e.apply_symm_apply] using hxu y hy hxy
    · apply e.map_adj_iff.mp
      simpa only [he, e.apply_symm_apply] using hxv

private theorem pitchforkCount_eq_of_iso {X : Type} {T T' : UnrootedBinaryTree X}
    (h : T.Iso T') : pitchforkCount T = pitchforkCount T' := by
  unfold pitchforkCount
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun s => ?_
  exact and_congr Iff.rfl (pitchforkAt_iso h s)

private theorem pitchforkCount_le {X : Type} [Fintype X] (T : UnrootedBinaryTree X) :
    pitchforkCount T ≤ (Fintype.card X).choose 3 := by
  classical
  let f : {s : Finset X // s.card = 3 ∧ ∃ u v : T.V, T.G.Adj u v ∧
      ∃ x ∈ s, (∀ y ∈ s, y ≠ x → T.G.Adj (T.label y : T.V) u) ∧
        T.G.Adj (T.label x : T.V) v} →
      {s : Finset X // s ∈ (Finset.univ : Finset X).powersetCard 3} :=
    fun s => ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2.1⟩⟩
  have hf : Function.Injective f := by
    intro s t h
    apply Subtype.ext
    exact congrArg (fun z : {s : Finset X //
      s ∈ (Finset.univ : Finset X).powersetCard 3} => z.1) h
  have hc := Nat.card_le_card_of_injective f hf
  simpa only [pitchforkCount, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ] using hc

private noncomputable def classPitchforkCount (n : ℕ) : TreeClass n → ℕ :=
  Quot.lift pitchforkCount fun _ _ h => pitchforkCount_eq_of_iso h

private theorem classPitchforkCount_le (n : ℕ) (q : TreeClass n) :
    classPitchforkCount n q ≤ n.choose 3 := by
  induction q using Quot.ind with
  | mk T => simpa only [classPitchforkCount, Fintype.card_fin] using pitchforkCount_le T

private theorem pitchforkClassesWith_eq (n : ℕ) (P : ℕ → Prop) :
    pitchforkClassesWith n P = {q | P (classPitchforkCount n q)} := by
  ext q
  constructor
  · rintro ⟨T, rfl, hT⟩
    exact hT
  · induction q using Quot.ind with
    | mk T => exact fun hT => ⟨T, rfl, hT⟩

private theorem pitchforkMean_eq_sum (n : ℕ) [Fintype (TreeClass n)] :
    pitchforkMean n = (∑ q : TreeClass n, (classPitchforkCount n q : ℝ)) /
      Nat.card (TreeClass n) := by
  classical
  have hf (k : ℕ) : (k : ℝ) * (Nat.card (pitchforkClassesWith n (· = k)) : ℝ) =
      ∑ q ∈ (Finset.univ : Finset (TreeClass n)) with classPitchforkCount n q = k,
        (classPitchforkCount n q : ℝ) := by
    rw [pitchforkClassesWith_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
    calc
      (k : ℝ) *
          ↑((Finset.univ : Finset (TreeClass n)).filter
            (fun q => classPitchforkCount n q = k)).card =
          ∑ q ∈ (Finset.univ : Finset (TreeClass n)) with classPitchforkCount n q = k,
            (k : ℝ) := by simp [mul_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [(Finset.mem_filter.mp hq).2]
  unfold pitchforkMean uniformPitchforkProb
  simp_rw [← mul_div_assoc, hf]
  rw [← Finset.sum_div]
  congr 1
  apply Finset.sum_fiberwise_of_maps_to
  intro q _
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (classPitchforkCount_le n q))

private noncomputable def tripleInClass (n : ℕ) (s : Finset (Fin n)) : TreeClass n → Prop :=
  Quot.lift (fun T => pitchforkAt T s) fun _ _ h => propext (pitchforkAt_iso h s)

open Classical in
private theorem pitchforkCount_eq_sum (n : ℕ) (T : UnrootedBinaryTree (Fin n)) :
    pitchforkCount T = ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
      if pitchforkAt T s then 1 else 0 := by
  classical
  let e : {s : Finset (Fin n) // s.card = 3 ∧ pitchforkAt T s} ≃
      {s : Finset (Fin n) // s ∈ ((Finset.univ : Finset (Fin n)).powersetCard 3).filter
        (pitchforkAt T)} := Equiv.subtypeEquivRight fun s => by simp [Finset.mem_powersetCard]
  change Nat.card {s : Finset (Fin n) // s.card = 3 ∧ pitchforkAt T s} = _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact (Finset.sum_boole (R := ℕ) (pitchforkAt T) _).symm

open Classical in
private theorem classPitchforkCount_eq_sum (n : ℕ) (q : TreeClass n) :
    classPitchforkCount n q = ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
      if tripleInClass n s q then 1 else 0 := by
  classical
  induction q using Quot.ind with
  | mk T => exact pitchforkCount_eq_sum n T

private theorem sum_pitchforkCount_eq (n : ℕ) [Fintype (TreeClass n)] :
    ∑ q : TreeClass n, classPitchforkCount n q =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
        Nat.card {q : TreeClass n // tripleInClass n s q} := by
  classical
  simp_rw [classPitchforkCount_eq_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

private theorem triple_pair_unique {X : Type} [DecidableEq X] {S : Finset X}
    {H : Finset (Finset X)} (hH : IsBinaryHierarchy S H) {s p₁ p₂ : Finset X}
    (hs : s.card = 3) (h₁ : p₁ ∈ s.powersetCard 2) (h₂ : p₂ ∈ s.powersetCard 2)
    (m₁ : p₁ ∈ H) (m₂ : p₂ ∈ H) : p₁ = p₂ := by
  have c₁ : p₁.card = 2 := (Finset.mem_powersetCard.mp h₁).2
  have c₂ : p₂.card = 2 := (Finset.mem_powersetCard.mp h₂).2
  have s₁ : p₁ ⊆ s := (Finset.mem_powersetCard.mp h₁).1
  have s₂ : p₂ ⊆ s := (Finset.mem_powersetCard.mp h₂).1
  rcases hH.2.2.2.1 p₁ m₁ p₂ m₂ with h | h | h
  · exact Finset.eq_of_subset_of_card_le h (by omega)
  · exact (Finset.eq_of_subset_of_card_le h (by omega)).symm
  · have hc := Finset.card_union_of_disjoint h
    have hle : (p₁ ∪ p₂).card ≤ s.card := Finset.card_le_card (by
      intro x hx
      simp only [Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact s₁ hx
      · exact s₂ hx)
    exact absurd hle (by omega)

private theorem cherry_cluster {X : Type} [Fintype X] [DecidableEq X]
    (T : UnrootedBinaryTree X) (d y z : X) (w : T.V)
    (hyd : y ≠ d) (hzd : z ≠ d) (hyz : y ≠ z)
    (hwy : T.G.Adj (T.label y : T.V) w) (hwz : T.G.Adj (T.label z : T.V) w) :
    cluster T d w = {y, z} := by
  have hydn : (T.label y : T.V) ≠ T.label d := label_ne_root T hyd
  have hzdn : (T.label z : T.V) ≠ T.label d := label_ne_root T hzd
  have hyzn : (T.label y : T.V) ≠ T.label z :=
    fun h => hyz (T.label.injective (Subtype.ext h))
  have hlabel (ℓ : X) (hℓ : ℓ ≠ d) (v : T.V) (hv : T.G.Adj (T.label ℓ : T.V) v) :
      T.G.dist (T.label d) (T.label ℓ) = T.G.dist (T.label d) v + 1 := by
    rcases T.isTree.dist_eq_dist_add_one_of_adj (T.label d) hv with h | h
    · exact h
    · exact False.elim (no_child_of_leaf T.isTree (degree_label T ℓ) (label_ne_root T hℓ) hv h)
  have hws : w ≠ T.label d := by
    rintro rfl
    exact hyzn (adj_unique_of_degree_one (degree_label T d) hwy.symm hwz.symm)
  have hw3 : T.G.degree w = 3 := T.degree_eq_three w (fun h =>
    hyzn (adj_unique_of_degree_one h hwy.symm hwz.symm))
  have hyd1 := hlabel y hyd w hwy
  have hzd1 := hlabel z hzd w hwz
  obtain ⟨l, r, hlr, hl, hr, hdl, hdr, hall⟩ := two_children T.isTree hw3 hws
  have hchildren (v : T.V) (hv : T.G.Adj w v)
      (hdv : T.G.dist (T.label d) v = T.G.dist (T.label d) w + 1) :
      v = T.label y ∨ v = T.label z := by
    have hb := hall (T.label y) hwy.symm hyd1
    have hc := hall (T.label z) hwz.symm hzd1
    have hw := hall v hv hdv
    rcases hb with hb | hb <;> rcases hc with hc | hc <;> rcases hw with hw | hw <;>
      simp_all
  ext t
  constructor
  · intro ht
    obtain ⟨htd, htb⟩ := (cluster_mem T d w t).mp ht
    have hwx : w ≠ T.label t := by
      intro h; have h1 := degree_label T t; rw [← h, hw3] at h1; omega
    obtain ⟨v, hv, hdv, hvb⟩ := exists_child_toward T.isTree.connected htb hwx
    rcases hchildren v hv hdv with rfl | rfl
    · have ht' : t ∈ cluster T d (T.label y) := (cluster_mem T d _ t).mpr ⟨htd, hvb⟩
      rw [cluster_label T hyd] at ht'
      exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp ht'))
    · have ht' : t ∈ cluster T d (T.label z) := (cluster_mem T d _ t).mpr ⟨htd, hvb⟩
      rw [cluster_label T hzd] at ht'
      exact Finset.mem_insert.mpr (Or.inr ht')
  · intro ht
    rcases Finset.mem_insert.mp ht with hty | htz
    · subst t
      apply (cluster_mem T d w y).mpr
      refine ⟨hyd, ?_⟩
      change T.G.dist (T.label d) w + T.G.dist w (T.label y) =
        T.G.dist (T.label d) (T.label y)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hwy.symm]
      omega
    · have he := Finset.mem_singleton.mp htz; subst t
      apply (cluster_mem T d w z).mpr
      refine ⟨hzd, ?_⟩
      change T.G.dist (T.label d) w + T.G.dist w (T.label z) =
        T.G.dist (T.label d) (T.label z)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hwz.symm]
      omega

private theorem pitchfork_iff_cluster {X : Type} [Fintype X] [DecidableEq X]
    (T : UnrootedBinaryTree X) (d : X) (s : Finset X) (hs : s.card = 3) (hd : d ∉ s)
    (hn : 6 ≤ Fintype.card X) :
    pitchforkAt T s ↔
      ∃ p ∈ s.powersetCard 2, (p ∈ clusterSet T d ∧ s ∈ clusterSet T d) := by
  constructor
  · rintro ⟨u, v, huv, x, hxs, hxu, hxv⟩
    have hpx2 : (s.erase x).card = 2 := by rw [Finset.card_erase_of_mem hxs, hs]
    obtain ⟨y, z, hyz, hpx⟩ := Finset.card_eq_two.mp hpx2
    have hyE : y ∈ s.erase x := by rw [hpx]; exact Finset.mem_insert_self y {z}
    have hzE : z ∈ s.erase x := by
      rw [hpx]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self z))
    have hys : y ∈ s := Finset.mem_of_mem_erase hyE
    have hzs : z ∈ s := Finset.mem_of_mem_erase hzE
    have hyx : y ≠ x := (Finset.mem_erase.mp hyE).1
    have hzx : z ≠ x := (Finset.mem_erase.mp hzE).1
    have hyd : y ≠ d := fun h => hd (h ▸ hys)
    have hzd : z ≠ d := fun h => hd (h ▸ hzs)
    have hxd : x ≠ d := fun h => hd (h ▸ hxs)
    have hyzn : (T.label y : T.V) ≠ T.label z :=
      fun h => hyz (T.label.injective (Subtype.ext h))
    have hu3 : T.G.degree u = 3 := T.degree_eq_three u (fun h =>
      hyzn (adj_unique_of_degree_one h (hxu y hys hyx).symm (hxu z hzs hzx).symm))
    have huvx : u ≠ T.label x := by
      intro h; have h1 := degree_label T x; rw [← h, hu3] at h1; omega
    have hvn : v ≠ T.label d := by
      rintro rfl
      exact huvx (adj_unique_of_degree_one (degree_label T d) huv.symm hxv.symm)
    have hucl : cluster T d u = {y, z} :=
      cherry_cluster T d y z u hyd hzd hyz (hxu y hys hyx) (hxu z hzs hzx)
    have hpmem : s.erase x ∈ s.powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨Finset.erase_subset _ _, hpx2⟩
    have hv3 : T.G.degree v = 3 :=
      T.degree_eq_three v (fun h => huvx (adj_unique_of_degree_one h huv.symm hxv.symm))
    have hxd1' : T.G.dist (T.label d) (T.label x) = T.G.dist (T.label d) v + 1 := by
      rcases T.isTree.dist_eq_dist_add_one_of_adj (T.label d) hxv with h | h
      · exact h
      · exact False.elim (no_child_of_leaf T.isTree (degree_label T x)
          (label_ne_root T hxd) hxv h)
    have hud : T.G.dist (T.label d) u = T.G.dist (T.label d) v + 1 := by
      rcases T.isTree.dist_eq_dist_add_one_of_adj (T.label d) huv with h | h
      · exact h
      · exfalso
        have hsub : cluster T d v ⊆ cluster T d u := cluster_mono T d (by
          change T.G.dist (T.label d) u + T.G.dist u v = T.G.dist (T.label d) v
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr huv]
          omega)
        have hxv' : x ∈ cluster T d v := (cluster_mem T d v x).mpr ⟨hxd, by
          change T.G.dist (T.label d) v + T.G.dist v (T.label x) =
            T.G.dist (T.label d) (T.label x)
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr hxv.symm]
          omega⟩
        rw [hucl] at hsub
        have hcon : x ∈ ({y, z} : Finset X) := hsub hxv'
        rw [← hpx] at hcon
        exact Finset.notMem_erase x s hcon
    obtain ⟨c₁, c₂, hc12, hc1, hc2, hd1, hd2, hall₂⟩ :=
      two_children T.isTree hv3 hvn
    have hchildrenV (w : T.V) (hw : T.G.Adj v w)
        (hdw : T.G.dist (T.label d) w = T.G.dist (T.label d) v + 1) :
        w = u ∨ w = T.label x := by
      have hu := hall₂ u huv.symm hud
      have hx := hall₂ (T.label x) hxv.symm hxd1'
      have hw := hall₂ w hw hdw
      rcases hu with hu | hu <;> rcases hx with hx | hx <;> rcases hw with hw | hw <;>
        simp_all
    have hvcl : cluster T d v = s := by
      ext t
      constructor
      · intro ht
        obtain ⟨htd, htb⟩ := (cluster_mem T d v t).mp ht
        have hvx : v ≠ T.label t := by
          intro h; have h1 := degree_label T t; rw [← h, hv3] at h1; omega
        obtain ⟨w, hw, hdw, hwb⟩ := exists_child_toward T.isTree.connected htb hvx
        rcases hchildrenV w hw hdw with hw' | hw'
        · subst w
          have ht' : t ∈ cluster T d u := (cluster_mem T d _ t).mpr ⟨htd, hwb⟩
          rw [hucl] at ht'
          have hsub : ({y, z} : Finset X) ⊆ s := by
            rw [← hpx]; exact Finset.erase_subset _ _
          exact hsub ht'
        · subst w
          have ht' : t ∈ cluster T d (T.label x) := (cluster_mem T d _ t).mpr ⟨htd, hwb⟩
          rw [cluster_label T hxd] at ht'
          have he := Finset.mem_singleton.mp ht'; subst t
          exact hxs
      · intro ht
        by_cases htx : t = x
        · subst t
          apply (cluster_mem T d v x).mpr
          refine ⟨hxd, ?_⟩
          change T.G.dist (T.label d) v + T.G.dist v (T.label x) =
            T.G.dist (T.label d) (T.label x)
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr hxv.symm]
          omega
        · have hte : t ∈ s.erase x := Finset.mem_erase.mpr ⟨htx, ht⟩
          have htu : t ∈ cluster T d u := by rw [hucl]; rw [hpx] at hte; exact hte
          have hsub : cluster T d u ⊆ cluster T d v := cluster_mono T d (by
            change T.G.dist (T.label d) v + T.G.dist v u = T.G.dist (T.label d) u
            rw [SimpleGraph.dist_eq_one_iff_adj.mpr huv.symm]
            omega)
          exact hsub htu
    refine ⟨s.erase x, hpmem, ?_, ?_⟩
    · rw [hpx]
      exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hucl⟩
    · exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, hvcl⟩
  · rintro ⟨p, hpmem, hpmem', hsmem⟩
    have hpcard : p.card = 2 := (Finset.mem_powersetCard.mp hpmem).2
    obtain ⟨y, z, hyz, rfl⟩ := Finset.card_eq_two.mp hpcard
    have hpsub' : ({y, z} : Finset X) ⊆ s := (Finset.mem_powersetCard.mp hpmem).1
    have hlt : ({y, z} : Finset X).card < s.card := by
      have c := Finset.card_pair hyz; omega
    obtain ⟨x, hxs, hxp⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hys : y ∈ s := hpsub' (Finset.mem_insert_self y {z})
    have hzs : z ∈ s := hpsub' (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self z)))
    have hsub : insert x {y, z} ⊆ s := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with ht1 | ht2 | ht3 <;> subst t
      · exact hxs
      · exact hys
      · exact hzs
    have hcardI : Finset.card (insert x {y, z}) = 3 := by
      rw [Finset.card_insert_of_notMem hxp, Finset.card_pair hyz]
    have hseq : s = insert x {y, z} :=
      (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hyd : y ≠ d := fun h => hd (h ▸ hys)
    have hzd : z ≠ d := fun h => hd (h ▸ hzs)
    have hxd : x ≠ d := fun h => hd (h ▸ hxs)
    obtain ⟨u', hu'y, hu'z⟩ :=
      (cherry_iff_cluster T d y z hyd hzd hyz (by omega)).mpr hpmem'
    have hyzn : (T.label y : T.V) ≠ T.label z :=
      fun h => hyz (T.label.injective (Subtype.ext h))
    have hu'd : u' ≠ T.label d := by
      rintro rfl
      exact hyzn (adj_unique_of_degree_one (degree_label T d) hu'y.symm hu'z.symm)
    have hu'cl : cluster T d u' = {y, z} :=
      cherry_cluster T d y z u' hyd hzd hyz hu'y hu'z
    obtain ⟨v', _, hv'⟩ := Finset.mem_image.mp hsmem
    have hvs' : v' ≠ T.label d := by
      intro he
      rw [he, cluster_root T d] at hv'
      have hcard : Fintype.card X - 1 = 3 := by
        have hcc := congrArg Finset.card hv'
        simpa [Finset.card_erase_of_mem (Finset.mem_univ d), hs] using hcc
      omega
    have hv3' : T.G.degree v' = 3 := T.degree_eq_three v' (fun h => by
      obtain ⟨xw, hxw⟩ := T.label.surjective ⟨v', h⟩
      have hxwv : (T.label xw : T.V) = v' := congrArg Subtype.val hxw
      have hxwa : xw ≠ d := fun he => hvs' (by rw [← hxwv, he])
      rw [← hxwv, cluster_label T hxwa] at hv'
      have hcc := congrArg Finset.card hv'
      simp [hs] at hcc)
    obtain ⟨g₁, g₂, hg12, hg1, hg2, hd1, hd2, hall'⟩ :=
      two_children T.isTree hv3' hvs'
    have hg1d : g₁ ≠ T.label d := by
      intro he; have h0 := hd1; rw [he, SimpleGraph.dist_self] at h0; omega
    have hg2d : g₂ ≠ T.label d := by
      intro he; have h0 := hd2; rw [he, SimpleGraph.dist_self] at h0; omega
    have hchild (g : T.V) (hga : T.G.Adj v' g)
        (hgd : T.G.dist (T.label d) g = T.G.dist (T.label d) v' + 1)
        (hgd' : g ≠ T.label d) :
        cluster T d g ⊆ s ∧ cluster T d g ≠ s ∧
          ((cluster T d g).card = 1 ∨ (cluster T d g).card = 2) := by
      have hsub : cluster T d g ⊆ s := by
        rw [← hv']
        apply cluster_mono T d
        change T.G.dist (T.label d) v' + T.G.dist v' g = T.G.dist (T.label d) g
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hga]
        omega
      have hne : cluster T d g ≠ s := by
        rw [← hv']
        exact cluster_child_ne T d hvs' hga hgd
      refine ⟨hsub, hne, ?_⟩
      have hpos := (cluster_nonempty T d hgd').card_pos
      have hle : (cluster T d g).card ≤ 2 := by
        by_contra hcon
        have h3 : (cluster T d g).card = 3 := by
          have hle3 := Finset.card_le_card hsub
          omega
        exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
      omega
    obtain ⟨hc1sub, hc1ne, hc1card⟩ := hchild g₁ hg1 hd1 hg1d
    obtain ⟨hc2sub, hc2ne, hc2card⟩ := hchild g₂ hg2 hd2 hg2d
    have hc1mem : cluster T d g₁ ∈ clusterSet T d :=
      Finset.mem_image.mpr ⟨g₁, Finset.mem_univ _, rfl⟩
    have hc2mem : cluster T d g₂ ∈ clusterSet T d :=
      Finset.mem_image.mpr ⟨g₂, Finset.mem_univ _, rfl⟩
    have hcherry : ∀ t ∈ s, t ≠ x → T.G.Adj (T.label t : T.V) u' := by
      intro t ht htx
      have htI : t ∈ insert x ({y, z} : Finset X) := by rw [← hseq]; exact ht
      rcases Finset.mem_insert.mp htI with ht' | hyz'
      · subst t; exact False.elim (htx rfl)
      · rcases Finset.mem_insert.mp hyz' with ht'' | hz'
        · subst t; exact hu'y
        · rw [Finset.mem_singleton.mp hz']; exact hu'z
    have hA (g : T.V) (hgsub : cluster T d g ⊆ s)
        (hgmem : cluster T d g ∈ clusterSet T d)
        (hcard : (cluster T d g).card = 2) (hgd : g ≠ T.label d) :
        cluster T d g = {y, z} ∧ g = u' := by
      have hshare : ¬ Disjoint (cluster T d g) {y, z} := by
        intro hdis
        have hc := Finset.card_union_of_disjoint hdis
        have hle : (cluster T d g ∪ {y, z}).card ≤ s.card :=
          Finset.card_le_card (by
            intro t ht
            simp only [Finset.mem_union] at ht
            rcases ht with ht | ht
            · exact hgsub ht
            · rcases Finset.mem_insert.mp ht with ht' | hz
              · subst t; exact hys
              · rw [Finset.mem_singleton.mp hz]; exact hzs)
        have c2 := Finset.card_pair hyz
        omega
      have hH := isBinaryHierarchy_clusterSet T d
      rcases hH.2.2.2.1 _ hgmem _ hpmem' with h | h | h
      · have heq := Finset.eq_of_subset_of_card_le h (by
          have c := Finset.card_pair hyz; omega)
        exact ⟨heq, cluster_injective T d hgd hu'd (heq.trans hu'cl.symm)⟩
      · have heq := (Finset.eq_of_subset_of_card_le h (by
          have c := Finset.card_pair hyz; omega)).symm
        exact ⟨heq, cluster_injective T d hgd hu'd (heq.trans hu'cl.symm)⟩
      · exact False.elim (hshare h)
    have hB (g : T.V) (hga : T.G.Adj v' g) (hgsub : cluster T d g ⊆ s)
        (hcard : (cluster T d g).card = 1) (hgd : g ≠ T.label d) :
        cluster T d g = {x} ∧ g = T.label x := by
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
      have hws : w ∈ s := hgsub (by rw [hw]; exact Finset.mem_singleton_self w)
      by_cases hwx : w = x
      · have heq : cluster T d g = {x} := by rw [hw, hwx]
        exact ⟨heq, cluster_injective T d hgd (label_ne_root T hxd)
          (heq.trans (cluster_label T hxd).symm)⟩
      · exfalso
        have hwpair : w ∈ ({y, z} : Finset X) := by
          have hwsI : w ∈ insert x ({y, z} : Finset X) := by rw [← hseq]; exact hws
          rcases Finset.mem_insert.mp hwsI with h | h
          · exact False.elim (hwx h)
          · exact h
        have hwd : w ≠ d := fun h => hd (h ▸ hws)
        have hgleaf : g = T.label w :=
          cluster_injective T d hgd (label_ne_root T hwd)
            (hw.trans (cluster_label T hwd).symm)
        have hv'w : T.G.Adj v' (T.label w : T.V) := by rw [← hgleaf]; exact hga
        have hu'w : T.G.Adj (T.label w : T.V) u' := by
          rcases Finset.mem_insert.mp hwpair with hw' | hz
          · subst w; exact hu'y
          · rw [Finset.mem_singleton.mp hz]; exact hu'z
        have hequv : u' = v' :=
          adj_unique_of_degree_one (degree_label T w) hu'w hv'w.symm
        have hcontra : ({y, z} : Finset X) = s := by rw [← hu'cl, ← hv', hequv]
        have hcc := congrArg Finset.card hcontra
        simp [Finset.card_pair hyz, hs] at hcc
    rcases hc1card with hc1 | hc1 <;> rcases hc2card with hc2 | hc2
    · exfalso
      have hcover : s ⊆ cluster T d g₁ ∪ cluster T d g₂ := by
        intro t ht
        have htv' : t ∈ cluster T d v' := by rw [hv']; exact ht
        obtain ⟨htd, htb⟩ := (cluster_mem T d v' t).mp htv'
        have hvt : v' ≠ T.label t := by
          intro h; have h1 := degree_label T t; rw [← h, hv3'] at h1; omega
        obtain ⟨w, hw, hdw, hwb⟩ := exists_child_toward T.isTree.connected htb hvt
        have hw12 := hall' w hw hdw
        have hwt : t ∈ cluster T d w := (cluster_mem T d _ t).mpr ⟨htd, hwb⟩
        rcases hw12 with hw' | hw'
        · subst w; exact Finset.mem_union.mpr (Or.inl hwt)
        · subst w; exact Finset.mem_union.mpr (Or.inr hwt)
      have hle := Finset.card_le_card hcover
      have hub := Finset.card_union_le (cluster T d g₁) (cluster T d g₂)
      omega
    · obtain ⟨heq1, hgx1⟩ := hB g₁ hg1 hc1sub hc1 hg1d
      obtain ⟨heq2, hgu2⟩ := hA g₂ hc2sub hc2mem hc2 hg2d
      refine ⟨u', v', ?_, x, hxs, hcherry, ?_⟩
      · rw [hgu2] at hg2; exact hg2.symm
      · rw [hgx1] at hg1; exact hg1.symm
    · obtain ⟨heq1, hgu1⟩ := hA g₁ hc1sub hc1mem hc1 hg1d
      obtain ⟨heq2, hgx2⟩ := hB g₂ hg2 hc2sub hc2 hg2d
      refine ⟨u', v', ?_, x, hxs, hcherry, ?_⟩
      · rw [hgu1] at hg1; exact hg1.symm
      · rw [hgx2] at hg2; exact hg2.symm
    · obtain ⟨_, hgu1⟩ := hA g₁ hc1sub hc1mem hc1 hg1d
      obtain ⟨_, hgu2⟩ := hA g₂ hc2sub hc2mem hc2 hg2d
      exact False.elim (hg12 (hgu1.trans hgu2.symm))

private noncomputable def fiberEquiv {X : Type} [DecidableEq X] (S : Finset X)
    (a b x : X) (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x) :
    {H : Finset (Finset X) //
      IsBinaryHierarchy S H ∧ {a, b} ∈ H ∧ {a, b, x} ∈ H} ≃
      {H : Finset (Finset X) //
        IsBinaryHierarchy (S.erase b) H ∧ {a, x} ∈ H} where
  toFun H :=
    ⟨contractHierarchy b H.1,
      contractHierarchy_valid H.2.1 (Ne.symm hab) (by
        simpa [Finset.pair_comm] using H.2.2.1),
      by
        simp only [contractHierarchy, Finset.mem_erase, Finset.mem_image]
        refine ⟨?_, {a, b, x}, H.2.2.2, ?_⟩
        · intro he
          have c := Finset.card_pair hax
          rw [he] at c
          simp at c
        · ext y
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hyb, hy | hy | hy⟩
            · subst y; exact Or.inl rfl
            · subst y; exact False.elim (hyb rfl)
            · subst y; exact Or.inr rfl
          · rintro (hy | hy)
            · subst y; exact ⟨hab, Or.inl rfl⟩
            · subst y; exact ⟨Ne.symm hbx, Or.inr (Or.inr rfl)⟩⟩
  invFun H' :=
    ⟨expandHierarchy b a H'.1,
      by
        have hH' := expandHierarchy_valid H'.2.1 (Finset.notMem_erase _ _)
          (Finset.mem_erase.mpr ⟨hab, ha⟩)
        simpa [Finset.insert_erase hb] using hH',
      by
        have ha' : a ∈ S.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
        have hexpand_a : expandCluster b a {a} = {a, b} := by
          change (if a ∈ ({a} : Finset X) then insert b {a} else {a}) = {a, b}
          simp only [Finset.mem_singleton_self, ite_true]
          exact Finset.pair_comm b a
        simp only [expandHierarchy, Finset.mem_insert, Finset.mem_image]
        exact Or.inr (Or.inr ⟨{a}, H'.2.1.2.2.1 a ha', hexpand_a⟩),
      by
        have hexpand_ax : expandCluster b a {a, x} = {a, b, x} := by
          change (if a ∈ ({a, x} : Finset X) then insert b {a, x} else {a, x}) =
            {a, b, x}
          simp only [Finset.mem_insert_self, ite_true]
          ext y
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
        simp only [expandHierarchy, Finset.mem_insert, Finset.mem_image]
        exact Or.inr (Or.inr ⟨{a, x}, H'.2.2, hexpand_ax⟩)⟩
  left_inv H := Subtype.ext (expand_contract H.2.1 (Ne.symm hab) (by
    simpa [Finset.pair_comm] using H.2.2.1))
  right_inv H' := Subtype.ext (contract_expand H'.2.1 (Finset.notMem_erase _ _)
    (Finset.mem_erase.mpr ⟨hab, ha⟩))

open Classical in
private theorem nat_card_tripleInClass (n : ℕ) (hn : 6 ≤ n) (s : Finset (Fin n))
    (hs : s.card = 3) :
    Nat.card {q : TreeClass n // tripleInClass n s q} = 3 * (2 * n - 9)‼ := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : Fin n, a ∉ s := by
    have hlt : s.card < (Finset.univ : Finset (Fin n)).card := by
      rw [hs, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨a, ha⟩
  have hfiber (p : {p : Finset (Fin n) // p ∈ s.powersetCard 2}) :
      Nat.card {H : Finset (Finset (Fin n)) //
        IsBinaryHierarchy ((Finset.univ : Finset (Fin n)).erase a) H ∧
          p.1 ∈ H ∧ s ∈ H} = (2 * n - 9)‼ := by
    obtain ⟨p, hp⟩ := p
    have hpcard : p.card = 2 := (Finset.mem_powersetCard.mp hp).2
    have hpsub : p ⊆ s := (Finset.mem_powersetCard.mp hp).1
    obtain ⟨y, z, hyz, rfl⟩ := Finset.card_eq_two.mp hpcard
    have hlt : ({y, z} : Finset (Fin n)).card < s.card := by
      have c := Finset.card_pair hyz
      omega
    obtain ⟨x, hxs, hxp⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hsub : insert x {y, z} ⊆ s := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hxs
      · exact hpsub ht
    have hcardI : (insert x ({y, z} : Finset (Fin n))).card = 3 := by
      rw [Finset.card_insert_of_notMem hxp, Finset.card_pair hyz]
    have hseq : s = insert x {y, z} :=
      (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have htri : insert x ({y, z} : Finset (Fin n)) = {y, z, x} := by
      ext t
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hys : y ∈ s := hpsub (Finset.mem_insert_self y {z})
    have hzs : z ∈ s :=
      hpsub (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self z)))
    have hyS : y ∈ (Finset.univ : Finset (Fin n)).erase a :=
      Finset.mem_erase.mpr ⟨fun h => ha (h ▸ hys), Finset.mem_univ _⟩
    have hzS : z ∈ (Finset.univ : Finset (Fin n)).erase a :=
      Finset.mem_erase.mpr ⟨fun h => ha (h ▸ hzs), Finset.mem_univ _⟩
    have hyx : y ≠ x := fun h => hxp (h ▸ Finset.mem_insert_self y {z})
    have hzx : z ≠ x := fun h =>
      hxp (h ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self z)))
    have hxS : x ∈ ((Finset.univ : Finset (Fin n)).erase a).erase z :=
      Finset.mem_erase.mpr ⟨Ne.symm hzx,
        Finset.mem_erase.mpr ⟨fun h => ha (h ▸ hxs), Finset.mem_univ _⟩⟩
    change Nat.card {H : Finset (Finset (Fin n)) //
        IsBinaryHierarchy ((Finset.univ : Finset (Fin n)).erase a) H ∧
          {y, z} ∈ H ∧ s ∈ H} = (2 * n - 9)‼
    rw [hseq, htri,
      Nat.card_congr (fiberEquiv _ y z x hyS hzS hyz hyx hzx),
      nat_card_hierarchyCherry _ y x
        (Finset.mem_erase.mpr ⟨hyz, hyS⟩) hxS hyx]
    congr 1
    rw [Finset.card_erase_of_mem hzS,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      Fintype.card_fin]
    omega
  let e := quotEquivHierarchy a
  have htriple (q : TreeClass n) : tripleInClass n s q ↔
      ∃ p ∈ s.powersetCard 2, p ∈ (e q).1 ∧ s ∈ (e q).1 := by
    induction q using Quot.ind with
    | mk T =>
      change pitchforkAt T s ↔
        ∃ p ∈ s.powersetCard 2, p ∈ clusterSet T a ∧ s ∈ clusterSet T a
      exact pitchfork_iff_cluster T a s hs ha (by simpa using hn)
  let e' : {q : TreeClass n // tripleInClass n s q} ≃
      {H : Finset (Finset (Fin n)) //
        IsBinaryHierarchy ((Finset.univ : Finset (Fin n)).erase a) H ∧
          ∃ p ∈ s.powersetCard 2, p ∈ H ∧ s ∈ H} :=
    (e.subtypeEquiv htriple).trans (Equiv.subtypeSubtypeEquivSubtypeInter _ _)
  let f : {H : Finset (Finset (Fin n)) //
        IsBinaryHierarchy ((Finset.univ : Finset (Fin n)).erase a) H ∧
          ∃ p ∈ s.powersetCard 2, p ∈ H ∧ s ∈ H} ≃
      (Σ q : {p : Finset (Fin n) // p ∈ s.powersetCard 2},
        {H : Finset (Finset (Fin n)) //
          IsBinaryHierarchy ((Finset.univ : Finset (Fin n)).erase a) H ∧
            q.1 ∈ H ∧ s ∈ H}) :=
    { toFun := fun U => ⟨⟨Classical.choose U.2.2,
        (Classical.choose_spec U.2.2).1⟩,
        U.1, U.2.1, (Classical.choose_spec U.2.2).2.1,
        (Classical.choose_spec U.2.2).2.2⟩,
      invFun := fun V =>
        ⟨V.2.1, V.2.2.1, V.1.1, V.1.2, V.2.2.2.1, V.2.2.2.2⟩,
      left_inv := fun U => Subtype.ext rfl,
      right_inv := by
        rintro ⟨⟨p, hp⟩, H, hH, hpH, hsH⟩
        have hproof : ∃ p ∈ s.powersetCard 2, p ∈ H ∧ s ∈ H :=
          ⟨p, hp, hpH, hsH⟩
        have hch := Classical.choose_spec hproof
        have hpeq : Classical.choose hproof = p :=
          triple_pair_unique hH hs hch.1 hp hch.2.1 hpH
        change (⟨⟨Classical.choose hproof, (Classical.choose_spec hproof).1⟩,
          H, hH, (Classical.choose_spec hproof).2.1,
          (Classical.choose_spec hproof).2.2⟩ :
          (Σ q : {p : Finset (Fin n) // p ∈ s.powersetCard 2},
            {H : Finset (Finset (Fin n)) //
              IsBinaryHierarchy ((Finset.univ : Finset (Fin n)).erase a) H ∧
                q.1 ∈ H ∧ s ∈ H})) = _
        subst hpeq
        rfl }
  have hcard3 :
      Fintype.card {p : Finset (Fin n) // p ∈ s.powersetCard 2} = 3 := by
    rw [Fintype.card_coe, Finset.card_powersetCard, hs]
    decide
  rw [Nat.card_congr e', Nat.card_congr f, Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card, hfiber]
  rw [Finset.sum_const, Finset.card_univ, hcard3]
  simp

private theorem nat_cast_choose_three (n : ℕ) :
    ((n.choose 3 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
  induction n with
  | zero =>
    have h0 : Nat.choose 0 3 = 0 := rfl
    norm_num [h0]
  | succ n ih =>
    have hpascal : (n.succ).choose 3 = n.choose 2 + n.choose 3 :=
      Nat.choose_succ_succ n 2
    rw [hpascal, Nat.cast_add, Nat.cast_choose_two, ih]
    push_cast
    ring

/-- **The PDA pitchfork mean** (Choi, Thompson and Wu, Proposition 2). For
`n ≥ 6` the mean number of pitchforks of a uniform unrooted binary tree is
`n(n-1)(n-2) / (2 (2n-5) (2n-7))`.

Source: K. P. Choi, A. Thompson and T. Wu, "On cherry and pitchfork
distributions of random rooted and unrooted phylogenetic trees", Theor. Popul.
Biol. 132 (2020), 1-15; arXiv:2002.12643v1, Proposition 2. -/
public theorem pitchforkMean_eq (n : ℕ) (hn : 6 ≤ n) :
    pitchforkMean n =
      (n : ℝ) * (n - 1) * (n - 2) / (2 * (2 * n - 5) * (2 * n - 7))
    := by
  classical
  let : Finite (TreeClass n) := finite_treeClass n (by omega)
  let : Fintype (TreeClass n) := Fintype.ofFinite _
  have hsum : ∑ q : TreeClass n, classPitchforkCount n q =
      n.choose 3 * (3 * (2 * n - 9)‼) := by
    rw [sum_pitchforkCount_eq]
    calc
      _ = ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
          3 * (2 * n - 9)‼ := by
        apply Finset.sum_congr rfl
        intro s hs
        exact nat_card_tripleInClass n hn s (Finset.mem_powersetCard.mp hs).2
      _ = _ := by simp [Finset.card_powersetCard]
  have hd1 : (2 * n - 5)‼ = (2 * n - 5) * (2 * n - 7)‼ := by
    have he : 2 * n - 5 = (2 * n - 6) + 1 := by omega
    rw [he, Nat.doubleFactorial_add_one]
    congr 1
  have hd2 : (2 * n - 7)‼ = (2 * n - 7) * (2 * n - 9)‼ := by
    have he : 2 * n - 7 = (2 * n - 8) + 1 := by omega
    rw [he, Nat.doubleFactorial_add_one]
    congr 1
  have hd0 : ((2 * n - 9)‼ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.doubleFactorial_pos (2 * n - 9)))
  have hcast5 : ((2 * n - 5 : ℕ) : ℝ) = 2 * (n : ℝ) - 5 := by
    rw [Nat.cast_sub (by omega : 5 ≤ 2 * n)]
    norm_num
  have hcast7 : ((2 * n - 7 : ℕ) : ℝ) = 2 * (n : ℝ) - 7 := by
    rw [Nat.cast_sub (by omega : 7 ≤ 2 * n)]
    norm_num
  have h5 : (2 : ℝ) * (n : ℝ) - 5 ≠ 0 := by
    have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpos : (0 : ℝ) < 2 * (n : ℝ) - 5 := by linarith
    exact ne_of_gt hpos
  have h7 : (2 : ℝ) * (n : ℝ) - 7 ≠ 0 := by
    have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpos : (0 : ℝ) < 2 * (n : ℝ) - 7 := by linarith
    exact ne_of_gt hpos
  rw [pitchforkMean_eq_sum, ← Nat.cast_sum, hsum, Nat.cast_mul, Nat.cast_mul,
    nat_card_unrootedBinaryTree n (by omega), hd1, hd2, Nat.cast_mul,
    Nat.cast_mul, ← mul_assoc, ← mul_assoc, mul_div_mul_right _ _ hd0, hcast5,
    hcast7, nat_cast_choose_three]
  rw [div_eq_div_iff (mul_ne_zero h5 h7)
    (mul_ne_zero (mul_ne_zero (by norm_num) h5) h7)]
  ring

end WantedExt.Biology.Phylogenetics.UnrootedCherryDistributionWanted
