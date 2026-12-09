/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.GraphicalModels.PCSkeleton
public import Mathlib.Order.Minimal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Uniqueness of the Markov blanket of disease status

`WantedExt.Biology.MarkovBlanketUniquenessWanted.IsMarkovBlanket` defines inclusion-minimal
blankets through singleton conditional independences.

## Main results

`WantedExt.Biology.MarkovBlanketUniquenessWanted.markovBlanket_unique` proves uniqueness under
two-sided faithfulness, reduction of the conditional disease law on assignments with nonzero
genotype marginal, and existence of a faithful binary collider with a marginally independent
co-parent.

## References

B. Han, M. Park and X.-W. Chen, "A Markov blanket-based method for detecting causal
SNPs in GWAS", BMC Bioinformatics 11 (Suppl. 3) (2010), S5, Methods, "Markov Blanket":
Theorem 1 (uniqueness under faithfulness), the description of the blanket as parents,
children and spouses, and the remark that the blanket determines the distribution of `T`,
https://doi.org/10.1186/1471-2105-11-S3-S5. Faithfulness here is the two-sided notion
(conditional independence exactly when d-separated); Definition 1 there, as printed, states
only that every independence entailed by the graph holds in the joint law. The binary
collider witness is not from that source.
-/

@[expose] public section

namespace WantedExt.Biology.MarkovBlanketUniquenessWanted

open Cslib.MachineLearning.GraphicalModels MetaMathlibExt.FiniteWeight

/-- A minimal set of variables, excluding `T`, that makes disease status independent of
each remaining variable. Minimality is with respect to inclusion, not cardinality. -/
def IsMarkovBlanket {α : Type*} [Fintype α] {n : ℕ}
    (J : (Fin n → α) → ℝ) (T : Fin n) (M : Finset (Fin n)) : Prop :=
  Minimal (fun S : Finset (Fin n) =>
    T ∉ S ∧ ∀ X : Fin n, X ≠ T → X ∉ S → CondIndep J {T} {X} ↑S) M

private theorem blanket_subset {α : Type*} [Fintype α] [Nonempty α]
    {n : ℕ} (b : BayesNet α n) (T : Fin n) (hf : b.Faithful b.joint)
    (S : Finset (Fin n)) (hT : T ∉ S)
    (hS : ∀ X : Fin n, X ≠ T → X ∉ S → CondIndep b.joint {T} {X} ↑S) :
    b.markovBlanket T ⊆ S := by
  classical
  have adj_mem : ∀ X, b.Adj T X → X ∈ S := by
    intro X h
    by_contra hX
    have hne : X ≠ T := by
      rcases h with h | h
      · exact (ne_of_lt (h.lt b)).symm
      · exact ne_of_lt (h.lt b)
    exact hf.adjacencyFaithful T X S h hT hX (hS X hne hX)
  intro X hX
  obtain ⟨hne, hpa | hch | ⟨c, hTc, hXc⟩⟩ := (b.mem_markovBlanket).mp hX
  · exact adj_mem X (Or.inr hpa)
  · exact adj_mem X (Or.inl hch)
  · have hc : c ∈ S := adj_mem c (Or.inl hTc)
    by_contra hXS
    have hd : b.DSeparated {T} {X} ↑S := by
      have hi := hf {T} {X} S (by simp [hne.symm]) (by simpa using hT)
        (by simpa using hXS)
      simpa only [Finset.coe_singleton] using
        hi.mp (by simpa only [Finset.coe_singleton] using hS X hne hXS)
    have hp : b.IsPath T X [T, c, X] := by
      refine ⟨?_, ?_, rfl, rfl⟩
      · simp [hne.symm, (ne_of_lt (hTc.lt b)), (ne_of_lt (hXc.lt b)).symm]
      · simp [List.isChain_cons_cons, BayesNet.Adj, hTc, hXc]
    obtain ⟨k, hk, hb⟩ := hd T (by simp) X (by simp) [T, c, X] hp
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    change b.BlockedAt ↑S T c X at hb
    rcases hb with ⟨_, _, hdesc⟩ | ⟨hnot, _⟩
    · exact hdesc c Relation.ReflTransGen.refl hc
    · exact hnot ⟨hTc, hXc⟩

private theorem blanket_property {α : Type*} [Fintype α] [Nonempty α]
    {n : ℕ} (b : BayesNet α n) (T : Fin n) :
    T ∉ b.markovBlanket T ∧ ∀ X : Fin n, X ≠ T → X ∉ b.markovBlanket T →
      CondIndep b.joint {T} {X} ↑(b.markovBlanket T) := by
  refine ⟨b.not_mem_markovBlanket_self T, ?_⟩
  intro X hXT hX
  apply b.condIndep_of_dSeparated
  intro i hi j hj p hp
  apply b.dSeparated_markovBlanket T i hi j _ p hp
  simp only [Set.mem_singleton_iff] at hj
  subst j
  simp [hXT, hX]

private theorem blanket_characterization {α : Type*} [Fintype α] [Nonempty α]
    {n : ℕ} (b : BayesNet α n) (T : Fin n) (hf : b.Faithful b.joint) :
    ∀ M : Finset (Fin n), IsMarkovBlanket b.joint T M ↔ M = b.markovBlanket T := by
  intro M
  constructor
  · intro hM
    exact Finset.Subset.antisymm (hM.2 (blanket_property b T)
      (blanket_subset b T hf M hM.1.1 hM.1.2))
      (blanket_subset b T hf M hM.1.1 hM.1.2)
  · rintro rfl
    refine ⟨blanket_property b T, ?_⟩
    intro S hS _
    exact blanket_subset b T hf S hS.1 hS.2

private theorem blanket_ratio {α : Type*} [Fintype α] [Nonempty α]
    {n : ℕ} (b : BayesNet α n) (T : Fin n) (x : Fin n → α)
    (hx : marginal b.joint ↑(Finset.univ.erase T) x ≠ 0) :
    b.joint x / marginal b.joint ↑(Finset.univ.erase T) x =
      marginal b.joint ↑(insert T (b.markovBlanket T)) x /
        marginal b.joint ↑(b.markovBlanket T) x := by
  classical
  have hsub : b.markovBlanket T ⊆ Finset.univ.erase T := by
    intro i hi
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact fun h => b.not_mem_markovBlanket_self T (h ▸ hi)
  have hnonneg : ∀ y, 0 ≤ b.joint y := b.toChain.joint_nonneg n
  have hmb : marginal b.joint ↑(b.markovBlanket T) x ≠ 0 := by
    have hle := marginal_le_of_subset hnonneg hsub x
    have hpos := lt_of_le_of_ne (marginal_nonneg hnonneg _ x) (Ne.symm hx)
    exact ne_of_gt (hpos.trans_le hle)
  have h := b.condIndep_markovBlanket T x
  have hu : ({T} : Set (Fin n)) ∪ ↑(Finset.univ \ insert T (b.markovBlanket T)) ∪
      ↑(b.markovBlanket T) = Set.univ := by
    ext i
    simp only [Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_sdiff,
      Finset.mem_univ, Finset.mem_insert, true_and, Set.mem_univ]
    tauto
  have hg : ↑(Finset.univ \ insert T (b.markovBlanket T)) ∪ ↑(b.markovBlanket T) =
      (↑(Finset.univ.erase T) : Set (Fin n)) := by
    ext i
    simp only [Set.mem_union, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_insert, Finset.mem_erase, true_and, and_true]
    have hi : i ∈ b.markovBlanket T → i ≠ T := fun hi h =>
      b.not_mem_markovBlanket_self T (h ▸ hi)
    tauto
  rw [hu, marginal_univ, hg] at h
  apply (div_eq_div_iff hx hmb).2
  simpa only [Finset.coe_insert, Set.singleton_union] using h

private theorem collider_child_dependence (i : Fin 3) (hi : i = 0 ∨ i = 1)
    (S : Finset (Fin 3)) (hiS : i ∉ S) (h2S : (2 : Fin 3) ∉ S) :
    ¬ CondIndep Junctions.berksonNet.joint {i} {2} ↑S := by
  have hS : S ⊆ {if i = 0 then 1 else 0} := by
    intro k hk
    rcases hi with rfl | rfl <;> fin_cases k <;> simp_all
  rcases Finset.subset_singleton_iff.mp hS with rfl | rfl
  all_goals
    rcases hi with rfl | rfl
    all_goals
      intro hci
      have h0 := hci ![false, false, false]
      simp only [marginal, Finset.sum_filter] at h0
      have hu : (Finset.univ : Finset (Fin 3 → Bool)) =
          {![false, false, false], ![false, false, true], ![false, true, false],
            ![false, true, true], ![true, false, false], ![true, false, true],
            ![true, true, false], ![true, true, true]} := by decide
      rw [hu] at h0
      norm_num [Junctions.berksonNet_joint, Fin.forall_fin_succ] at h0

private theorem collider_pair (i j : Fin 3) (S : Finset (Fin 3))
    (hij : i ≠ j) (hi : i ∉ S) (hj : j ∉ S)
    (hci : CondIndep Junctions.berksonNet.joint {i} {j} ↑S) :
    ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) ∧ S = ∅ := by
  have hrev : CondIndep Junctions.berksonNet.joint {j} {i} ↑S := by
    have h : CondIndep Junctions.berksonNet.joint
        ↑({i} : Finset (Fin 3)) ↑({j} : Finset (Fin 3)) ↑S := by
      simpa only [Finset.coe_singleton] using hci
    simpa only [Finset.coe_singleton] using
      condIndep_symm (P := Junctions.berksonNet.joint)
        (X := {i}) (Y := {j}) (Z := S) h
  have hcases : ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) ∨
      ((i = 0 ∨ i = 1) ∧ j = 2) ∨ (i = 2 ∧ (j = 0 ∨ j = 1)) := by
    fin_cases i <;> fin_cases j <;> simp_all
  rcases hcases with hpair | ⟨hparent, rfl⟩ | ⟨rfl, hparent⟩
  · refine ⟨hpair, ?_⟩
    have hS : S ⊆ {(2 : Fin 3)} := by
      intro k hk
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases k <;> simp_all
    rcases Finset.subset_singleton_iff.mp hS with hS | hS
    · exact hS
    · subst S
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (Junctions.berksonNet_not_condIndep_given_collider
          (by simpa only [Finset.coe_singleton] using hci)).elim
      · exact (Junctions.berksonNet_not_condIndep_given_collider
          (by simpa only [Finset.coe_singleton] using hrev)).elim
  · exact (collider_child_dependence i hparent S hi hj hci).elim
  · exact (collider_child_dependence j hparent S hj hi hrev).elim

private theorem collider_faithful : Junctions.berksonNet.Faithful Junctions.berksonNet.joint := by
  intro X Y Z hXY hXZ hYZ
  constructor
  · intro hci i hi j hj p hp
    have hij : i ≠ j := fun h => Finset.disjoint_left.mp hXY hi (h ▸ hj)
    have hiZ : i ∉ Z := fun hz => Finset.disjoint_left.mp hXZ hi hz
    have hjZ : j ∉ Z := fun hz => Finset.disjoint_left.mp hYZ hj hz
    have hsingle : CondIndep Junctions.berksonNet.joint {i} {j} ↑Z := by
      have hx := condIndep_mono_left hci (Finset.singleton_subset_iff.mpr hi) hXY
      have hy := condIndep_mono_left
        (condIndep_symm (P := Junctions.berksonNet.joint) (X := {i}) (Y := Y) (Z := Z) hx)
        (Finset.singleton_subset_iff.mpr hj)
        (hXY.mono_left (Finset.singleton_subset_iff.mpr hi)).symm
      simpa only [Finset.coe_singleton] using condIndep_symm (P := Junctions.berksonNet.joint)
        (X := {j}) (Y := {i}) (Z := Z) hy
    obtain ⟨hpair, rfl⟩ := collider_pair i j Z hij hiZ hjZ hsingle
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa only [Finset.coe_empty] using
        Junctions.berkson_dsep_empty 0 (by simp) 1 (by simp) p hp
    · simpa only [Finset.coe_empty] using
        (BayesNet.DSeparated.symm Junctions.berksonNet Junctions.berkson_dsep_empty)
          1 (by simp) 0 (by simp) p hp
  · exact Junctions.berksonNet.condIndep_of_dSeparated

/-- In a faithful Bayesian network of finitely many discrete genotype and disease variables,
the minimal Markov blanket of disease status `T` is unique and consists precisely of its
parents, children and other parents of its children, excluding `T` itself.
The joint law is the existing factorized Bayesian-network law `b.joint`.

For every genotype assignment of nonzero marginal probability, the conditional disease law
given all genotypes equals the conditional law given the blanket genotypes. No strict
positivity of the joint law is assumed. Finite nonempty state spaces encode the possible
genotypes and disease states in a common alphabet.

A faithful binary collider `0 → 2 ← 1` witnesses that a SNP can be marginally independent
of disease status and still belong to its unique blanket as a co-parent of an interaction.

Source: B. Han, M. Park and X.-W. Chen, "A Markov blanket-based method for detecting causal
SNPs in GWAS", BMC Bioinformatics 11 (Suppl. 3) (2010), S5, Methods, "Markov Blanket":
Theorem 1 (uniqueness under faithfulness), the description of the blanket as parents,
children and spouses, and the remark that the blanket determines the distribution of `T`,
https://doi.org/10.1186/1471-2105-11-S3-S5. Faithfulness here is the two-sided notion
(conditional independence exactly when d-separated); Definition 1 there, as printed, states
only that every independence entailed by the graph holds in the joint law. The binary
collider witness is not from that source. -/
public theorem markovBlanket_unique {α : Type*} [Fintype α] [Nonempty α]
    (n : ℕ) (b : BayesNet α n) (T : Fin n) (hfaithful : b.Faithful b.joint) :
    (∀ M : Finset (Fin n), IsMarkovBlanket b.joint T M ↔ M = b.markovBlanket T) ∧
      (∀ x : Fin n → α, marginal b.joint ↑(Finset.univ.erase T) x ≠ 0 →
        b.joint x / marginal b.joint ↑(Finset.univ.erase T) x =
          marginal b.joint ↑(insert T (b.markovBlanket T)) x /
            marginal b.joint ↑(b.markovBlanket T) x) ∧
      (∃ c : BayesNet Bool 3, c.Faithful c.joint ∧
        (∀ i j : Fin 3, c.Edge i j ↔ (i = 0 ∨ i = 1) ∧ j = 2) ∧
        IsMarkovBlanket c.joint 0 (c.markovBlanket 0) ∧
        (1 : Fin 3) ∈ c.markovBlanket 0 ∧ CondIndep c.joint {0} {1} ∅)
     := by
  refine ⟨blanket_characterization b T hfaithful, ?_, ?_⟩
  · intro x hx
    exact blanket_ratio b T x hx
  · refine ⟨Junctions.berksonNet, collider_faithful, ?_, ?_, ?_,
      Junctions.berksonNet_condIndep_parents⟩
    · intro i j
      rw [Junctions.berkson_edge]
      tauto
    · exact (blanket_characterization Junctions.berksonNet 0 collider_faithful _).2 rfl
    · apply Junctions.berksonNet.mem_markovBlanket.mpr
      refine ⟨by decide, Or.inr (Or.inr ⟨2, ?_, ?_⟩)⟩ <;>
        rw [Junctions.berkson_edge] <;> decide

end WantedExt.Biology.MarkovBlanketUniquenessWanted
