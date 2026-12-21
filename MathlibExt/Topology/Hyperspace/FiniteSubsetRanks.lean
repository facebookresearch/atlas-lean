/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Hyperspace.TupleDerivative
public import Mathlib.Topology.Sets.VietorisTopology
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # The collision term for Cantor–Bendixson ranks of finite subsets -/

public noncomputable section

open Set Filter Function TopologicalSpace Topology
open scoped CantorBendixson

namespace FiniteSubsetRank

variable {X : Type*} {n : ℕ}

-- Visit every label once and use all spare positions at a label of maximum weight.
private lemma attaining (A : Finset X) (ha : A.Nonempty) (hn : A.card ≤ n) (r : X → ℕ) :
    ∃ t : Fin n → X, range t = (A : Set X) ∧
      (∑ i, r (t i)) = (∑ a ∈ A, r a) + (n - A.card) * A.sup r := by
  classical
  obtain ⟨b,hb,eq⟩ := A.exists_mem_eq_sup ha r
  let e : Fin n ≃ A ⊕ Fin (n - A.card) := Fintype.equivOfCardEq (by simp; omega)
  let v : A ⊕ Fin (n - A.card) → X := Sum.elim Subtype.val (fun _ ↦ b)
  refine ⟨v ∘ e,?_,?_⟩
  · ext x; constructor
    · rintro ⟨i,rfl⟩; change v (e i) ∈ A; cases e i with
      | inl a => exact a.prop
      | inr _ => exact hb
    · intro hx; exact ⟨e.symm (.inl ⟨x,hx⟩),by simp [v]⟩
  · change (∑ i, (r ∘ v) (e i)) = _
    rw [e.sum_comp, Fintype.sum_sum_type]; simp [v,Finset.sum_attach A r,eq]

private lemma upper (A : Finset X) (t : Fin n → X) (e : range t = (A : Set X)) (r : X → ℕ) :
    (∑ i, r (t i)) ≤ (∑ a ∈ A, r a) + (n - A.card) * A.sup r := by
  classical
  have ex (a : A) : ∃ i, t i = a := by
    change a.val ∈ range t; rw [e]; exact a.prop
  choose pos hit using ex
  have inj : Injective pos := fun a b h ↦
    Subtype.ext ((hit a).symm.trans ((congrArg t h).trans (hit b)))
  let J := Finset.univ.image pos
  have card : J.card = A.card := by simp [J,Finset.card_image_of_injective _ inj]
  have once : (∑ i ∈ J, r (t i)) = ∑ a ∈ A, r a := by
    dsimp only [J]; rw [Finset.sum_image inj.injOn]; simpa only [hit] using Finset.sum_coe_sort A r
  have rest := (Finset.univ \ J).sum_le_card_nsmul (fun i ↦ r (t i)) (A.sup r)
    (fun i _ ↦ Finset.le_sup (show t i ∈ (A : Set X) from e ▸ mem_range_self i))
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ J),card,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at rest
  have split := Finset.sum_sdiff (f := fun i ↦ r (t i)) (Finset.subset_univ J)
  rw [← split,once,add_comm]; exact Nat.add_le_add_left (by simpa using rest) _

variable [TopologicalSpace X]

private def tupleSet [NeZero n] (t : Fin n → X) : NonemptyCompacts X :=
  ⟨⟨range t,(finite_range t).isCompact⟩,range_nonempty t⟩

private lemma tuple_image [NeZero n] : range (tupleSet (X := X) (n := n)) =
    {K : NonemptyCompacts X | (K : Set X).Finite ∧ (K : Set X).ncard ≤ n} := by
  ext K; constructor
  · rintro ⟨t,rfl⟩; refine ⟨finite_range t,?_⟩
    change (range t).ncard ≤ n
    simpa [ncard] using Nat.card_le_card_of_surjective _ (rangeFactorization_surjective (f := t))
  · rintro ⟨hk,hn⟩
    let A := hk.toFinset
    have e : (A : Set X) = K := hk.coe_toFinset
    obtain ⟨t,ht,_⟩  := attaining (n := n) A (by simpa [A] using K.nonempty)
      (by simpa only [ncard_eq_toFinset_card _ hk] using hn) (fun _ ↦ 0)
    exact ⟨t,NonemptyCompacts.ext (ht.trans e)⟩

private lemma finite_fiber [NeZero n] (K : NonemptyCompacts X) :
    (tupleSet (n := n) ⁻¹' {K}).Finite := by
  classical
  rcases (tupleSet (n := n) ⁻¹' {K}).eq_empty_or_nonempty with he | ⟨t,ht⟩
  · rw [he]; exact finite_empty
  let s := range t
  have : Finite s := (finite_range t).to_subtype
  let F := tupleSet (n := n) ⁻¹' {K}
  have eq (a : F) : range a.val = s :=
    congrArg SetLike.coe (a.prop.trans (show tupleSet t = K from ht).symm)
  let code (a : F) (i : Fin n) : s := ⟨a.val i,eq a ▸ mem_range_self i⟩
  have : Finite F := Finite.of_injective code fun a b h ↦ Subtype.ext (funext fun i ↦
    congrArg Subtype.val (congrFun h i))
  exact toFinite F

/-- **Finite-subset derivative stages are images of tuple stages.**

For $n>0$ and compact Hausdorff $X$, place the nonempty subsets of size at most $n$ in the
Vietoris hyperspace of nonempty compact sets. A set belongs to their $\alpha$th derivative
stage exactly when it is the support of some $n$-tuple in the $\alpha$th derivative stage
of $X^n$. A presentation means an ordered tuple with precisely that set of distinct entries.

Source: Derived here for the finite subset construction in J. Mostovoy,
[*Finite subset spaces of spheres*](https://arxiv.org/html/2603.01439v1), arXiv:2603.01439v1 (2026), §1, opening
paragraph. The paper introduces the equal-support quotient there, not this derivative identity. -/
theorem support_stages [CompactSpace X] [T2Space X] [NeZero n] (a : Ordinal)
    (K : NonemptyCompacts X) :
    K ∈ {L : NonemptyCompacts X | (L : Set X).Finite ∧ (L : Set X).ncard ≤ n}ᵈ[a] ↔
    ∃ t : Fin n → X, t ∈ (univ : Set (Fin n → X))ᵈ[a] ∧ range t = (K : Set X) := by
  let : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
  have hc : Continuous (tupleSet (X := X) (n := n)) :=
    NonemptyCompacts.isEmbedding_coe.continuous_iff.mpr vietoris.continuous_range_of_finite
  rw [← tuple_image,← image_univ,stages_image _ hc hc.isClosedMap finite_fiber isClosed_univ]
  exact exists_congr fun t ↦ and_congr_right fun _ ↦ ⟨fun e ↦ congrArg SetLike.coe e,
    fun e ↦ NonemptyCompacts.ext e⟩

/-- **Finite Cantor–Bendixson rank of a support with collisions.**

Let $A$ be a nonempty finite subset of a compact Hausdorff space $X$, with $|A|\le n$.
Suppose each $a\in A$ has finite point rank $r(a)$ in $X$, with isolated points of rank zero.
In the finite Vietoris subset space of supports of size at most $n$, the rank of $A$ is
$\sum_{a\in A} r(a)+(n-|A|)\max_{a\in A}r(a)$. Equivalently, $A$ survives the $k$th
finite derivative precisely when $k$ does not exceed this number. No finite-rank hypothesis
is imposed on points outside $A$.

Source: Collision formula derived here. C. Milliet, [*A remark on Cantor derivative*](https://arxiv.org/pdf/1104.0287), arXiv:1104.0287v1 (2011),
Proposition 3, proof p. 4, gives the product rule. J. Mostovoy, [*Finite subset spaces of
spheres*](https://arxiv.org/html/2603.01439v1), arXiv:2603.01439v1 (2026), §1, defines the equal-support quotient. Neither
passage states this maximum over multiplicities. -/
theorem collision [T2Space X] [CompactSpace X] (A : Finset X) (ha : A.Nonempty) (hn : A.card ≤ n)
    (r : X → ℕ) (rank : ∀ a ∈ A, ∀ k : ℕ, a ∈ (univ : Set X)ᵈ[(k : Ordinal)] ↔ k ≤ r a)
    (k : ℕ) :
    (⟨⟨(A : Set X),A.finite_toSet.isCompact⟩,ha⟩ : NonemptyCompacts X) ∈
      {L : NonemptyCompacts X | (L : Set X).Finite ∧ (L : Set X).ncard ≤ n}ᵈ[(k : Ordinal)] ↔
      k ≤ (∑ a ∈ A, r a) + (n-A.card) * A.sup r := by
  have : NeZero n := ⟨(ha.card_pos.trans_le hn).ne'⟩
  rw [support_stages]; constructor
  · rintro ⟨t,ht,he⟩; obtain ⟨d,hd,hm⟩ := (tuple_layers k t).mp ht
    change range t = (A : Set X) at he
    rw [← hd]; apply (Finset.sum_le_sum (g := fun i ↦ r (t i)) ?_).trans (upper A t he r)
    intro i _; exact (rank _ (show t i ∈ (A : Set X) from he ▸ mem_range_self i) _).mp (hm i)
  · intro le; obtain ⟨t,he,hmax⟩ := attaining A ha hn r
    have ht := (tuple_layers (∑ i, r (t i)) t).mpr ⟨fun i ↦ r (t i),rfl,fun i ↦
      (rank _ (show t i ∈ (A : Set X) from he ▸ mem_range_self i) _).mpr le_rfl⟩
    exact ⟨t,iteratedDerivedSet_antitone univ (by exact_mod_cast le.trans_eq hmax.symm) ht,he⟩

end FiniteSubsetRank
