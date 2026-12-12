/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Preorder.Chain
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Extension.Linear

/-!
# The Redheffer matrix of a finite poset

Replacing the least element's column of the zeta matrix by ones changes the determinant into
a sum of Möbius values. For the permanent, every contributing permutation fixes all elements
outside the orbit of the least element. This orbit lists a chain, in increasing order until
it returns to the least element. The identity corresponds to the singleton chain.
-/

open Matrix Finset Equiv

namespace Matrix

/-- **Redheffer matrix of a poset with a least element.**

The bottom column consists of ones. In every other column $y$, row $x$ contains one if
$x\le y$ and zero otherwise. A linear extension is not part of the data.

Source: H. S. Wilf, *The Redheffer matrix of a partially ordered set*, Electronic Journal of
Combinatorics 11 (2004), no. 2, [DOI](https://doi.org/10.37236/1867), read in
[arXiv:math/0408263v1, §3, p. 3](https://arxiv.org/pdf/math/0408263v1#page=3). The paper
numbers the elements compatibly with the order. The type-indexed matrix is defined here. -/
@[expose] public def posetRedheffer (P : Type*) [PartialOrder P] [OrderBot P]
    [DecidableLE P] [DecidableEq P] : Matrix P P ℤ :=
  fun x y ↦ if x ≤ y ∨ y = ⊥ then 1 else 0

namespace Redheffer

private def Good {P : Type*} [PartialOrder P] [OrderBot P] (σ : Equiv.Perm P) : Prop :=
  ∀ x, x ≤ σ x ∨ σ x = ⊥

private def BotChain {P : Type*} [PartialOrder P] [OrderBot P] (s : Finset P) : Prop :=
  ⊥ ∈ s ∧ IsChain (· ≤ ·) (s : Set P)

private noncomputable def orbitList {P : Type*} [PartialOrder P] [OrderBot P] [DecidableEq P]
    [Fintype P] (σ : Equiv.Perm P) : List P :=
  if σ ⊥ = ⊥ then [⊥] else σ.toList ⊥

section

open IncidenceAlgebra

variable (P : Type*) [PartialOrder P] [OrderBot P] [DecidableLE P] [DecidableEq P]
  [Fintype P] [LocallyFiniteOrder P]

/- The determinant is the sum of the Möbius function over intervals starting at bottom. -/
private theorem red_det : (posetRedheffer P).det = ∑ x : P, mu ℤ (⊥ : P) x := by
  classical
  let U : Matrix P P ℤ := fun i j ↦ mu ℤ i j
  let Z : Matrix P P ℤ := fun i j ↦ zeta ℤ i j
  -- Along a linear extension, the Möbius matrix is unit upper triangular.
  have hU : U.det = 1 := by
    let e : LinearExtension P ≃ P := Equiv.refl _
    let : Fintype (LinearExtension P) := Fintype.ofEquiv P e.symm
    rw [← det_submatrix_equiv_self e U, det_of_isUpperTriangular]
    · simp [submatrix, U]
    · intro i j hji
      change mu ℤ (e i) (e j) = 0
      apply apply_eq_zero_of_not_le
      intro hij
      exact hji.not_ge ((toLinearExtension (α := P)).monotone hij)
  have hUZ : U * Z = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    calc
      ∑ k, U i k * Z k j = ∑ k ∈ Icc i j, U i k * Z k j := by
        symm
        apply sum_subset (subset_univ _)
        intro k _ hk
        by_cases hik : i ≤ k
        · have hkj : ¬k ≤ j := fun h ↦ hk (mem_Icc.mpr ⟨hik, h⟩)
          simp [Z, hkj]
        · simp [U, apply_eq_zero_of_not_le hik]
      _ = ∑ k ∈ Icc i j, mu ℤ i k := sum_congr rfl fun k hk ↦ by
        simp [U, Z, (mem_Icc.mp hk).2]
      _ = _ := sum_Icc_mu_right ..
  have hR : posetRedheffer P = Z.updateCol ⊥ (fun _ ↦ 1) := by
    ext i j
    rw [Matrix.updateCol_apply]
    by_cases hj : j = ⊥ <;> simp [posetRedheffer, Z, hj]
  -- Multiplying on the left leaves the identity with just its bottom column replaced.
  calc
    (posetRedheffer P).det = (U * posetRedheffer P).det := by rw [det_mul, hU, one_mul]
    _ = ((1 : Matrix P P ℤ).updateCol ⊥ (U *ᵥ fun _ ↦ 1)).det := by
      rw [hR, Matrix.mul_updateCol, hUZ]
    _ = ∑ x : P, mu ℤ (⊥ : P) x := by simp [← cramer_apply, mulVec, dotProduct, U]

end

section

open Equiv.Perm

variable {P : Type*} [PartialOrder P] [OrderBot P] {σ : Equiv.Perm P}

/- Every point outside the cycle of `⊥` is fixed: its orbit ascends until it returns. -/
private theorem Good.apply_eq_self_of_not_sameCycle [Finite P] (h : Good σ) {x : P}
    (hx : ¬ σ.SameCycle ⊥ x) : σ x = x := by
  have hmono : Monotone (fun n : ℕ ↦ (σ ^ n) x) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [pow_succ', mul_apply]
    refine (h _).resolve_right fun heq ↦ hx ?_
    have hcycle : σ.SameCycle (σ ((σ ^ n) x)) x := by simpa using SameCycle.refl σ x
    rwa [heq] at hcycle
  obtain ⟨k, hk, _, hreturn⟩ := (SameCycle.refl σ x).exists_pow_eq''
  apply le_antisymm
  · simpa [hreturn] using hmono (show 1 ≤ k from hk)
  · simpa using hmono (Nat.zero_le 1)

/- A good permutation agrees everywhere with its cycle through `⊥`. -/
private theorem Good.cycleOf_bot [Finite P] [DecidableRel σ.SameCycle] (h : Good σ) :
    σ.cycleOf ⊥ = σ := by
  ext x
  by_cases hx : σ.SameCycle ⊥ x
  · exact hx.cycleOf_apply
  · exact (cycleOf_apply_of_not_sameCycle hx).trans (h.apply_eq_self_of_not_sameCycle hx).symm

/- Reading the bottom orbit as a permutation recovers the original good permutation. -/
private theorem orbitList_formPerm [Fintype P] [DecidableEq P] (h : Good σ) :
    (orbitList σ).formPerm = σ := by
  unfold orbitList
  split_ifs with hbot
  · rw [List.formPerm_singleton, ← h.cycleOf_bot]
    exact ((cycleOf_eq_one_iff σ).2 hbot).symm
  · exact (formPerm_toList σ ⊥).trans h.cycleOf_bot

end

section

variable {P : Type*} [PartialOrder P] [OrderBot P] [DecidableEq P] [Fintype P]

/- The bottom element belongs to its orbit list, even when it is a fixed point. -/
private theorem bot_mem_orbitList (σ : Equiv.Perm P) : (⊥ : P) ∈ orbitList σ := by
  unfold orbitList
  split_ifs with h
  · simp
  · exact Equiv.Perm.mem_toList_iff.mpr
      ⟨Equiv.Perm.SameCycle.refl σ ⊥, Equiv.Perm.mem_support.mpr h⟩

/- A good permutation visits the elements of the bottom orbit in strictly increasing order. -/
private theorem pairwise_lt_orbitList {σ : Equiv.Perm P} (hσ : Good σ) :
    (orbitList σ).Pairwise (· < ·) := by
  unfold orbitList
  split_ifs with hfix
  · simp
  · rw [← List.isChain_iff_pairwise, List.isChain_iff_getElem]
    intro k hk
    have hdistinct := σ.nodup_toList (⊥ : P)
    have hfirst := σ.toList_getElem_zero ⊥ (Equiv.Perm.mem_support.mpr hfix)
    have hstep : σ ((σ.toList ⊥)[k]) = (σ.toList ⊥)[k + 1] := by
      rw [σ.getElem_toList, σ.getElem_toList, pow_succ', Equiv.Perm.mul_apply]
    have hgood := hσ ((σ.toList ⊥)[k])
    rw [hstep] at hgood
    refine lt_of_le_of_ne (hgood.resolve_right ?_) ?_
    · intro heq
      exact (Nat.succ_ne_zero k) (hdistinct.getElem_inj.mp (heq.trans hfirst.symm))
    · intro heq
      exact (Nat.ne_of_lt (Nat.lt_succ_self k)) (hdistinct.getElem_inj.mp heq)

end

section

variable {P : Type*}

/- A finite chain containing bottom can be listed in strictly increasing order. -/
private theorem exists_sorted_chain [PartialOrder P] [OrderBot P] [DecidableEq P]
    {s : Finset P} (hs : BotChain s) : ∃ l : List P, l.Pairwise (· < ·) ∧ l.toFinset = s := by
  classical
  let : LinearOrder {x // x ∈ s} := hs.2.lt_of_le.linearOrder
  refine ⟨(s.attach.sort).map Subtype.val, ?_, ?_⟩
  · exact List.pairwise_map.mpr s.attach.sortedLT_sort.pairwise
  · ext x
    simp

/- Strictly increasing lists are determined by their underlying finsets. -/
private theorem sorted_ext [Preorder P] [DecidableEq P] {l k : List P} (hl : l.Pairwise (· < ·))
    (hk : k.Pairwise (· < ·)) (he : l.toFinset = k.toFinset) : l = k := by
  apply hl.eq_of_mem_iff hk
  intro x
  simpa only [List.mem_toFinset] using Finset.ext_iff.mp he x

/- A strictly increasing list containing bottom has a bottom-containing chain as its finset. -/
private theorem botChain_of_list [PartialOrder P] [OrderBot P] [DecidableEq P] (l : List P)
    (hl : l.Pairwise (· < ·)) (hb : ⊥ ∈ l) : BotChain l.toFinset := by
  refine ⟨List.mem_toFinset.mpr hb, ?_⟩
  let : Std.Symm (fun a b : P ↦ a ≤ b ∨ b ≤ a) := ⟨fun _ _ ↦ Or.symm⟩
  have h : l.Pairwise (fun a b ↦ a ≤ b ∨ b ≤ a) := hl.imp (fun hab ↦ Or.inl hab.le)
  intro x hx y hy hxy
  exact h.forall (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) hxy

end

section

variable {P : Type*} [PartialOrder P] [OrderBot P] [DecidableEq P]

/- A strictly increasing list containing bottom defines a good permutation. -/
private theorem good_formPerm (l : List P) (hl : l.Pairwise (· < ·)) (hb : ⊥ ∈ l) :
    Good l.formPerm := by
  obtain _ | ⟨a, t⟩ := l
  · simp at hb
  have ha : a = ⊥ := le_bot_iff.mp ((hl.imp le_of_lt).rel_head hb)
  intro x
  by_cases hx : x ∈ a :: t
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    by_cases hs : i + 1 < (a :: t).length
    · left
      rw [List.formPerm_apply_lt_getElem _ hl.nodup i hs]
      exact (List.pairwise_iff_getElem.mp hl i (i + 1) hi hs (Nat.lt_succ_self i)).le
    · have he : i = t.length := by simp only [List.length_cons] at hi hs; omega
      subst i
      exact Or.inr ((List.formPerm_apply_getElem_length a t).trans ha)
  · exact Or.inl (List.formPerm_apply_of_notMem hx).ge

/- Reading the bottom orbit recovers the original list, including the singleton `[⊥]`. -/
private theorem orbitList_of_formPerm [Fintype P] (l : List P) (hl : l.Pairwise (· < ·))
    (hb : ⊥ ∈ l) : orbitList l.formPerm = l := by
  obtain _ | ⟨a, t⟩ := l
  · simp at hb
  have ha : a = ⊥ := le_bot_iff.mp ((hl.imp le_of_lt).rel_head hb)
  subst a
  obtain _ | ⟨b, t⟩ := t
  · simp [orbitList]
  · have hb' : b ≠ ⊥ := (List.rel_of_pairwise_cons hl List.mem_cons_self).ne'
    rw [orbitList, ite_eq_right (by rwa [List.formPerm_apply_head _ _ _ hl.nodup])]
    exact Equiv.Perm.toList_formPerm_nontrivial _ (by simp) hl.nodup

end

section

private theorem perm_count_good (P : Type*) [PartialOrder P] [OrderBot P]
    [Fintype P] [DecidableEq P] [DecidableLE P] :
    (posetRedheffer P).permanent = (Nat.card {σ : Equiv.Perm P // Good σ} : ℤ) := by
  classical
  rw [← Matrix.permanent_transpose, Matrix.permanent, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  have weight (σ : Equiv.Perm P) : (∏ i, (posetRedheffer P)ᵀ (σ i) i) =
      if Good σ then 1 else 0 := by
    by_cases h : Good σ
    · rw [ite_eq_left h]
      exact prod_eq_one fun i _ ↦ (ite_eq_left (h i) : posetRedheffer P i (σ i) = 1)
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [ite_eq_right h]
      exact prod_eq_zero (mem_univ i) <| by simp [Matrix.transpose_apply, posetRedheffer, hi]
  simp only [weight, Finset.sum_boole]

end

private theorem card_good_eq_chains (P : Type*) [PartialOrder P] [OrderBot P] [Finite P] :
    Nat.card {σ : Equiv.Perm P // Good σ} = Nat.card {s : Finset P // BotChain s} := by
  classical
  let _ := Fintype.ofFinite P
  let F : {σ : Equiv.Perm P // Good σ} → {s : Finset P // BotChain s} := fun σ ↦
    ⟨(orbitList σ.val).toFinset, botChain_of_list _ (pairwise_lt_orbitList σ.prop)
      (bot_mem_orbitList _)⟩
  apply Nat.card_congr (Equiv.ofBijective F ?_)
  constructor
  · intro σ τ heq
    have he : (orbitList σ.val).toFinset = (orbitList τ.val).toFinset := congrArg Subtype.val heq
    have hlist := sorted_ext (pairwise_lt_orbitList σ.prop) (pairwise_lt_orbitList τ.prop) he
    apply Subtype.ext
    rw [← orbitList_formPerm σ.prop, ← orbitList_formPerm τ.prop, hlist]
  · intro s
    obtain ⟨l, hl, hls⟩ := exists_sorted_chain s.prop
    have hb : (⊥ : P) ∈ l := List.mem_toFinset.mp (hls ▸ s.prop.1)
    refine ⟨⟨l.formPerm, good_formPerm l hl hb⟩, Subtype.ext ?_⟩
    change (orbitList l.formPerm).toFinset = s.val
    rw [orbitList_of_formPerm l hl hb, hls]

/-- **Determinant and permanent of the Redheffer matrix of a finite poset.**

Let $P$ be a finite partially ordered set with least element $0$, and form its integer
Redheffer matrix $R$ by changing the $0$-column of the zeta matrix to ones. Its determinant
is $\sum_{x\in P}\mu(0,x)$. Its permanent counts all chains containing $0$, not just maximal
or saturated chains. In particular $\{0\}$ contributes one.

Source: H. S. Wilf, *The Redheffer matrix of a partially ordered set*, Electronic Journal of
Combinatorics 11 (2004), no. 2, [DOI](https://doi.org/10.37236/1867), read in
[arXiv:math/0408263v1, Theorem 2, p. 3](https://arxiv.org/pdf/math/0408263v1#page=3).
The formulation directly on the poset index type without a prescribed labeling is proved here. -/
public theorem det_and_permanent (P : Type*) [PartialOrder P] [OrderBot P] [Fintype P]
    [DecidableLE P] [DecidableEq P] [LocallyFiniteOrder P] :
    (posetRedheffer P).det = ∑ x : P, IncidenceAlgebra.mu ℤ (⊥ : P) x ∧
      (posetRedheffer P).permanent =
        (Nat.card {s : Finset P // ⊥ ∈ s ∧ IsChain (· ≤ ·) (s : Set P)} : ℤ) := by
  exact ⟨red_det P, (perm_count_good P).trans (congrArg Nat.cast (card_good_eq_chains P))⟩

end Redheffer

end Matrix
