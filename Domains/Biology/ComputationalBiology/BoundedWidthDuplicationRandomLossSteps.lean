/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import MathlibExt.Combinatorics.Enumerative.PermutationInversions
public import Domains.Biology.ComputationalBiology.BoundedWidthDuplicationRandomLossBasis

/-!
# The number of steps of bounded width

Following M. Bouvel and D. Rossin, Theoretical Computer Science 410 (2009) (arXiv:0801.2524),
Section 3, this file bounds the number of steps of width at most `K` needed to obtain a permutation
of `n` entries from the identity, for `2 ≤ K`.

* **Lower bounds** (Propositions 22 and 23). A step of width `w` creates at most `w ^ 2 / 4`
  inversions, and the permutations of `Fin n` have `n (n - 1) / 4` inversions on average, so on
  average at least `n (n - 1) / K ^ 2` steps are needed. A step of width at most `K` is a
  whole-genome step, so `⌈log₂ (des σ + 1)⌉` steps are needed to obtain `σ`; a permutation and its
  complement have `n - 1` descents together, so on average at least `log₂ ((n + 1) / 2) / 2` steps
  are needed.
* **Upper bound** (Proposition 20). With blocks of `m = ⌊K / 2⌋` positions, a scenario moves the
  genes of the first block of `σ` to the front by sweeping windows of width `2 m` from the right,
  each step carrying them `m` positions to the left, then arranges them by whole-genome steps inside
  the block, and does the same with the remaining genes. This takes at most `(⌈n / m⌉) ^ 2 +
  ⌈n / m⌉ ⌈log₂ m⌉` steps.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.BoundedWidthDuplicationRandomLoss

open MetaMathlibExt
open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted (HasPattern)
open Domains.Biology.ComputationalBiology.WholeGenomeDuplicationRandomLoss
open Excluded

namespace Steps

/-! ### Inversions of lists -/

-- The number of inversions of a list: pairs of entries, the larger one first.
def listInv : List ℕ → ℕ
  | [] => 0
  | x :: l => (l.filter fun y => decide (y < x)).length + listInv l

-- The number of pairs of an entry of `l₁` and a smaller entry of `l₂`.
def cross (l₁ l₂ : List ℕ) : ℕ := (l₁.map fun x => (l₂.filter fun y => decide (y < x)).length).sum

theorem listInv_append (l₁ l₂ : List ℕ) :
    listInv (l₁ ++ l₂) = listInv l₁ + listInv l₂ + cross l₁ l₂ := by
  induction l₁ with
  | nil => simp [listInv, cross]
  | cons x l₁ ih =>
    simp only [List.cons_append, listInv, ih, cross, List.map_cons, List.sum_cons,
      List.filter_append, List.length_append]
    ring

theorem cross_le (l₁ l₂ : List ℕ) : cross l₁ l₂ ≤ l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp [cross]
  | cons x l₁ ih =>
    simp only [cross, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have := List.length_filter_le (fun y => decide (y < x)) l₂
    nlinarith

theorem cross_perm_left {l₁ l₁' : List ℕ} (h : l₁.Perm l₁') (l₂ : List ℕ) :
    cross l₁ l₂ = cross l₁' l₂ :=
  (h.map _).sum_eq

theorem cross_perm_right (l₁ : List ℕ) {l₂ l₂' : List ℕ} (h : l₂.Perm l₂') :
    cross l₁ l₂ = cross l₁ l₂' :=
  congrArg List.sum (List.map_congr_left fun _ _ => (h.filter _).length_eq)

theorem listInv_filter_add_le (l : List ℕ) (p : ℕ → Bool) :
    listInv (l.filter p) + listInv (l.filter fun x => !p x) ≤ listInv l := by
  induction l with
  | nil => simp [listInv]
  | cons x l ih =>
    have hsub : ∀ q : ℕ → Bool, ((l.filter q).filter fun y => decide (y < x)).length ≤
        (l.filter fun y => decide (y < x)).length := by
      intro q
      calc ((l.filter q).filter fun y => decide (y < x)).length
          = ((l.filter fun y => decide (y < x)).filter q).length := by
            rw [List.filter_filter, List.filter_filter]
            congr 1
            exact List.filter_congr fun y _ => Bool.and_comm _ _
        _ ≤ _ := List.length_filter_le _ _
    have h1 := hsub p
    have h2 := hsub fun y => !p y
    cases hp : p x
    · simp only [List.filter_cons, hp, Bool.not_false, ite_true, Bool.false_eq_true, ite_false,
        listInv]
      omega
    · simp only [List.filter_cons, hp, Bool.not_true, ite_true, Bool.false_eq_true, ite_false,
        listInv]
      omega

-- A step of width `w` creates at most `w ^ 2 / 4` inversions.
theorem four_mul_listInv_step (A W B : List ℕ) (keep : ℕ → Bool) :
    4 * listInv (A ++ (W.filter keep ++ W.filter fun x => !keep x) ++ B) ≤
      4 * listInv (A ++ W ++ B) + W.length ^ 2 := by
  set Wk := W.filter keep
  set Wn := W.filter fun x => !keep x
  have hS : (Wk ++ Wn).Perm W := List.filter_append_perm keep W
  have hlen : Wk.length + Wn.length = W.length := by
    rw [← List.length_append, hS.length_eq]
  have e1 := listInv_append (A ++ (Wk ++ Wn)) B
  have e2 := listInv_append A (Wk ++ Wn)
  have e3 := listInv_append (A ++ W) B
  have e4 := listInv_append A W
  have e5 := listInv_append Wk Wn
  have c1 := cross_perm_right A hS
  have c2 := cross_perm_left (hS.append_left A) B
  have hf := listInv_filter_add_le W keep
  have hc := cross_le Wk Wn
  have hsq : 4 * (Wk.length * Wn.length) ≤ W.length ^ 2 := by
    rw [← hlen]
    nlinarith [sq_nonneg ((Wk.length : ℤ) - Wn.length)]
  rw [e1, e2, e5, c1, c2, e3, e4]
  nlinarith

theorem four_mul_listInv_le_of_reach {K : ℕ} :
    ∀ {k : ℕ} {g h : List ℕ}, Reach (K : ℕ∞) k g h → 4 * listInv h ≤ 4 * listInv g + k * K ^ 2
  | 0, _, _, hr => by
    have : _ = _ := hr
    subst this
    simp
  | k + 1, _, _, ⟨m, hr, A, W, B, keep, hm, hw, hh⟩ => by
    have ih := four_mul_listInv_le_of_reach hr
    have hw' : W.length ≤ K := by exact_mod_cast hw
    have hstep := four_mul_listInv_step A W B keep
    rw [← hm, ← hh] at hstep
    have : W.length ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hw' 2
    nlinarith

theorem listInv_eq_zero_of_pairwise {l : List ℕ} (h : l.Pairwise (· < ·)) : listInv l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    simp only [listInv, ih h.2, add_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff,
      decide_eq_true_eq, not_lt]
    exact fun y hy => (h.1 y hy).le

theorem length_filter_ofFn {n : ℕ} (f : Fin n → ℕ) (p : ℕ → Bool) :
    ((List.ofFn f).filter p).length = (Finset.univ.filter fun j => p (f j) = true).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.filter_cons, Fin.card_filter_univ_succ', ← ih]
    split_ifs <;> simp_all [add_comm]

-- The inversions of the one-line notation of a map are its pairs `i < j` with `f j < f i`.
theorem listInv_ofFn {n : ℕ} (f : Fin n → ℕ) :
    listInv (List.ofFn f) =
      (Finset.univ.filter fun q : Fin n × Fin n => q.1 < q.2 ∧ f q.2 < f q.1).card := by
  induction n with
  | zero => simp [listInv]
  | succ n ih =>
    rw [List.ofFn_succ, listInv, ih, length_filter_ofFn]
    simp only [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.succ_pos,
      Fin.not_lt_zero, false_and, true_and, ite_false, zero_add,
      Fin.succ_lt_succ_iff, decide_eq_true_eq]

theorem listInv_vals {n : ℕ} (σ : Equiv.Perm (Fin n)) : listInv (vals σ) = permInversionCount σ := by
  rw [vals, List.map_ofFn, listInv_ofFn, permInversionCount, permInversions]
  congr 1

-- A permutation obtainable in `k` steps of width at most `K` has at most `k K ^ 2 / 4` inversions.
theorem four_mul_permInversionCount_le {K n k : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : WidthObtainable K n k (List.ofFn σ)) : 4 * permInversionCount σ ≤ k * K ^ 2 := by
  have := four_mul_listInv_le_of_reach ((widthObtainable_iff_reach_vals σ).1 h)
  rwa [listInv_vals, listInv_eq_zero_of_pairwise List.pairwise_lt_range, mul_zero, zero_add]
    at this

/-! ### Descents -/

theorem clog_le_of_widthObtainable {K : ℕ∞} {n k : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : WidthObtainable K n k (List.ofFn σ)) : Nat.clog 2 (permDescents σ + 1) ≤ k :=
  Nat.clog_le_of_le_pow ((obtainable_iff σ).1 h.obtainable)

-- A permutation and its complement have `n - 1` descents together.
theorem permDescents_add_permDescents_revPerm_mul {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permDescents σ + permDescents ((Fin.revPerm : Equiv.Perm (Fin n)) * σ) = n - 1 := by
  unfold permDescents
  rw [← Finset.card_union_of_disjoint]
  · have : (Finset.univ.filter fun i : Fin n => ∃ h : i.val + 1 < n, σ ⟨i.val + 1, h⟩ < σ i) ∪
        (Finset.univ.filter fun i : Fin n =>
          ∃ h : i.val + 1 < n, ((Fin.revPerm : Equiv.Perm (Fin n)) * σ) ⟨i.val + 1, h⟩ <
            ((Fin.revPerm : Equiv.Perm (Fin n)) * σ) i) =
        Finset.univ.filter fun i : Fin n => (i : ℕ) < n - 1 := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> omega
      · intro hi
        have h : i.val + 1 < n := by omega
        have hne : σ ⟨i.val + 1, h⟩ ≠ σ i := fun e => by
          have := congrArg Fin.val (σ.injective e)
          simp at this
        rcases lt_or_gt_of_ne hne with h' | h'
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr ⟨h, h'⟩
    rw [this, Fin.card_filter_val_lt]
    omega
  · rw [Finset.disjoint_filter]
    rintro i - ⟨h, h₁⟩ ⟨h', h₂⟩
    simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev] at h₂
    exact lt_asymm h₁ h₂

/-! ### A scenario that moves blocks to the front -/

section Scenario

variable {α : Type*} [DecidableEq α]

-- Whole-genome steps on a genome of at most `K` genes are steps of width at most `K`.
theorem reach_of_obtainable {K n : ℕ} (hn : n ≤ K) :
    ∀ {k : ℕ} {h : List (Fin n)}, Obtainable n k h → Reach (K : ℕ∞) k (List.finRange n) h
  | 0, _, ho => ho.symm
  | k + 1, _, ⟨g, ho, hs⟩ => by
    have hr := reach_of_obtainable hn ho
    refine ⟨g, hr, isWindowStep_of_isStep ?_ hs⟩
    rw [hr.perm.length_eq, List.length_finRange]
    exact_mod_cast hn

-- A rearrangement of a list of at most `K` distinct genes takes at most `⌈log₂ (length)⌉` steps of
-- width at most `K`.
theorem exists_reach_arrange {K : ℕ} {l l' : List α} (hnd : l.Nodup) (hp : l'.Perm l)
    (hK : l.length ≤ K) : ∃ k ≤ Nat.clog 2 l.length, Reach (K : ℕ∞) k l l' := by
  have hlen : l'.length = l.length := hp.length_eq
  have hnd' : l'.Nodup := hp.nodup_iff.2 hnd
  have hmem : ∀ i : Fin l.length, l'[i.val]'(by omega) ∈ l := fun i => hp.subset (List.getElem_mem _)
  let f : Fin l.length → Fin l.length := fun i =>
    ⟨l.idxOf (l'[i.val]'(by omega)), List.idxOf_lt_length_of_mem (hmem i)⟩
  have hf : Function.Injective f := by
    intro i j h
    have h1 : l.idxOf (l'[i.val]'(by omega)) = l.idxOf (l'[j.val]'(by omega)) := congrArg Fin.val h
    have h2 := (List.idxOf_inj (hmem i)).1 h1
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd').1 h2)
  let τ : Equiv.Perm (Fin l.length) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
  have hτ : (List.ofFn τ).map (fun i => l[i.val]) = l' := by
    refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
    simp [τ, f, List.getElem_idxOf]
  have hd : permDescents τ + 1 ≤ 2 ^ Nat.clog 2 l.length := by
    have h1 := listDescents_le_length_sub_one (List.ofFn τ)
    rw [← permDescents_eq_listDescents, List.length_ofFn] at h1
    have h2 := Nat.le_pow_clog (b := 2) (by decide) l.length
    have h3 : 1 ≤ 2 ^ Nat.clog 2 l.length := Nat.one_le_two_pow
    omega
  refine ⟨Nat.clog 2 l.length, le_rfl, ?_⟩
  have hr := reach_of_obtainable hK ((obtainable_iff τ).2 hd)
  have := hr.map (fun i : Fin l.length => l[i.val]) (fun i _ j _ h =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h))
  rwa [hτ, ← List.ofFn_eq_map, List.ofFn_getElem] at this

-- Moving the genes `S` of `l` to the front, keeping their order and that of the others, takes at
-- most `length / m + 1` steps of width at most `2 m` when `l` holds at most `m` of them.
omit [DecidableEq α] in
theorem exists_reach_sweep {K m : ℕ} (hm : 1 ≤ m) (hK : 2 * m ≤ K) (S : α → Bool) :
    ∀ (l : List α), (l.filter S).length ≤ m →
      ∃ k ≤ l.length / m + 1, Reach (K : ℕ∞) k l (l.filter S ++ l.filter fun x => !S x) := by
  intro l
  induction hL : l.length using Nat.strong_induction_on generalizing l with
  | _ L ih =>
  intro hS
  by_cases hsmall : L ≤ 2 * m
  · have hlK : l.length ≤ K := by omega
    refine ⟨1, Nat.le_add_left _ _, reach_one ⟨[], l, [], S, by simp, ?_, by simp⟩⟩
    exact_mod_cast hlK
  · set u := l.take m
    set v := l.drop m
    have hlv : v.length = L - m := by simp [v, hL]
    have hvS : (v.filter S).length ≤ m :=
      ((List.drop_sublist m l).filter S).length_le.trans hS
    obtain ⟨k, hk, hr⟩ := ih (L - m) (by omega) v hlv hvS
    have hu : u.length = m := by simp [u, hL]; omega
    have hstep : IsWindowStep (K : ℕ∞) (u ++ (v.filter S ++ v.filter fun x => !S x))
        ((u ++ v).filter S ++ (u ++ v).filter fun x => !S x) := by
      refine ⟨[], u ++ v.filter S, v.filter fun x => !S x, S, by simp, ?_, ?_⟩
      · have : (u ++ v.filter S).length ≤ K := by simp; omega
        exact_mod_cast this
      · simp only [List.filter_append, List.filter_filter, List.nil_append, List.append_assoc]
        have h1 : (v.filter fun x => S x && S x) = v.filter S :=
          List.filter_congr fun x _ => by simp
        have h2 : (v.filter fun x => !S x && S x) = [] :=
          List.filter_eq_nil_iff.2 fun x _ => by simp
        simp only [h1, h2, List.nil_append]
    have hsplit : u ++ v = l := List.take_append_drop m l
    refine ⟨k + 1, ?_, ?_⟩
    · have : (L - m) / m + 1 = L / m := (Nat.div_eq_sub_div (by omega) (by omega)).symm
      omega
    · rw [← hsplit]
      exact ⟨_, hr.append_left u, hstep⟩

-- Any rearrangement of `L` distinct genes takes at most `(L / m + 1) (L / m + 1 + ⌈log₂ m⌉)`
-- steps of width at most `K`, for `1 ≤ m` and `2 m ≤ K`.
theorem exists_reach_blocks {K m : ℕ} (hm : 1 ≤ m) (hK : 2 * m ≤ K) :
    ∀ (L : ℕ) (l l' : List α), l.length = L → l.Nodup → l'.Perm l →
      ∃ k ≤ (L / m + 1) * (L / m + 1 + Nat.clog 2 m), Reach (K : ℕ∞) k l l' := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro l l' hL hnd hp
  by_cases hsmall : L ≤ m
  · obtain ⟨k, hk, hr⟩ := exists_reach_arrange (K := K) hnd hp (by omega)
    refine ⟨k, ?_, hr⟩
    have h1 : Nat.clog 2 L ≤ Nat.clog 2 m := Nat.clog_mono_right 2 hsmall
    rw [hL] at hk
    have h2 : Nat.clog 2 m ≤ (L / m + 1) * (L / m + 1 + Nat.clog 2 m) :=
      calc Nat.clog 2 m ≤ L / m + 1 + Nat.clog 2 m := Nat.le_add_left _ _
        _ ≤ (L / m + 1) * (L / m + 1 + Nat.clog 2 m) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega
  · have hnd' : l'.Nodup := hp.nodup_iff.2 hnd
    set T := l'.take m
    set S : α → Bool := fun x => decide (x ∈ T)
    have hT : (l.filter S).Perm T := by
      refine (List.perm_ext_iff_of_nodup (hnd.filter _) (hnd'.sublist (List.take_sublist _ _))).2
        fun x => ?_
      simp only [List.mem_filter, S, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hp.subset (List.mem_of_mem_take h), h⟩⟩
    have hTlen : T.length = m := by rw [List.length_take, hp.length_eq, hL]; omega
    have hD : (l.filter fun x => !S x).Perm (l'.drop m) := by
      refine (List.perm_ext_iff_of_nodup (hnd.filter _) (hnd'.sublist (List.drop_sublist _ _))).2
        fun x => ?_
      simp only [List.mem_filter, S, Bool.not_eq_true', decide_eq_false_iff_not]
      have hdisj := List.disjoint_of_nodup_append (by rw [List.take_append_drop]; exact hnd')
        (l₁ := T) (l₂ := l'.drop m)
      constructor
      · rintro ⟨hx, hxT⟩
        have hx' : x ∈ l' := hp.symm.subset hx
        rw [← List.take_append_drop m l', List.mem_append] at hx'
        exact hx'.resolve_left hxT
      · intro hx
        exact ⟨hp.subset (List.mem_of_mem_drop hx), fun hxT => hdisj hxT hx⟩
    obtain ⟨k₁, hk₁, hr₁⟩ := exists_reach_sweep hm hK S l (by rw [hT.length_eq, hTlen])
    obtain ⟨k₂, hk₂, hr₂⟩ := exists_reach_arrange (K := K) (hnd.filter S) hT.symm
      (by rw [hT.length_eq, hTlen]; omega)
    have hlenD : (l.filter fun x => !S x).length = L - m := by
      rw [hD.length_eq]
      simp [hp.length_eq, hL]
    obtain ⟨k₃, hk₃, hr₃⟩ := ih (L - m) (by omega) _ (l'.drop m) hlenD (hnd.filter _) hD.symm
    have hfin : T ++ l'.drop m = l' := List.take_append_drop m l'
    refine ⟨k₁ + k₂ + k₃, ?_, ?_⟩
    · rw [hT.length_eq, hTlen] at hk₂
      have hq : (L - m) / m + 1 = L / m := (Nat.div_eq_sub_div (by omega) (by omega)).symm
      rw [hL] at hk₁
      have hk₃' : k₃ ≤ (L / m) * (L / m + Nat.clog 2 m) := by
        calc k₃ ≤ ((L - m) / m + 1) * ((L - m) / m + 1 + Nat.clog 2 m) := hk₃
          _ = (L / m) * (L / m + Nat.clog 2 m) := by rw [hq]
      have e : (L / m + 1) * (L / m + 1 + Nat.clog 2 m) =
          (L / m) * (L / m + Nat.clog 2 m) + (L / m + 1 + Nat.clog 2 m) + L / m := by ring
      rw [e]
      generalize L / m * (L / m + Nat.clog 2 m) = P at hk₃' ⊢
      generalize L / m = q at hk₁ hk₃' ⊢
      omega
    · have := (hr₁.trans (hr₂.append_right _)).trans (hr₃.append_left T)
      rwa [hfin] at this

end Scenario

-- Every permutation of `Fin n` is obtainable from the identity in at most
-- `(n / ⌊K / 2⌋ + 1) (n / ⌊K / 2⌋ + 1 + ⌈log₂ ⌊K / 2⌋⌉)` steps of width at most `K`, for `K ≥ 2`.
theorem exists_widthObtainable_le {K n : ℕ} (hK : 2 ≤ K) (σ : Equiv.Perm (Fin n)) :
    ∃ k ≤ (n / (K / 2) + 1) * (n / (K / 2) + 1 + Nat.clog 2 (K / 2)),
      WidthObtainable K n k (List.ofFn σ) :=
  exists_reach_blocks (by omega) (by omega) n (List.finRange n) (List.ofFn σ) (by simp)
    (List.nodup_finRange n) (ofFn_perm_finRange σ)

end Steps

end Domains.Biology.ComputationalBiology.BoundedWidthDuplicationRandomLoss
