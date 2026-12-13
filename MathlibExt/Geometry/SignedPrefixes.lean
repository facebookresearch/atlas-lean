/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Algebra.BigOperators.Fin

/-!
# Signed prefixes and bounded orderings

For a nonempty indexed family in a real normed vector space with total sum zero, a
uniform bound on all signed prefixes for every permutation implies an unsigned ordering
with the same bound. Each permutation has one sign assignment for all its prefixes. The proof
minimizes the largest unsigned prefix norm and reorders positive terms forward and negative
terms backward.

The private lemmas `MathlibExt.Geometry.SignedPrefixesWanted.partition_bounds` and
`MathlibExt.Geometry.SignedPrefixesWanted.reordered_bound` bound the filtered sums and the
reordered list prefixes. `MathlibExt.Geometry.SignedPrefixesWanted.prefixRadius` and
`MathlibExt.Geometry.SignedPrefixesWanted.prefixRadius_le_iff` express the largest prefix norm.
`MathlibExt.Geometry.SignedPrefixesWanted.ordering_of_list` converts a list enumeration to a
permutation.

## Main results

* `MathlibExt.Geometry.SignedPrefixesWanted.exists_ordering_of_signed_prefixes`:
  a nonempty family with total sum zero and a uniform signed-prefix bound
  admits an ordering with every unsigned prefix bounded by the same constant.

## References

Sergei Chobanyan, Levon Chobanyan, Zaza Gorgadze, and Giorgi Ghlonti,
*An Algorithm for Finding a Near-Optimal Rearrangement in the Steinitz Functional*,
Bulletin of TICMI 27(1), 21–27 (2023), Theorem 2.1 and Remark 1, p. 22.
-/

@[expose] public section
namespace MathlibExt.Geometry.SignedPrefixesWanted

open scoped BigOperators

private theorem partition_bounds (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : Type*) (x : α → E) (p : α → Bool) (l : List α) (C B : ℝ)
    (hc : ‖(l.map x).sum‖ ≤ C)
    (hb : ‖(l.map fun i => if p i then x i else -x i).sum‖ ≤ B) :
    ‖((l.filter p).map x).sum‖ ≤ (C + B) / 2 ∧
    ‖((l.filter fun i => !p i).map x).sum‖ ≤ (C + B) / 2 := by
  have ht : ((l.filter p).map x).sum + ((l.filter fun i => !p i).map x).sum =
      (l.map x).sum := by
    simpa using List.sum_map_filter_add_sum_map_filter_not (fun i => p i = true) x l
  have hs : ((l.filter p).map x).sum - ((l.filter fun i => !p i).map x).sum =
      (l.map fun i => if p i then x i else -x i).sum := by
    simpa [sub_eq_add_neg, List.sum_neg, List.map_map, Function.comp_def] using
      (List.sum_map_ite (fun i => p i = true) x (fun i => -x i) l).symm
  let a := ((l.filter p).map x).sum
  let b := ((l.filter fun i => !p i).map x).sum
  have ha : (2 : ℝ) • a = (l.map x).sum +
      (l.map fun i => if p i then x i else -x i).sum := by
    dsimp [a, b]
    rw [two_smul ℝ, ← ht, ← hs]
    abel
  have hb' : (2 : ℝ) • b = (l.map x).sum -
      (l.map fun i => if p i then x i else -x i).sum := by
    dsimp [a, b]
    rw [two_smul ℝ, ← ht, ← hs]
    abel
  have hna : 2 * ‖a‖ ≤ C + B := by
    calc
      2 * ‖a‖ = ‖(2 : ℝ) • a‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ C + B := by rw [ha]; exact (norm_add_le _ _).trans (add_le_add hc hb)
  have hnb : 2 * ‖b‖ ≤ C + B := by
    calc
      2 * ‖b‖ = ‖(2 : ℝ) • b‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ C + B := by rw [hb']; exact (norm_sub_le _ _).trans (add_le_add hc hb)
  constructor <;> linarith

private theorem reordered_bound (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : Type*) (x : α → E) (p : α → Bool) (l : List α) (C B : ℝ)
    (hsum : (l.map x).sum = 0)
    (hc : ∀ t, t <+: l → ‖(t.map x).sum‖ ≤ C)
    (hb : ∀ t, t <+: l → ‖(t.map fun i => if p i then x i else -x i).sum‖ ≤ B) :
    ∀ t, t <+: l.filter p ++ (l.filter fun i => !p i).reverse →
      ‖(t.map x).sum‖ ≤ (C + B) / 2 := by
  intro t ht
  rcases List.prefix_or_prefix_of_prefix ht
    (List.prefix_append (l.filter p) (l.filter fun i => !p i).reverse) with h | h
  · obtain ⟨s, hs, rfl⟩ := List.prefix_filter_iff.mp h
    exact (partition_bounds E α x p s C B (hc s hs) (hb s hs)).1
  · obtain ⟨q, rfl⟩ := h
    have hq : q <+: (l.filter fun i => !p i).reverse :=
      (List.prefix_append_right_inj _).mp ht
    obtain ⟨r, hr⟩ := hq
    have hrev : r.reverse ++ q.reverse = l.filter fun i => !p i := by
      simpa only [List.reverse_append, List.reverse_reverse] using congrArg List.reverse hr
    have hrp : r.reverse <+: l.filter fun i => !p i := ⟨q.reverse, hrev⟩
    obtain ⟨s, hs, hsr⟩ := List.prefix_filter_iff.mp hrp
    have hz : ((l.filter p ++ q).map x).sum = -((r.reverse).map x).sum := by
      have hp : ((l.filter p).map x).sum + ((l.filter fun i => !p i).map x).sum =
          (l.map x).sum := by
        simpa using List.sum_map_filter_add_sum_map_filter_not (fun i => p i = true) x l
      rw [hsum, ← hrev] at hp
      simp only [List.map_append, List.sum_append, List.map_reverse, List.sum_reverse] at hp ⊢
      apply eq_neg_of_add_eq_zero_left
      simpa only [add_assoc, add_left_comm, add_comm] using hp
    rw [hz, norm_neg, hsr]
    exact (partition_bounds E α x p s C B (hc s hs) (hb s hs)).2

private def prefixRadius (E : Type*) [NormedAddCommGroup E]
    (α : Type*) (x : α → E) (l : List α) : ℝ :=
  (Finset.univ : Finset (Fin (l.length + 1))).sup' Finset.univ_nonempty
    (fun k => ‖((l.take k.val).map x).sum‖)

private theorem prefixRadius_le_iff (E : Type*) [NormedAddCommGroup E]
    (α : Type*) (x : α → E) (l : List α) (C : ℝ) :
    prefixRadius E α x l ≤ C ↔ ∀ t, t <+: l → ‖(t.map x).sum‖ ≤ C := by
  constructor
  · intro h t ht
    have hk : t.length < l.length + 1 := Nat.lt_succ_of_le ht.length_le
    have hm := Finset.le_sup' (fun k : Fin (l.length + 1) => ‖((l.take k.val).map x).sum‖)
      (Finset.mem_univ (⟨t.length, hk⟩ : Fin (l.length + 1)))
    calc
      ‖(t.map x).sum‖ = ‖((l.take t.length).map x).sum‖ := by
        rw [← List.prefix_iff_eq_take.mp ht]
      _ ≤ C := hm.trans h
  · intro h
    exact Finset.sup'_le _ _ (fun k _ => h _ (List.take_prefix k.val l))

private theorem ordering_of_list (N : ℕ) (l : List (Fin N))
    (hl : l.Perm (List.ofFn (Equiv.refl (Fin N)))) :
    ∃ σ : Equiv.Perm (Fin N), List.ofFn σ = l := by
  have hlen : l.length = N := by simpa using hl.length_eq
  have hnd : l.Nodup := hl.nodup_iff.mpr (List.nodup_ofFn.mpr (Equiv.refl _).injective)
  have hmem : ∀ i : Fin N, i ∈ l := by
    intro i
    exact hl.mem_iff.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
  let σ := (finCongr hlen.symm).trans (hnd.getEquivOfForallMemList l hmem)
  refine ⟨σ, ?_⟩
  change List.ofFn (fun i => l.get (Fin.cast hlen.symm i)) = l
  simpa only [List.ofFn_get] using (List.ofFn_congr hlen l.get).symm

/-- **Signed prefixes imply bounded orderings.** Let a nonempty indexed family of vectors in
a real normed vector space have total sum zero. Suppose that for every permutation there is
one choice of signs in `{−1, 1}` bounding the norm of every signed prefix by `B`. Then some
permutation has every unsigned prefix bounded by the same `B`. Prefix lengths include both
zero and the size of the family, so the signed-prefix condition implies `0 ≤ B`.

Source: Sergei Chobanyan, Levon Chobanyan, Zaza Gorgadze, and Giorgi Ghlonti,
*An Algorithm for Finding a Near-Optimal Rearrangement in the Steinitz Functional*,
Bulletin of TICMI 27(1), 21–27 (2023), Theorem 2.1 and Remark 1, p. 22. -/
public theorem exists_ordering_of_signed_prefixes
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (hN : 1 ≤ N) (x : Fin N → E) (hsum : ∑ i, x i = 0)
    (B : ℝ)
    (hsigned : ∀ π : Equiv.Perm (Fin N), ∃ ε : Fin N → ℝ,
      (∀ i, ε i = -1 ∨ ε i = 1) ∧
      ∀ k : ℕ, k ≤ N →
        ‖∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k), ε i • x (π i)‖ ≤ B) :
    ∃ σ : Equiv.Perm (Fin N), ∀ k : ℕ, k ≤ N →
      ‖∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k), x (σ i)‖ ≤ B := by
  classical
  have hB : 0 ≤ B := by
    obtain ⟨_, -, hbound⟩ := hsigned (Equiv.refl (Fin N))
    have hempty : Finset.univ.filter (fun i : Fin N => i.val < 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ => Nat.not_lt_zero i.val
    simpa only [hempty, Finset.sum_empty, norm_zero] using hbound 0 (Nat.zero_le N)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN))
  obtain ⟨π, hπ⟩ := Finite.exists_min (fun π : Equiv.Perm (Fin (n + 1)) =>
    prefixRadius E (Fin (n + 1)) x (List.ofFn π))
  let l := List.ofFn π
  let C := prefixRadius E (Fin (n + 1)) x l
  have hc : ∀ t, t <+: l → ‖(t.map x).sum‖ ≤ C :=
    (prefixRadius_le_iff E (Fin (n + 1)) x l C).mp le_rfl
  obtain ⟨ε, hε, hb⟩ := hsigned π
  let p : Fin (n + 1) → Bool := fun i => decide (ε (π.symm i) = 1)
  have he : (fun i => if p (π i) then x (π i) else -x (π i)) =
      (fun i => ε i • x (π i)) := by
    funext i
    rcases hε i with hi | hi <;> norm_num [p, hi]
  have hb' : ∀ t, t <+: l →
      ‖(t.map fun i => if p i then x i else -x i).sum‖ ≤ B := by
    intro t ht
    have hk : t.length ≤ n + 1 := by simpa [l] using ht.length_le
    have ht' : t.map (fun i => if p i then x i else -x i) =
        (List.ofFn fun i => ε i • x (π i)).take t.length := by
      calc
        _ = (l.take t.length).map (fun i => if p i then x i else -x i) :=
          congrArg (List.map _) (List.prefix_iff_eq_take.mp ht)
        _ = _ := by rw [List.map_take]; simp only [l, List.map_ofFn, Function.comp_def, he]
    rw [ht', List.sum_take_ofFn]
    exact hb t.length hk
  have hz : (l.map x).sum = 0 := by
    simp only [l, List.map_ofFn, List.sum_ofFn, Function.comp_def]
    exact (Equiv.sum_comp π x).trans hsum
  let l' := l.filter p ++ (l.filter fun i => !p i).reverse
  have hl' : l'.Perm (List.ofFn (Equiv.refl (Fin (n + 1)))) :=
    ((List.reverse_perm _).append_left _).trans
      ((List.filter_append_perm p l).trans (π.ofFn_comp_perm (Equiv.refl _)))
  obtain ⟨σ, hσ⟩ := ordering_of_list (n + 1) l' hl'
  have hnew : prefixRadius E (Fin (n + 1)) x (List.ofFn σ) ≤ (C + B) / 2 := by
    rw [hσ, prefixRadius_le_iff]
    exact reordered_bound E (Fin (n + 1)) x p l C B hz hc hb'
  have hCB : C ≤ B := by
    have hmin := hπ σ
    change C ≤ prefixRadius E (Fin (n + 1)) x (List.ofFn σ) at hmin
    linarith
  refine ⟨π, fun k _ => ?_⟩
  cases k with
  | zero => simpa using hB
  | succ k =>
    have h := (hc (l.take (k + 1)) (List.take_prefix (k + 1) l)).trans hCB
    simpa only [List.map_take, l, List.map_ofFn, List.sum_take_ofFn, Function.comp_def] using h

end MathlibExt.Geometry.SignedPrefixesWanted
