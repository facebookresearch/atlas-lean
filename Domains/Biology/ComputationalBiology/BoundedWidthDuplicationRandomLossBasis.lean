/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.BoundedWidthDuplicationRandomLossOneStep

/-!
# Excluded patterns of the permutations obtainable in `p` steps of width at most `K`

Following M. Bouvel and D. Rossin, Theoretical Computer Science 410 (2009) (arXiv:0801.2524),
Section 2.3, this file bounds the size of the minimal permutations, for the pattern order, that are
not obtainable from the identity in at most `p` steps of width at most `K`, for finite `K`: such a
permutation has at most `(K p) ^ 2 + 2 K p + 2` entries, below the source's `(K p + 2) ^ 2 - 2`.

The argument works on one-line notations, as lists of natural numbers. A position `j` of a
permutation is *separating* when the entries before `j` and the entries up to `j` are exactly the
values below `j` and up to `j` (so the entry at `j` is `j`). A scenario of `k` steps of width at
most `K` touches at most `k K` positions, and every position it never touches is separating at every
stage of it, so a permutation obtainable in `p` steps has at most `K p` positions that are not
separating. Two facts bound a minimal excluded permutation `β` of size `N`:

* a fixed point can be inserted at an untouched position of a scenario, which gives a scenario of
  the same length; so `β` has no `K p + 1` consecutive separating positions (otherwise deleting one
  of them leaves a scenario that misses one of the others, or the identity), and if `β` has a
  separating position at all, deleting it shows that `β` has at most `K p` positions that are not
  separating, hence `N ≤ K p + (K p + 1) K p`;
* deleting an entry whose position and value are at distance `d` creates at most `d` separating
  positions; if `β` has no separating position, deleting its middle entry gives `N ≤ 2 K p + 2`.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.BoundedWidthDuplicationRandomLoss

open MetaMathlibExt
open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted (HasPattern)

namespace Excluded

variable {α : Type*}

/-! ### Inserting an entry -/

-- `l` with `x` inserted at position `y`.
def insertAt (y : ℕ) (x : α) (l : List α) : List α := l.take y ++ x :: l.drop y

theorem insertAt_append_left {y : ℕ} {x : α} {A C : List α} (hy : y ≤ A.length) :
    insertAt y x (A ++ C) = insertAt y x A ++ C := by
  simp [insertAt, List.take_append_of_le_length hy, List.drop_append_of_le_length hy]

theorem insertAt_append_right {y : ℕ} {x : α} {A C : List α} (hy : A.length ≤ y) :
    insertAt y x (A ++ C) = A ++ insertAt (y - A.length) x C := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hy
  simp [insertAt, List.take_append, List.drop_append, List.take_of_length_le,
    List.drop_of_length_le]

theorem length_insertAt {y : ℕ} {x : α} {l : List α} (hy : y ≤ l.length) :
    (insertAt y x l).length = l.length + 1 := by
  simp [insertAt]
  omega

-- A step whose window avoids position `y` commutes with inserting an entry at `y`.
theorem isWindowStep_insertAt {K : ℕ∞} {y : ℕ} {x : α} {A W B : List α} (keep : α → Bool)
    (hK : (W.length : ℕ∞) ≤ K) (hy : y < A.length ∨ A.length + W.length ≤ y) :
    IsWindowStep K (insertAt y x (A ++ W ++ B))
      (insertAt y x (A ++ (W.filter keep ++ W.filter fun x => !keep x) ++ B)) := by
  have hlen : (W.filter keep ++ W.filter fun x => !keep x).length = W.length :=
    (List.filter_append_perm keep W).length_eq
  rcases hy with hy | hy
  · rw [List.append_assoc, insertAt_append_left hy.le, List.append_assoc,
      insertAt_append_left hy.le]
    exact ⟨insertAt y x A, W, B, keep, by simp, hK, by simp⟩
  · have h1 : (A ++ W).length ≤ y := by simp; omega
    have h2 : (A ++ (W.filter keep ++ W.filter fun x => !keep x)).length ≤ y := by
      rw [List.length_append, hlen]; omega
    rw [insertAt_append_right h1, insertAt_append_right h2]
    refine ⟨A, W, insertAt (y - (A ++ W).length) x B, keep, by simp, hK, ?_⟩
    simp only [List.length_append, hlen, List.append_assoc]

/-! ### Values and positions -/

-- The values above `y` moved up by one, to make room for a new value `y`.
def lift (y v : ℕ) : ℕ := if v < y then v else v + 1

theorem lift_injective (y : ℕ) : Function.Injective (lift y) := by
  intro a b h
  simp only [lift] at h
  split_ifs at h <;> omega

-- `l` with a new entry `y` at position `y`, the values from `y` on moved up by one.
def insertFixed (y : ℕ) (l : List ℕ) : List ℕ := insertAt y y (l.map (lift y))

-- `l` with the entry at position `a` deleted, the values above it moved down by one.
def deleteAt (l : List ℕ) (a : ℕ) : List ℕ :=
  (l.eraseIdx a).map fun v => if l.getD a 0 < v then v - 1 else v

-- `c` is a cut of `l`: the entries at the positions below `c` are below `c`.
def IsCut (l : List ℕ) (c : ℕ) : Prop := ∀ v ∈ l.take c, v < c

instance (l : List ℕ) (c : ℕ) : Decidable (IsCut l c) := by
  unfold IsCut
  infer_instance

-- `j` is a separating position of `l`: both `j` and `j + 1` are cuts.
def IsSep (l : List ℕ) (j : ℕ) : Prop := IsCut l j ∧ IsCut l (j + 1)

instance (l : List ℕ) (j : ℕ) : Decidable (IsSep l j) := by
  unfold IsSep
  infer_instance

-- The positions of `l` that are not separating.
def nonSep (l : List ℕ) : Finset ℕ := (Finset.range l.length).filter fun j => ¬ IsSep l j

/-! ### Permutations of `range N` -/

section Range

variable {N : ℕ} {l : List ℕ}

theorem lt_of_mem_perm_range (hl : l.Perm (List.range N)) {v : ℕ} (hv : v ∈ l) : v < N :=
  List.mem_range.1 (hl.subset hv)

theorem length_of_perm_range (hl : l.Perm (List.range N)) : l.length = N := by
  rw [hl.length_eq, List.length_range]

-- Below a cut `c`, the first `c` entries are exactly the values below `c`.
theorem mem_take_of_isCut (hl : l.Perm (List.range N)) {c : ℕ} (hc : IsCut l c) (hcN : c ≤ N)
    {v : ℕ} (hv : v < c) : v ∈ l.take c := by
  have hnd : (l.take c).Nodup := (hl.nodup_iff.2 List.nodup_range).sublist (List.take_sublist _ _)
  have hsub : (l.take c).toFinset ⊆ Finset.range c := fun x hx =>
    Finset.mem_range.2 (hc x (List.mem_toFinset.1 hx))
  have hcard : (Finset.range c).card ≤ (l.take c).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, List.length_take, length_of_perm_range hl,
      Finset.card_range]
    omega
  have := Finset.eq_of_subset_of_card_le hsub hcard
  rw [← List.mem_toFinset, this]
  exact Finset.mem_range.2 hv

-- Past a cut `c`, the entries are at least `c`.
theorem le_getElem_of_isCut (hl : l.Perm (List.range N)) {c : ℕ} (hc : IsCut l c) (hcN : c ≤ N)
    {i : ℕ} (hi : c ≤ i) (hiN : i < l.length) : c ≤ l[i] := by
  by_contra hlt
  have hmem := mem_take_of_isCut hl hc hcN (lt_of_not_ge hlt)
  have hnd : l.Nodup := hl.nodup_iff.2 List.nodup_range
  obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.1 hmem
  rw [List.getElem_take] at hjv
  have := (List.Nodup.getElem_inj_iff hnd).1 hjv
  simp only [List.length_take] at hj
  omega

theorem getElem_eq_of_isSep (hl : l.Perm (List.range N)) {j : ℕ} (hj : IsSep l j)
    (hjN : j < l.length) : l[j] = j := by
  have hN := length_of_perm_range hl
  have h1 := le_getElem_of_isCut hl hj.1 (by omega) le_rfl hjN
  have h2 : l[j] < j + 1 := hj.2 _ (List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp⟩)
  omega

theorem isCut_of_forall {c : ℕ} (h : ∀ i (hi : i < l.length), i < c → l[i] < c) : IsCut l c := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
  simp only [List.length_take] at hi
  rw [List.getElem_take]
  exact h i (by omega) (by omega)

theorem getElem_lt_of_isCut {c : ℕ} (hc : IsCut l c) {i : ℕ} (hi : i < l.length) (hic : i < c) :
    l[i] < c :=
  hc _ (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)

theorem eq_range_of_forall (hl : l.Perm (List.range N)) (h : ∀ i (hi : i < l.length), l[i] = i) :
    l = List.range N :=
  List.ext_getElem (by rw [length_of_perm_range hl, List.length_range])
    fun i h₁ h₂ => by rw [h i h₁, List.getElem_range]

end Range

/-! ### Indices in appended lists -/

theorem getElem_append₃ {X Y Z : List α} {i : ℕ} (hi : i < (X ++ Y ++ Z).length) :
    (X ++ Y ++ Z)[i] = if h₁ : i < X.length then X[i] else
      if h₂ : i < X.length + Y.length then Y[i - X.length]'(by omega) else
        Z[i - X.length - Y.length]'(by simp at hi; omega) := by
  simp only [List.getElem_append, List.length_append]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem getElem_insertAt {y : ℕ} {x : α} {l : List α} (hy : y ≤ l.length) {i : ℕ}
    (hi : i < (insertAt y x l).length) :
    (insertAt y x l)[i] = if h₁ : i < y then l[i]'(by rw [length_insertAt hy] at hi; omega)
      else if h₂ : i = y then x else l[i - 1]'(by rw [length_insertAt hy] at hi; omega) := by
  simp only [insertAt, List.getElem_append, List.length_take, List.getElem_cons,
    List.getElem_take, List.getElem_drop]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-! ### Scenarios that touch few positions -/

-- `ReachWithin K U k g h`: `k` steps of width at most `K` lead from `g` to `h`, each of them with
-- its window among the positions `U`.
def ReachWithin (K : ℕ) (U : Finset ℕ) : ℕ → List ℕ → List ℕ → Prop
  | 0, g, h => g = h
  | k + 1, g, h => ∃ m, ReachWithin K U k g m ∧ ∃ (A W B : List ℕ) (keep : ℕ → Bool),
      m = A ++ W ++ B ∧ W.length ≤ K ∧
        h = A ++ (W.filter keep ++ W.filter fun x => !keep x) ++ B ∧
        ∀ i, A.length ≤ i → i < A.length + W.length → i ∈ U

theorem ReachWithin.mono {K : ℕ} {U U' : Finset ℕ} (hU : U ⊆ U') :
    ∀ {k : ℕ} {g h : List ℕ}, ReachWithin K U k g h → ReachWithin K U' k g h
  | 0, _, _, hr => hr
  | _ + 1, _, _, ⟨m, hr, A, W, B, keep, hm, hw, hh, hU'⟩ =>
    ⟨m, hr.mono hU, A, W, B, keep, hm, hw, hh, fun i h₁ h₂ => hU (hU' i h₁ h₂)⟩

theorem ReachWithin.reach {K : ℕ} {U : Finset ℕ} :
    ∀ {k : ℕ} {g h : List ℕ}, ReachWithin K U k g h → Reach (K : ℕ∞) k g h
  | 0, _, _, hr => hr
  | _ + 1, _, _, ⟨m, hr, A, W, B, keep, hm, hw, hh, _⟩ =>
    ⟨m, hr.reach, A, W, B, keep, hm, by exact_mod_cast hw, hh⟩

theorem exists_reachWithin {K : ℕ} :
    ∀ {k : ℕ} {g h : List ℕ}, Reach (K : ℕ∞) k g h →
      ∃ U : Finset ℕ, U.card ≤ k * K ∧ ReachWithin K U k g h
  | 0, _, _, hr => ⟨∅, by simp, hr⟩
  | k + 1, _, _, ⟨m, hr, A, W, B, keep, hm, hw, hh⟩ => by
    obtain ⟨U, hU, hrU⟩ := exists_reachWithin hr
    have hw' : W.length ≤ K := by exact_mod_cast hw
    refine ⟨U ∪ Finset.Ico A.length (A.length + W.length), ?_,
      ⟨m, hrU.mono Finset.subset_union_left, A, W, B, keep, hm, hw', hh, fun i h₁ h₂ =>
        Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨h₁, h₂⟩)⟩⟩
    calc (U ∪ Finset.Ico A.length (A.length + W.length)).card
        ≤ U.card + (Finset.Ico A.length (A.length + W.length)).card := Finset.card_union_le _ _
      _ ≤ k * K + K := by simp; omega
      _ = (k + 1) * K := by ring

theorem ReachWithin.perm {K : ℕ} {U : Finset ℕ} {k : ℕ} {g h : List ℕ}
    (hr : ReachWithin K U k g h) : h.Perm g :=
  hr.reach.perm

/-! ### Untouched positions -/

-- Position `y` of `l` holds `y`, and the positions below `y` hold the values below `y`.
def Untouched (l : List ℕ) (y : ℕ) : Prop :=
  ∃ hy : y < l.length, l[y] = y ∧ ∀ i (hi : i < l.length), (i < y ↔ l[i] < y)

theorem untouched_range {n y : ℕ} (hy : y < n) : Untouched (List.range n) y :=
  ⟨by simpa using hy, by simp, fun i hi => by simp⟩

theorem Untouched.isSep {l : List ℕ} {y : ℕ} (h : Untouched l y) : IsSep l y := by
  obtain ⟨hy, hyy, hlt⟩ := h
  refine ⟨isCut_of_forall fun i hi hiy => (hlt i hi).1 hiy, isCut_of_forall fun i hi hiy => ?_⟩
  rcases Nat.lt_or_ge i y with h | h
  · exact Nat.lt_succ_of_lt ((hlt i hi).1 h)
  · have : i = y := by omega
    subst this
    omega

-- A step whose window avoids an untouched position leaves it untouched.
theorem untouched_step {A W B : List ℕ} {keep : ℕ → Bool} {y : ℕ}
    (hm : Untouched (A ++ W ++ B) y) (hy : y < A.length ∨ A.length + W.length ≤ y) :
    Untouched (A ++ (W.filter keep ++ W.filter fun x => !keep x) ++ B) y := by
  set S := W.filter keep ++ W.filter fun x => !keep x
  have hS : S.Perm W := List.filter_append_perm keep W
  have hSlen : S.length = W.length := hS.length_eq
  obtain ⟨hyl, hyy, hlt⟩ := hm
  have hlen : (A ++ S ++ B).length = (A ++ W ++ B).length := by simp [hSlen]
  have hout : ∀ i (hi : i < (A ++ S ++ B).length), (i < A.length ∨ A.length + W.length ≤ i) →
      (A ++ S ++ B)[i] = (A ++ W ++ B)[i]'(by omega) := by
    intro i hi hio
    rw [getElem_append₃, getElem_append₃]
    rcases hio with h | h
    · simp [h]
    · have h1 : ¬ i < A.length := by omega
      have h3 : ¬ i < A.length + W.length := by omega
      simp only [h1, h3, dite_false, hSlen]
  have hin : ∀ i (hi : i < (A ++ S ++ B).length), A.length ≤ i → i < A.length + W.length →
      ∃ j, ∃ hj : j < (A ++ W ++ B).length, A.length ≤ j ∧ j < A.length + W.length ∧
        (A ++ S ++ B)[i] = (A ++ W ++ B)[j] := by
    intro i hi h₁ h₂
    have hmem : S[i - A.length]'(by omega) ∈ W := hS.subset (List.getElem_mem _)
    obtain ⟨t, ht, hWt⟩ := List.mem_iff_getElem.1 hmem
    refine ⟨A.length + t, by simp; omega, by omega, by omega, ?_⟩
    rw [getElem_append₃, getElem_append₃]
    simp only [show ¬ i < A.length by omega, show i < A.length + S.length by omega,
      show ¬ A.length + t < A.length by omega, show A.length + t < A.length + W.length by omega,
      dite_false, dite_true, Nat.add_sub_cancel_left]
    exact hWt.symm
  refine ⟨by omega, ?_, fun i hi => ?_⟩
  · rw [hout y (by omega) hy]
    exact hyy
  · by_cases hw : A.length ≤ i ∧ i < A.length + W.length
    · obtain ⟨j, hj, hj₁, hj₂, hji⟩ := hin i hi hw.1 hw.2
      rw [hji, ← hlt j hj]
      omega
    · rw [hout i hi (by omega)]
      exact hlt i (by omega)

theorem ReachWithin.untouched {K : ℕ} {U : Finset ℕ} {n y : ℕ} (hyU : y ∉ U) (hy : y < n) :
    ∀ {k : ℕ} {h : List ℕ}, ReachWithin K U k (List.range n) h → Untouched h y
  | 0, _, hr => hr ▸ untouched_range hy
  | _ + 1, _, ⟨m, hr, A, W, B, keep, hm, _, hh, hU⟩ => by
    subst hm hh
    refine untouched_step (hr.untouched hyU hy) ?_
    by_contra hc
    exact hyU (hU y (by omega) (by omega))

theorem ReachWithin.nonSep_subset {K : ℕ} {U : Finset ℕ} {n k : ℕ} {h : List ℕ}
    (hr : ReachWithin K U k (List.range n) h) : nonSep h ⊆ U := by
  intro j hj
  simp only [nonSep, Finset.mem_filter, Finset.mem_range] at hj
  by_contra hjU
  have hlen : h.length = n := by rw [hr.perm.length_eq, List.length_range]
  exact hj.2 (hr.untouched hjU (by omega)).isSep

/-! ### Inserting a fixed point at an untouched position -/

theorem insertFixed_range {n y : ℕ} (hy : y ≤ n) :
    insertFixed y (List.range n) = List.range (n + 1) := by
  have hy' : y ≤ ((List.range n).map (lift y)).length := by simpa using hy
  unfold insertFixed
  refine List.ext_getElem (by rw [length_insertAt hy']; simp) fun i h₁ h₂ => ?_
  rw [getElem_insertAt hy']
  simp only [List.getElem_map, List.getElem_range, lift]
  split_ifs <;> omega

theorem isWindowStep_insertFixed {K : ℕ∞} {y : ℕ} {A W B : List ℕ} (keep : ℕ → Bool)
    (hK : (W.length : ℕ∞) ≤ K) (hy : y < A.length ∨ A.length + W.length ≤ y) :
    IsWindowStep K (insertFixed y (A ++ W ++ B))
      (insertFixed y (A ++ (W.filter keep ++ W.filter fun x => !keep x) ++ B)) := by
  let keep' : ℕ → Bool := fun v => keep (Function.invFun (lift y) v)
  have hk : ∀ x, keep' (lift y x) = keep x := fun x => by
    simp only [keep', Function.leftInverse_invFun (lift_injective y) x]
  have e1 : (W.filter keep).map (lift y) = (W.map (lift y)).filter keep' := by
    rw [List.filter_map]
    exact congrArg _ (List.filter_congr fun x _ => by simp [hk])
  have e2 : (W.filter fun x => !keep x).map (lift y) =
      (W.map (lift y)).filter fun v => !keep' v := by
    rw [List.filter_map]
    exact congrArg _ (List.filter_congr fun x _ => by simp [hk])
  simp only [insertFixed, List.map_append, e1, e2]
  exact isWindowStep_insertAt keep' (by simpa using hK) (by simpa using hy)

theorem ReachWithin.reach_insertFixed {K : ℕ} {U : Finset ℕ} {n y : ℕ} (hyU : y ∉ U)
    (hy : y ≤ n) : ∀ {k : ℕ} {h : List ℕ}, ReachWithin K U k (List.range n) h →
      Reach (K : ℕ∞) k (List.range (n + 1)) (insertFixed y h)
  | 0, _, hr => by
    have : List.range n = _ := hr
    rw [← this, insertFixed_range hy]
    rfl
  | _ + 1, _, ⟨m, hr, A, W, B, keep, hm, hw, hh, hU⟩ => by
    subst hm hh
    refine ⟨_, hr.reach_insertFixed hyU hy, isWindowStep_insertFixed keep (by exact_mod_cast hw) ?_⟩
    by_contra hc
    exact hyU (hU y (by omega) (by omega))

/-! ### Deleting an entry -/

section Delete

variable {N : ℕ} {l : List ℕ}

theorem isCut_iff {c : ℕ} : IsCut l c ↔ ∀ i (hi : i < l.length), i < c → l[i] < c :=
  ⟨fun h _ hi hic => getElem_lt_of_isCut h hi hic, isCut_of_forall⟩

theorem length_deleteAt (hl : l.Perm (List.range N)) {a : ℕ} (ha : a < N) :
    (deleteAt l a).length = N - 1 := by
  simp [deleteAt, List.length_eraseIdx, length_of_perm_range hl, ha]

theorem getElem_deleteAt_of_lt {a : ℕ} (ha : a < l.length) {t : ℕ} (hta : t < a)
    (h : t < (deleteAt l a).length) :
    (deleteAt l a)[t] =
      if l[a] < l[t]'(by omega) then l[t]'(by omega) - 1 else l[t]'(by omega) := by
  simp only [deleteAt, List.getElem_map, List.getElem_eraseIdx, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem ha, Option.getD_some, hta, dite_true]

theorem getElem_deleteAt_of_ge {a : ℕ} (ha : a < l.length) {t : ℕ} (hta : a ≤ t)
    (h : t < (deleteAt l a).length) :
    (deleteAt l a)[t] =
      if l[a] < l[t + 1]'(by simp [deleteAt, List.length_eraseIdx, ha] at h; omega)
      then l[t + 1]'(by simp [deleteAt, List.length_eraseIdx, ha] at h; omega) - 1
      else l[t + 1]'(by simp [deleteAt, List.length_eraseIdx, ha] at h; omega) := by
  simp only [deleteAt, List.getElem_map, List.getElem_eraseIdx, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem ha, Option.getD_some, show ¬ t < a by omega, dite_false]

theorem getElem_ne_of_ne (hl : l.Perm (List.range N)) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (hij : i ≠ j) : l[i] ≠ l[j] := fun h =>
  hij ((List.Nodup.getElem_inj_iff (hl.nodup_iff.2 List.nodup_range)).1 h)

-- Cuts below the deleted entry, in position and in value, are unchanged.
theorem isCut_deleteAt_iff_of_le (hl : l.Perm (List.range N)) {a c : ℕ} (ha : a < N)
    (hca : c ≤ a) (hcb : c ≤ l[a]'(by rw [length_of_perm_range hl]; exact ha)) (hcN : c ≤ N - 1) :
    IsCut (deleteAt l a) c ↔ IsCut l c := by
  have hlen := length_of_perm_range hl
  have hdl := length_deleteAt hl ha
  rw [isCut_iff, isCut_iff]
  constructor
  · intro h i hi hic
    have := h i (by omega) hic
    rw [getElem_deleteAt_of_lt (by omega) (by omega)] at this
    have hne := getElem_ne_of_ne hl hi (by omega : a < l.length) (by omega)
    split_ifs at this <;> omega
  · intro h i hi hic
    rw [getElem_deleteAt_of_lt (by omega) (by omega)]
    have := h i (by omega) hic
    split_ifs <;> omega

-- Cuts above the deleted entry, in position and in value, move down by one.
theorem isCut_deleteAt_iff_of_ge (hl : l.Perm (List.range N)) {a c : ℕ} (ha : a < N)
    (hca : a ≤ c) (hcb : l[a]'(by rw [length_of_perm_range hl]; exact ha) ≤ c) (hcN : c ≤ N - 1) :
    IsCut (deleteAt l a) c ↔ IsCut l (c + 1) := by
  have hlen := length_of_perm_range hl
  have hdl := length_deleteAt hl ha
  rw [isCut_iff, isCut_iff]
  constructor
  · intro h i hi hic
    rcases lt_trichotomy i a with hia | rfl | hia
    · have := h i (by omega) (by omega)
      rw [getElem_deleteAt_of_lt (by omega) hia] at this
      split_ifs at this <;> omega
    · omega
    · have := h (i - 1) (by omega) (by omega)
      rw [getElem_deleteAt_of_ge (by omega) (by omega)] at this
      simp only [show i - 1 + 1 = i by omega] at this
      split_ifs at this <;> omega
  · intro h i hi hic
    by_cases hia : i < a
    · rw [getElem_deleteAt_of_lt (by omega) hia]
      have := h i (by omega) (by omega)
      have hne := getElem_ne_of_ne hl (by omega : i < l.length) (by omega : a < l.length) (by omega)
      split_ifs <;> omega
    · rw [getElem_deleteAt_of_ge (by omega) (by omega)]
      have := h (i + 1) (by omega) (by omega)
      have hne := getElem_ne_of_ne hl (by omega : i + 1 < l.length) (by omega : a < l.length)
        (by omega)
      split_ifs <;> omega

-- Deleting a separating position keeps the other positions that are not separating.
theorem card_nonSep_le_of_isSep (hl : l.Perm (List.range N)) {z : ℕ} (hz : z < N)
    (hsep : IsSep l z) : (nonSep l).card ≤ (nonSep (deleteAt l z)).card := by
  have hlen := length_of_perm_range hl
  have hzz : l[z]'(by omega) = z := getElem_eq_of_isSep hl hsep (by omega)
  refine Finset.card_le_card_of_injOn (fun t => if t < z then t else t - 1) ?_ ?_
  · intro t ht
    simp only [nonSep, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ht
    simp only [nonSep, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq,
      length_deleteAt hl hz]
    have htz : t ≠ z := fun h => ht.2 (h ▸ hsep)
    split_ifs with h
    · refine ⟨by omega, fun hs => ht.2 ⟨?_, ?_⟩⟩
      · exact (isCut_deleteAt_iff_of_le hl hz (by omega) (by omega) (by omega)).1 hs.1
      · exact (isCut_deleteAt_iff_of_le hl hz (by omega) (by omega) (by omega)).1 hs.2
    · refine ⟨by omega, fun hs => ht.2 ⟨?_, ?_⟩⟩
      · have := (isCut_deleteAt_iff_of_ge hl hz (by omega) (by omega) (by omega)).1 hs.1
        rwa [show t - 1 + 1 = t by omega] at this
      · have := (isCut_deleteAt_iff_of_ge hl hz (by omega) (by omega) (by omega)).1 hs.2
        rwa [show t - 1 + 1 + 1 = t + 1 by omega] at this
  · intro t₁ ht₁ t₂ ht₂ he
    simp only [nonSep, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ht₁ ht₂
    have h₁ : t₁ ≠ z := fun h => ht₁.2 (h ▸ hsep)
    have h₂ : t₂ ≠ z := fun h => ht₂.2 (h ▸ hsep)
    simp only at he
    split_ifs at he <;> omega

-- If `l` has no separating position, deleting the entry at `a` gives separating positions only
-- between `a` and the deleted value.
theorem isSep_deleteAt_mem (hl : l.Perm (List.range N)) (hno : ∀ j < N, ¬ IsSep l j) {a : ℕ}
    (ha : a < N) {j : ℕ} (hj : j < N - 1) (hs : IsSep (deleteAt l a) j) :
    min a (l[a]'(by rw [length_of_perm_range hl]; exact ha)) ≤ j ∧
      j < max a (l[a]'(by rw [length_of_perm_range hl]; exact ha)) := by
  have hlen := length_of_perm_range hl
  set b := l[a]'(by omega)
  constructor
  · by_contra h
    exact hno j (by omega)
      ⟨(isCut_deleteAt_iff_of_le hl ha (by omega) (by omega) (by omega)).1 hs.1,
        (isCut_deleteAt_iff_of_le hl ha (by omega) (by omega) (by omega)).1 hs.2⟩
  · by_contra h
    exact hno (j + 1) (by omega)
      ⟨(isCut_deleteAt_iff_of_ge hl ha (by omega) (by omega) (by omega)).1 hs.1,
        (isCut_deleteAt_iff_of_ge hl ha (by omega) (by omega) (by omega)).1 hs.2⟩

-- Deleting the first of a run of separating positions and inserting a fixed point anywhere in the
-- run gives back the permutation.
theorem insertFixed_deleteAt (hl : l.Perm (List.range N)) {s P y : ℕ} (hsP : s + P < N)
    (hrun : ∀ t, s ≤ t → t ≤ s + P → IsSep l t) (hy₁ : s ≤ y) (hy₂ : y ≤ s + P) :
    insertFixed y (deleteAt l s) = l := by
  have hlen := length_of_perm_range hl
  have hdl := length_deleteAt hl (show s < N by omega)
  have hfix : ∀ t (ht : t < l.length), s ≤ t → t ≤ s + P → l[t] = t := fun t ht h₁ h₂ =>
    getElem_eq_of_isSep hl (hrun t h₁ h₂) ht
  have hlo : ∀ t (ht : t < l.length), t < s → l[t] < s := fun t ht h =>
    getElem_lt_of_isCut (hrun s le_rfl (by omega)).1 ht h
  have hhi : ∀ t (ht : t < l.length), s + P < t → s + P + 1 ≤ l[t] := fun t ht h =>
    le_getElem_of_isCut hl (hrun (s + P) (by omega) le_rfl).2 (by omega) (by omega) ht
  have hss : l[s]'(by omega) = s := hfix s (by omega) le_rfl (by omega)
  have hy' : y ≤ ((deleteAt l s).map (lift y)).length := by simp [hdl]; omega
  unfold insertFixed
  refine List.ext_getElem (by rw [length_insertAt hy']; simp [hdl]; omega) fun i h₁ h₂ => ?_
  rw [getElem_insertAt hy']
  split_ifs with hiy hiy'
  · rw [List.getElem_map]
    by_cases his : i < s
    · rw [getElem_deleteAt_of_lt (by omega) his]
      have := hlo i (by omega) his
      simp only [hss, lift]
      split_ifs <;> omega
    · rw [getElem_deleteAt_of_ge (by omega) (by omega)]
      have h1 := hfix (i + 1) (by omega) (by omega) (by omega)
      have h2 := hfix i (by omega) (by omega) (by omega)
      simp only [hss, lift]
      split_ifs <;> omega
  · subst hiy'
    exact (hfix _ (by omega) hy₁ hy₂).symm
  · rw [List.getElem_map, getElem_deleteAt_of_ge (by omega) (by omega)]
    simp only [hss, lift, show i - 1 + 1 = i by omega]
    by_cases hiP : i ≤ s + P
    · have := hfix i (by omega) (by omega) hiP
      split_ifs <;> omega
    · have := hhi i (by omega) (by omega)
      split_ifs <;> omega

end Delete

/-! ### One-line notations as lists of natural numbers -/

-- The one-line notation of `σ`, as a list of natural numbers.
def vals {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ := (List.ofFn σ).map Fin.val

theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) fun i _ _ => by simp

theorem ofFn_perm_finRange {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (List.ofFn σ).Perm (List.finRange n) :=
  (List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 σ.injective) (List.nodup_finRange n)).2
    fun x => by simp [List.mem_ofFn, σ.surjective x]

theorem vals_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) : (vals σ).Perm (List.range n) := by
  rw [vals, ← map_val_finRange]
  exact (ofFn_perm_finRange σ).map _

@[simp] theorem length_vals {n : ℕ} (σ : Equiv.Perm (Fin n)) : (vals σ).length = n := by
  simp [vals]

theorem getElem_vals {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < (vals σ).length) :
    (vals σ)[i] = (σ ⟨i, by have := length_vals σ; omega⟩ : ℕ) := by
  simp [vals]

theorem widthObtainable_iff_reach_vals {K n k : ℕ} (σ : Equiv.Perm (Fin n)) :
    WidthObtainable K n k (List.ofFn σ) ↔ Reach (K : ℕ∞) k (List.range n) (vals σ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : List.ofFn σ = [] := by simp
    have h1 : vals σ = [] := by simp [vals]
    rw [WidthObtainable, h0, h1, List.finRange_zero, List.range_zero]
    exact iff_of_true (Reach.mono_steps (show Reach _ 0 [] [] from rfl) (Nat.zero_le k))
      (Reach.mono_steps (show Reach _ 0 [] [] from rfl) (Nat.zero_le k))
  constructor
  · intro h
    have := h.map Fin.val (Fin.val_injective.injOn)
    rwa [map_val_finRange] at this
  · intro h
    let g : ℕ → Fin n := fun v => if hv : v < n then ⟨v, hv⟩ else ⟨0, hn⟩
    have hg : ∀ x : Fin n, g x = x := fun x => by simp [g]
    have := h.map g (fun x hx y hy hxy => by
      have hx' := List.mem_range.1 hx
      have hy' := List.mem_range.1 hy
      simpa [g, hx', hy'] using congrArg Fin.val hxy)
    rw [← map_val_finRange, vals, List.map_map, List.map_map] at this
    exact (by simpa [Function.comp_def, hg] using this :
      Reach (K : ℕ∞) k (List.finRange n) (List.ofFn σ))

-- Deleting one entry of a permutation is a pattern of it.
theorem exists_hasPattern_vals_deleteAt {M : ℕ} (β : Equiv.Perm (Fin (M + 1)))
    (a : Fin (M + 1)) :
    ∃ β' : Equiv.Perm (Fin M), HasPattern β β' ∧ vals β' = deleteAt (vals β) a := by
  set b := β a
  let std : ℕ → ℕ := fun v => if (b : ℕ) < v then v - 1 else v
  have hne : ∀ t : Fin M, β (a.succAbove t) ≠ b := fun t h =>
    Fin.succAbove_ne a t (β.injective h)
  have hlt : ∀ t : Fin M, std (β (a.succAbove t)) < M := by
    intro t
    have h1 := (β (a.succAbove t)).isLt
    have h2 := b.isLt
    have h3 : (β (a.succAbove t) : ℕ) ≠ b := fun h => hne t (Fin.ext h)
    simp only [std]
    split_ifs <;> omega
  have hmono : ∀ u v : Fin (M + 1), u ≠ b → v ≠ b → (u < v ↔ std u < std v) := by
    intro u v hu hv
    have hu' : (u : ℕ) ≠ b := fun h => hu (Fin.ext h)
    have hv' : (v : ℕ) ≠ b := fun h => hv (Fin.ext h)
    rw [Fin.lt_def]
    simp only [std]
    split_ifs <;> omega
  let g : Fin M → Fin M := fun t => ⟨std (β (a.succAbove t)), hlt t⟩
  have hg : Function.Injective g := by
    intro t₁ t₂ h
    have h' : std (β (a.succAbove t₁)) = std (β (a.succAbove t₂)) := congrArg Fin.val h
    have e1 := (hmono _ _ (hne t₁) (hne t₂)).not.2 (by omega)
    have e2 := (hmono _ _ (hne t₂) (hne t₁)).not.2 (by omega)
    exact a.succAbove_right_injective (β.injective (le_antisymm (not_lt.1 e2) (not_lt.1 e1)))
  let β' : Equiv.Perm (Fin M) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg)
  refine ⟨β', ⟨a.succAbove, fun i j h => Fin.strictMono_succAbove a h, fun i j => ?_⟩, ?_⟩
  · rw [hmono _ _ (hne i) (hne j)]
    rfl
  · have hl := vals_perm β
    refine List.ext_getElem (by rw [length_vals, length_deleteAt hl a.isLt]; simp) fun t h₁ h₂ => ?_
    rw [getElem_vals]
    have hab : (vals β)[(a : ℕ)]'(by simpa using a.isLt) = b := by rw [getElem_vals]
    by_cases hta : t < a
    · rw [getElem_deleteAt_of_lt (by simpa using a.isLt) hta, hab, getElem_vals]
      have : a.succAbove ⟨t, by simpa using h₁⟩ = ⟨t, by omega⟩ :=
        Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using hta)
      simp [β', g, std, this]
    · rw [getElem_deleteAt_of_ge (by simpa using a.isLt) (by omega), hab, getElem_vals]
      have : a.succAbove ⟨t, by simpa using h₁⟩ = ⟨t + 1, by simp at h₁; omega⟩ :=
        Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)
      simp [β', g, std, this]

/-! ### The size of a minimal excluded permutation -/

-- A permutation that is not obtainable in at most `p` steps of width at most `K`, all of whose
-- patterns with fewer entries are, has at most `(K p) ^ 2 + 2 K p + 2` entries.
theorem le_of_minimal {K p N : ℕ} {β : Equiv.Perm (Fin N)}
    (hβ : ¬ ∃ k ≤ p, WidthObtainable K N k (List.ofFn β))
    (hmin : ∀ (j : ℕ) (π : Equiv.Perm (Fin j)), j < N → HasPattern β π →
      ∃ k ≤ p, WidthObtainable K j k (List.ofFn π)) :
    N ≤ (K * p) ^ 2 + 2 * (K * p) + 2 := by
  classical
  rcases N with _ | M
  · omega
  set P := K * p with hP
  set L := vals β with hLdef
  have hL : L.Perm (List.range (M + 1)) := vals_perm β
  have hlen : L.length = M + 1 := length_vals β
  -- every deletion is obtainable, by a scenario that touches at most `K p` positions
  have hdel : ∀ a < M + 1, ∃ U : Finset ℕ, U.card ≤ P ∧ ∃ k ≤ p,
      ReachWithin K U k (List.range M) (deleteAt L a) ∧ (deleteAt L a).Perm (List.range M) := by
    intro a ha
    obtain ⟨β', hpat, hv⟩ := exists_hasPattern_vals_deleteAt β ⟨a, ha⟩
    obtain ⟨k, hk, ho⟩ := hmin M β' (by omega) hpat
    obtain ⟨U, hU, hr⟩ := exists_reachWithin ((widthObtainable_iff_reach_vals β').1 ho)
    refine ⟨U, hU.trans ?_, k, hk, ?_, ?_⟩
    · rw [hP, mul_comm K p]
      exact Nat.mul_le_mul_right K hk
    · rw [← hv]
      exact hr
    · rw [← hv]
      exact vals_perm β'
  -- inserting a fixed point back would make `β` obtainable
  have hins : ∀ (a y k : ℕ) (U : Finset ℕ), k ≤ p →
      ReachWithin K U k (List.range M) (deleteAt L a) → y ∉ U → y ≤ M →
      insertFixed y (deleteAt L a) = L → False := by
    intro a y k U hk hr hyU hy he
    have := hr.reach_insertFixed hyU hy
    rw [he] at this
    exact hβ ⟨k, hk, (widthObtainable_iff_reach_vals β).2 this⟩
  by_cases hz : ∃ z < M + 1, IsSep L z
  · -- some position is separating
    obtain ⟨z, hzN, hzs⟩ := hz
    have hV : (nonSep L).card ≤ P := by
      obtain ⟨U, hU, k, -, hr, -⟩ := hdel z hzN
      exact (card_nonSep_le_of_isSep hL hzN hzs).trans
        ((Finset.card_le_card hr.nonSep_subset).trans hU)
    -- no `P + 1` consecutive separating positions
    have hrun : ∀ j, j < M + 1 → IsSep L j →
        ∃ t, j ≤ t ∧ t ≤ j + P ∧ (M + 1 ≤ t ∨ ¬ IsSep L t) := by
      intro j hj hjs
      by_contra hc
      push Not at hc
      have hall : ∀ t, j ≤ t → t ≤ j + P → IsSep L t := fun t h₁ h₂ => (hc t h₁ h₂).2
      have hjP : j + P < M + 1 := (hc (j + P) (by omega) le_rfl).1
      obtain ⟨U, hU, k, hk, hr, hperm⟩ := hdel j hj
      by_cases hex : ∃ y, j ≤ y ∧ y < j + P ∧ y ∉ U
      · obtain ⟨y, hy₁, hy₂, hyU⟩ := hex
        exact hins j y k U hk hr hyU (by omega) (insertFixed_deleteAt hL hjP hall hy₁ (by omega))
      · push Not at hex
        have hsub : Finset.Ico j (j + P) ⊆ U := fun y hy => by
          obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.1 hy
          exact hex y h₁ h₂
        have hUeq : U = Finset.Ico j (j + P) :=
          (Finset.eq_of_subset_of_card_le hsub (by simpa using hU)).symm
        have hjj : L[j]'(by omega) = j := getElem_eq_of_isSep hL hjs (by omega)
        have hid : deleteAt L j = List.range M := by
          refine eq_range_of_forall hperm fun i hi => ?_
          have hlen' : (deleteAt L j).length = M := by rw [length_deleteAt hL hj]; simp
          by_cases hiU : i ∈ U
          · rw [hUeq, Finset.mem_Ico] at hiU
            refine getElem_eq_of_isSep hperm ⟨?_, ?_⟩ hi
            · have := (isCut_deleteAt_iff_of_ge hL hj (c := i) (by omega) (by omega)
                (by omega)).2 (hall (i + 1) (by omega) (by omega)).1
              exact this
            · exact (isCut_deleteAt_iff_of_ge hL hj (c := i + 1) (by omega) (by omega)
                (by omega)).2 (hall (i + 1) (by omega) (by omega)).2
          · obtain ⟨_, hii, _⟩ := hr.untouched hiU (by omega)
            exact hii
        exact hins j j 0 ∅ (Nat.zero_le _) (by rw [hid]; rfl) (Finset.notMem_empty _) (by omega)
          (insertFixed_deleteAt hL hjP hall le_rfl (by omega))
    -- count the separating positions by the first position after them that is not separating
    set S := (Finset.range (M + 1)).filter fun j => IsSep L j
    have hsplit : (nonSep L).card + S.card = M + 1 := by
      rw [nonSep, hlen, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_range]
    have hex : ∀ j, ∃ t, j ≤ t ∧ (M + 1 ≤ t ∨ ¬ IsSep L t) :=
      fun j => ⟨max j (M + 1), le_max_left _ _, Or.inl (le_max_right _ _)⟩
    let f : ℕ → ℕ := fun j => Nat.find (hex j)
    have hf₁ : ∀ j, j ≤ f j ∧ (M + 1 ≤ f j ∨ ¬ IsSep L (f j)) := fun j => Nat.find_spec (hex j)
    have hfS : ∀ j ∈ S, f j ≤ j + P ∧ f j ≤ M + 1 ∧ j < f j := by
      intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨t, ht₁, ht₂, ht₃⟩ := hrun j hj.1 hj.2
      refine ⟨(Nat.find_min' (hex j) ⟨ht₁, ht₃⟩).trans ht₂,
        Nat.find_min' (hex j) ⟨by omega, Or.inl le_rfl⟩, lt_of_le_of_ne (hf₁ j).1 fun h => ?_⟩
      rcases (hf₁ j).2 with h' | h'
      · omega
      · exact h' (h ▸ hj.2)
    have himg : S.image f ⊆ insert (M + 1) (nonSep L) := by
      intro t ht
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨-, hfM, -⟩ := hfS j hj
      rcases (hf₁ j).2 with h' | h'
      · exact Finset.mem_insert.2 (Or.inl (by omega))
      · rcases Nat.lt_or_ge (f j) (M + 1) with h'' | h''
        · exact Finset.mem_insert_of_mem
            (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by rw [hlen]; exact h''), h'⟩)
        · exact Finset.mem_insert.2 (Or.inl (by omega))
    have hfib : ∀ t ∈ S.image f, (S.filter fun j => f j = t).card ≤ P := by
      intro t _
      refine (Finset.card_le_card (t := Finset.Ico (t - P) t) fun j hj => ?_).trans
        (by simp only [Nat.card_Ico]; omega)
      obtain ⟨hjS, hjt⟩ := Finset.mem_filter.1 hj
      obtain ⟨h₁, -, h₃⟩ := hfS j hjS
      exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
    have hS : S.card ≤ P * ((nonSep L).card + 1) := by
      refine (Finset.card_le_mul_card_image S P hfib).trans (Nat.mul_le_mul_left P ?_)
      exact (Finset.card_le_card himg).trans (Finset.card_insert_le _ _)
    have h1 : S.card ≤ P * (P + 1) := hS.trans (Nat.mul_le_mul_left P (by omega))
    have e : P * (P + 1) = P ^ 2 + P := by ring
    have hsq : (K * p) ^ 2 = P ^ 2 := rfl
    linarith
  · -- no position is separating: delete the middle entry
    push Not at hz
    set a := M / 2
    have ha : a < M + 1 := by omega
    obtain ⟨U, hU, k, -, hr, hperm⟩ := hdel a ha
    set L' := deleteAt L a
    have hlen' : L'.length = M := by rw [length_deleteAt hL ha]; simp
    have hV : (nonSep L').card ≤ P := (Finset.card_le_card hr.nonSep_subset).trans hU
    have hb : L[a]'(by omega) ≤ M :=
      Nat.lt_succ_iff.1 (lt_of_mem_perm_range hL (List.getElem_mem _))
    set T := (Finset.range M).filter fun j => IsSep L' j
    have hsplit : (nonSep L').card + T.card = M := by
      rw [nonSep, hlen', add_comm, Finset.card_filter_add_card_filter_not, Finset.card_range]
    have hT : T.card ≤ max a (L[a]'(by omega)) - min a (L[a]'(by omega)) := by
      refine (Finset.card_le_card (t := Finset.Ico (min a (L[a]'(by omega)))
        (max a (L[a]'(by omega)))) fun j hj => ?_).trans (by simp)
      obtain ⟨hjM, hjs⟩ := Finset.mem_filter.1 hj
      obtain ⟨h₁, h₂⟩ := isSep_deleteAt_mem hL hz ha (by simp at hjM; omega) hjs
      exact Finset.mem_Ico.2 ⟨h₁, h₂⟩
    have : max a (L[a]'(by omega)) - min a (L[a]'(by omega)) ≤ M - a := by
      rcases le_total a (L[a]'(by omega)) with h | h
      · rw [max_eq_right h, min_eq_left h]; omega
      · rw [max_eq_left h, min_eq_right h]; omega
    have h1 : M + 1 ≤ 2 * P + 2 := by omega
    have hsq : 0 ≤ P ^ 2 := Nat.zero_le _
    linarith

end Excluded

end Domains.Biology.ComputationalBiology.BoundedWidthDuplicationRandomLoss
