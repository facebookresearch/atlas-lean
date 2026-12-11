/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
import Mathlib.Order.Interval.Finset.Nat

/-!
# Robinson–Foulds distances of path rearrangements

Contract each hanging subtree to a block. Read the blocks along the original path as
`Cₘ, …, C₁, B₁, …, Bₙ`. After cutting between `C₁` and `B₁` and reconnecting at the
far ends, the same cyclic list starts at `B₁`. For SPR the first block is the entire
pruned subtree. A path edge cuts this cyclic list at two gaps: the starting gap and
one further gap. An edge strictly inside a hanging subtree never separates two whole
blocks on both sides. We work with actual trees and their clusters, not a count of
edges supplied as a parameter.
-/

@[expose] public section

namespace Biology.Phylogenetics.PathRearrangement

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open scoped symmDiff

variable {X : Type} [Fintype X] [DecidableEq X] {N : ℕ}

private def band (p : X → Fin N) (l u : ℕ) : Finset X :=
  Finset.univ.filter fun x => l ≤ (p x).val ∧ (p x).val < u

private def cut (p : X → Fin N) (s j : ℕ) : Finset X := band p (min s j) (max s j)

private def block (p : X → Fin N) (i : Fin N) : Finset X :=
  Finset.univ.filter fun x => p x = i

private def Pendant (p : X → Fin N) (C : Finset X) : Prop :=
  ∃ i, (∀ x ∈ C, p x = i) ∨ (∀ x ∉ C, p x = i)

/-- **End reconnection of a path of hanging subtrees, in split coordinates.**
Let `T,U` be unrooted binary trees with the same finite set of taxa.
Let `p` assign each taxon a block number in `0,…,N−1`, and let `s` be a gap index.
The relation holds exactly under the following conditions:
* `p` is surjective: every hanging subtree has a taxon.
* There is an outgroup taxon `a` from which `T` displays every individual block except the last.
* From the same `a`, `T` displays every nonempty proper prefix of the original block order.
* From `a`, `U` retains every cluster of `T` contained in a block or with complement in a block.
* For every `j < N` other than `s`, `U` displays from `a` the blocks with indices in the
  half-open interval `[min(s,j), max(s,j))`.

For `0 < s < N`, the last condition reads the cyclic order starting at `s` instead of zero.
For `s = 1` one block is pruned and regrafted; for `2 ≤ s` and `2 ≤ N−s` the two components
are reconnected at their opposite ends. No changed-split count is part of the definition.

Sources: O. Chernomor, B. Q. Minh and A. von Haeseler, *Consequences of common topological
rearrangements for partition trees in phylogenomic inference*, J. Comput. Biol. 22 (2015),
§2.2, Figs. 1–3, https://doi.org/10.1089/cmb.2015.0146. -/
def IsEndReconnection (T U : UnrootedBinaryTree X) (p : X → Fin N) (s : ℕ) : Prop :=
  Function.Surjective p ∧ ∃ a : X,
    (∀ i : Fin N, i.val + 1 < N → (Finset.univ.filter fun x => p x = i) ∈ clusterSet T a) ∧
    (∀ j, 0 < j → j < N → (Finset.univ.filter fun x => (p x).val < j) ∈ clusterSet T a) ∧
    (∀ C ∈ clusterSet T a, (∃ i, (∀ x ∈ C, p x = i) ∨ (∀ x ∉ C, p x = i)) →
      C ∈ clusterSet U a) ∧
    ∀ j, j < N → j ≠ s → (Finset.univ.filter fun x =>
      min s j ≤ (p x).val ∧ (p x).val < max s j) ∈ clusterSet U a

omit [DecidableEq X] in
private theorem mem_band {p : X → Fin N} {l u : ℕ} {x : X} :
    x ∈ band p l u ↔ l ≤ (p x).val ∧ (p x).val < u := by simp [band]

omit [Fintype X] [DecidableEq X] in
private theorem representative {p : X → Fin N} (hp : Function.Surjective p) {i : ℕ}
    (hi : i < N) : ∃ x, (p x).val = i := by
  obtain ⟨x, hx⟩ := hp ⟨i, hi⟩
  exact ⟨x, congrArg Fin.val hx⟩

-- A cluster meeting several blocks on both sides must be one of the spine edges.
private theorem old_prefix {p : X → Fin N} {T : UnrootedBinaryTree X} {a : X}
    (hb : ∀ i : Fin N, i.val + 1 < N → block p i ∈ clusterSet T a)
    (hf : ∀ j, 0 < j → j < N → band p 0 j ∈ clusterSet T a)
    {C : Finset X} (hC : C ∈ clusterSet T a) (hn : ¬ Pendant p C) :
    ∃ j ∈ Finset.Icc 2 (N - 2), C = band p 0 j := by
  have H := isBinaryHierarchy_clusterSet T a
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image C (fun t => (p t).val) (H.2.1 C hC).1
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ C, p y ≠ p x := by
    by_contra! h
    exact hn ⟨p x, Or.inl h⟩
  have hylt : (p y).val < (p x).val := lt_of_le_of_ne (hmax y hy) (fun e => hy' (Fin.ext e))
  have pref := hf (p x).val (by omega) (p x).isLt
  have hsub : band p 0 (p x).val ⊆ C := by
    rcases H.2.2.2.1 C hC _ pref with h | h | h
    · exact absurd (mem_band.mp (h hx)).2 (lt_irrefl _)
    · exact h
    · exact (Finset.disjoint_left.mp h hy (mem_band.mpr ⟨Nat.zero_le _, hylt⟩)).elim
  have hroom : (p x).val + 1 < N := by
    by_contra! h
    apply hn
    refine ⟨p x, Or.inr fun z hz => Fin.ext ?_⟩
    have hnlt : ¬ (p z).val < (p x).val := fun hlt => hz (hsub (mem_band.mpr ⟨Nat.zero_le _, hlt⟩))
    have := (p z).isLt
    omega
  have hxB : x ∈ block p (p x) := by simp [block]
  have hbsub : block p (p x) ⊆ C := by
    rcases H.2.2.2.1 C hC _ (hb (p x) hroom) with h | h | h
    · exact (hy' (by simpa [block] using h hy)).elim
    · exact h
    · exact (Finset.disjoint_left.mp h hx hxB).elim
  have he : C = band p 0 ((p x).val + 1) := by
    ext z
    rw [mem_band]
    constructor
    · exact fun hz => ⟨Nat.zero_le _, Nat.lt_succ_of_le (hmax z hz)⟩
    · rintro ⟨-, hz⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hz) with h | h
      · exact hsub (mem_band.mpr ⟨Nat.zero_le _, h⟩)
      · exact hbsub (by simpa [block] using (Fin.ext h : p z = p x))
  refine ⟨(p x).val + 1, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, he⟩
  by_contra! h
  apply hn
  refine ⟨⟨N - 1, by omega⟩, Or.inr fun z hz => Fin.ext ?_⟩
  have hz' : ¬ (p z).val < (p x).val + 1 := fun hlt => hz (he ▸ mem_band.mpr ⟨Nat.zero_le _, hlt⟩)
  have := (p z).isLt
  change (p z).val = N - 1
  omega

omit [DecidableEq X] in
private theorem endpoints {p : X → Fin N} (hp : Function.Surjective p)
    {l u l' u' : ℕ} (h : l < u) (hu : u ≤ N) (hs : band p l u ⊆ band p l' u') :
    l' ≤ l ∧ u ≤ u' := by
  obtain ⟨x, hx⟩ := representative hp (show l < N by omega)
  obtain ⟨y, hy⟩ := representative hp (show u - 1 < N by omega)
  have hx' : x ∈ band p l u := mem_band.mpr ⟨by omega, by omega⟩
  have hy' : y ∈ band p l u := mem_band.mpr ⟨by omega, by omega⟩
  have h₁ := (mem_band.mp (hs hx')).1
  have h₂ := (mem_band.mp (hs hy')).2
  omega

-- The intervals not incident to gap zero have two distinct blocks on either side.
omit [DecidableEq X] in
private theorem not_pendant {p : X → Fin N} (hp : Function.Surjective p)
    {l u : ℕ} (hl : 0 < l) (hw : l + 1 < u) (hu : u < N) : ¬ Pendant p (band p l u) := by
  obtain ⟨x, hx⟩ := representative hp (show l < N by omega)
  obtain ⟨y, hy⟩ := representative hp (show l + 1 < N by omega)
  obtain ⟨z, hz⟩ := representative hp (show 0 < N by omega)
  obtain ⟨w, hw'⟩ := representative hp hu
  rintro ⟨i, h | h⟩
  · have h₁ := congrArg Fin.val (h x (mem_band.mpr ⟨by omega, by omega⟩))
    have h₂ := congrArg Fin.val (h y (mem_band.mpr ⟨by omega, by omega⟩))
    omega
  · have h₁ := congrArg Fin.val (h z (fun hm => by have := (mem_band.mp hm).1; omega))
    have h₂ := congrArg Fin.val (h w (fun hm => by have := (mem_band.mp hm).2; omega))
    omega

private theorem count {p : X → Fin N} {s : ℕ} (hs : 0 < s) (hN : s + 2 < N)
    {T U : UnrootedBinaryTree X} (move : IsEndReconnection T U p s) (r : X) :
    rfDist r T U = 2 * ((s - 2) + (N - s - 2)) := by
  obtain ⟨hp, a, hb, hpre, hkeep, hnew⟩ := move
  have hf : ∀ j, 0 < j → j < N → band p 0 j ∈ clusterSet T a := by
    simpa [band] using hpre
  let A := clusterSet T a
  let B := clusterSet U a
  let old := (Finset.Icc 2 (N - 2)).erase s
  let left := Finset.Ico 1 (s - 1)
  let right := Finset.Ico (s + 2) N
  let fresh := left ∪ right
  have upper : (A \ B).card ≤ old.card := by
    apply le_trans (Finset.card_le_card (t := old.image (band p 0)) ?_) Finset.card_image_le
    intro C hC
    obtain ⟨hA, hB⟩ := Finset.mem_sdiff.mp hC
    obtain ⟨j, hj, rfl⟩ := old_prefix (T := T) (a := a) (p := p) hb hf hA
      (fun hc => hB (hkeep C hA hc))
    refine Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨?_, hj⟩, rfl⟩
    rintro rfl
    exact hB (by simpa [band] using hnew 0 (by omega) (by omega))
  have bounds {j : ℕ} (hj : j ∈ fresh) :
      0 < min s j ∧ min s j + 1 < max s j ∧ max s j < N := by
    change j ∈ Finset.Ico 1 (s - 1) ∪ Finset.Ico (s + 2) N at hj
    simp only [Finset.mem_union, Finset.mem_Ico] at hj
    omega
  have inj : Set.InjOn (cut p s) (↑fresh : Set ℕ) := by
    intro i hi j hj he
    obtain ⟨-, hiw, hin⟩ := bounds hi
    obtain ⟨-, hjw, hjn⟩ := bounds hj
    have h₁ := endpoints hp (Nat.lt_of_succ_lt hiw) hin.le (show band p (min s i) (max s i) ⊆
      band p (min s j) (max s j) from he.le)
    have h₂ := endpoints hp (Nat.lt_of_succ_lt hjw) hjn.le (show band p (min s j) (max s j) ⊆
      band p (min s i) (max s i) from he.ge)
    omega
  have lower : fresh.card ≤ (B \ A).card := by
    rw [← Finset.card_image_of_injOn inj]
    apply Finset.card_le_card
    intro C hC
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨hl, hw, hu⟩ := bounds hj
    refine Finset.mem_sdiff.mpr ⟨hnew j (by omega) (by omega), fun hA => ?_⟩
    obtain ⟨k, hk, he⟩ := old_prefix (T := T) (a := a) (p := p) hb hf hA (not_pendant hp hl hw hu)
    have hk' := Finset.mem_Icc.mp hk
    obtain ⟨x, hx⟩ := representative hp (show 0 < N by omega)
    have hm : x ∈ cut p s j := he ▸ mem_band.mpr ⟨Nat.zero_le _, by omega⟩
    have := (mem_band.mp hm).1
    omega
  have cFresh : fresh.card = (s - 2) + (N - s - 2) := by
    have hd : Disjoint left right := Finset.disjoint_left.mpr fun j hj hk => by
      have := (Finset.mem_Ico.mp hj).2
      have := (Finset.mem_Ico.mp hk).1
      omega
    simp only [fresh, Finset.card_union_of_disjoint hd, left, right, Nat.card_Ico]
    omega
  have cOld : old.card = (s - 2) + (N - s - 2) := by
    by_cases h : 2 ≤ s
    · have hm : s ∈ Finset.Icc 2 (N - 2) := Finset.mem_Icc.mpr ⟨h, by omega⟩
      simp only [old, Finset.card_erase_of_mem hm, Nat.card_Icc]
      omega
    · have hm : s ∉ Finset.Icc 2 (N - 2) := fun h' => h (Finset.mem_Icc.mp h').1
      simp only [old, Finset.erase_eq_of_notMem hm, Nat.card_Icc]
      omega
  have hT := IsBinaryHierarchy.card_add_one (isBinaryHierarchy_clusterSet T a)
  have hU := IsBinaryHierarchy.card_add_one (isBinaryHierarchy_clusterSet U a)
  have eqCard : A.card = B.card := by dsimp [A, B]; omega
  have e₁ := Finset.card_sdiff_add_card_inter A B
  have e₂ := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at e₂
  have hd : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr fun _ h k =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp k).1
  rw [rfDist_eq_rfDist r a, rfDist]
  change ((A \ B) ∪ (B \ A)).card = _
  rw [Finset.card_union_of_disjoint hd]
  omega

/-- **RF distance of a tree bisection and reconnection.**
Let `T,U` be unrooted binary trees on the same finite taxon set, and let `a` be any taxon.
Assume `m ≥ 2`.
Assume `n > 2`.
Assume `p` presents an end reconnection at gap `m`: the nonempty hanging subtrees in `T`
are ordered `Cₘ,…,C₁,B₁,…,Bₙ`, and `U` reconnects at `Cₘ` and `Bₙ` while retaining the
hanging subtrees, in the split sense of `IsEndReconnection`.
Then the RF distance is `2(n+m−4)`; the source orders `m ≤ n` without loss of generality.

Sources: O. Chernomor, B. Q. Minh and A. von Haeseler, J. Comput. Biol. 22 (2015),
§2.2, Fig. 3, https://doi.org/10.1089/cmb.2015.0146. -/
theorem rfDist_tbr {n m : ℕ} (hm : 2 ≤ m) (hn : 2 < n)
    {T U : UnrootedBinaryTree X} {p : X → Fin (m + n)} (move : IsEndReconnection T U p m)
    (a : X) : rfDist a T U = 2 * (n + m - 4) := by
  rw [count (by omega) (by omega) move]
  omega

/-- **RF distance of a subtree prune and regraft.**
Let `T,U` be unrooted binary trees on the same finite taxon set, and let `a` be any taxon.
Assume `n ≥ 3`.
Assume `p` presents an end reconnection at gap one: `A,B₁,…,Bₙ` are the nonempty hanging
subtrees in order in `T`, and `U` prunes `A` from the first end and regrafts it beside `Bₙ`,
preserving the hanging subtrees in the split sense of `IsEndReconnection`.
Then the RF distance is `2(n−2)`, including when `A` is a single leaf.

Sources: O. Chernomor, B. Q. Minh and A. von Haeseler, J. Comput. Biol. 22 (2015),
§2.2, Fig. 2, https://doi.org/10.1089/cmb.2015.0146. -/
theorem rfDist_spr {n : ℕ} (hn : 3 ≤ n) {T U : UnrootedBinaryTree X}
    {p : X → Fin (1 + n)} (move : IsEndReconnection T U p 1) (a : X) :
    rfDist a T U = 2 * (n - 2) := by
  rw [count (by decide) (by omega) move]
  omega

/-- **RF distance of a nearest-neighbour interchange.**
Let `T,U` be unrooted binary trees on the same finite taxon set, and let `a` be any taxon.
Assume `p` presents an end reconnection at gap one of four nonempty subtrees `A,B,C,D`:
`T` displays `AB|CD`, and `U` regrafts to display `AD|BC`, preserving all four subtrees
as in `IsEndReconnection`. Interchanging `C,D` gives the other NNI.
Then the RF distance is two.

Sources: O. Chernomor, B. Q. Minh and A. von Haeseler, J. Comput. Biol. 22 (2015),
§2.2, Fig. 1, https://doi.org/10.1089/cmb.2015.0146. -/
theorem rfDist_nni {T U : UnrootedBinaryTree X} {p : X → Fin 4}
    (move : IsEndReconnection T U p 1) (a : X) : rfDist a T U = 2 :=
  rfDist_spr (n := 3) (by decide) move a

end Biology.Phylogenetics.PathRearrangement
