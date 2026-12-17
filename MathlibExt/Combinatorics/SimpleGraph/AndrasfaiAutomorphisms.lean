/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Andrasfai
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Algebra.Order.Group.End
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Symmetries of the Andrásfai graphs

The ordered pairs of vertices whose neighborhoods differ by just one deletion recover the
step-three cycle on the residue classes. Automorphisms therefore preserve its two local
neighbors. Two consecutive values determine the entire permutation because three is invertible
modulo the order. Translations and reflections realize all these possibilities.
-/

namespace MetaMathlibExt

namespace AndrasfaiSymmetry

private abbrev order (k : ℕ) := 3 * (k + 1) + 2
private abbrev Z (k : ℕ) := ZMod (order k)
private abbrev G (k : ℕ) := andrasfaiGraph (k + 1)
private abbrev Aut (k : ℕ) := G k ≃g G k

variable {k : ℕ}

private lemma neg_residue (x : Z k) : (-x).val % 3 = 1 ↔ x.val % 3 = 1 := by
  rw [ZMod.neg_val]
  by_cases hx : x = 0
  · simp [hx]
  · simp only [ite_eq_right hx]
    have := x.val_lt
    change x.val < 3 * (k + 1) + 2 at this
    change (3 * (k + 1) + 2 - x.val) % 3 = 1 ↔ _
    omega

private lemma adj_diff (x y : Z k) : (G k).Adj x y ↔ (y - x).val % 3 = 1 := by
  change (SimpleGraph.addCayley (↑(andrasfaiConnectionSet (k + 1)) : Set (Z k))).Adj x y ↔ _
  rw [SimpleGraph.addCayley_adj]
  simp only [andrasfaiConnectionSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    ← sub_eq_neg_add]
  rw [show x - y = -(y - x) by abel, neg_residue, or_self, and_iff_right_iff_imp]
  rintro h rfl
  simp at h

private lemma adj_nat (x y : Z k) : (G k).Adj x y ↔
    (y.val - x.val) % 3 = 1 ∨ (x.val - y.val) % 3 = 1 := by
  rcases le_total x.val y.val with h | h
  · rw [adj_diff, ZMod.val_sub h, Nat.sub_eq_zero_of_le h]; simp
  · rw [SimpleGraph.adj_comm, adj_diff, ZMod.val_sub h, Nat.sub_eq_zero_of_le h]; simp

private def shift (a : Z k) : Aut k where
  toEquiv := Equiv.addLeft a
  map_rel_iff' := SimpleGraph.addCayley_adj_add_iff_right

private def reflect (a : Z k) : Aut k where
  toEquiv := Equiv.subLeft (-a)
  map_rel_iff' := by
    intro x y
    change (G k).Adj (-a - x) (-a - y) ↔ (G k).Adj x y
    rw [adj_diff, adj_diff, show -a - y - (-a - x) = -(y - x) by abel, neg_residue]

private def Lost (x y : Z k) : Prop := ∃! w, (G k).Adj x w ∧ ¬(G k).Adj y w

private lemma map_lost (f : Aut k) {x y : Z k} (h : Lost x y) : Lost (f x) (f y) := by
  unfold Lost at h ⊢
  refine (f.toEquiv.existsUnique_congr ?_).mp h
  intro w
  exact and_congr f.map_adj_iff.symm (not_congr f.map_adj_iff.symm)

private lemma small_val (m : ℕ) (hm : m ≤ 4) : (m : Z k).val = m :=
  ZMod.val_natCast_of_lt (show m < order k by unfold order; omega)

private lemma lost_three : Lost (0 : Z k) 3 := by
  have h1 := small_val (k := k) 1 (by decide)
  have h3 := small_val (k := k) 3 (by decide)
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at h1 h3
  refine ⟨1, ?_, ?_⟩
  · simp [adj_nat, h1, h3]
  · intro w ⟨hw, hn⟩
    simp only [adj_nat, ZMod.val_zero, h3, Nat.sub_zero, Nat.zero_sub] at hw hn
    apply ZMod.val_injective (order k)
    rw [h1]; omega

private lemma only_three {d : Z k} (h : Lost 0 d) (hr : d.val % 3 ≠ 2) : d = 3 := by
  have h1 := small_val (k := k) 1 (by decide)
  have h3 := small_val (k := k) 3 (by decide)
  have h4 := small_val (k := k) 4 (by decide)
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at h1 h3 h4
  obtain ⟨w, ⟨hw, hn⟩, hu⟩ := h
  have hd : d ≠ 0 := fun e => hn (e ▸ hw)
  have hpos := ZMod.val_pos.mpr hd
  apply ZMod.val_injective (order k)
  rw [h3]
  by_contra hne
  have he (i : Z k) (hi : i.val = 1 ∨ i.val = 4) : i = w := by
    apply hu
    simp only [adj_nat, ZMod.val_zero, Nat.sub_zero, Nat.zero_sub]
    rcases hi with hi | hi <;> rw [hi] <;> omega
  have eq := (he 1 (Or.inl h1)).trans (he 4 (Or.inr h4)).symm
  have := congrArg ZMod.val eq
  omega

private lemma step_from_zero {d : Z k} (h : Lost 0 d) : d = 3 ∨ d = -3 := by
  by_cases hr : d.val % 3 = 2
  · have h' := map_lost (reflect (0 : Z k)) h
    change Lost (-0 - 0) (-0 - d) at h'
    simp only [neg_zero, sub_zero, zero_sub] at h'
    have hn : d ≠ 0 := by rintro rfl; simp at hr
    have hd := d.val_lt
    change d.val < 3 * (k + 1) + 2 at hd
    have en : (-d).val % 3 ≠ 2 := by
      rw [ZMod.neg_val, ite_eq_right hn]; change (3 * (k + 1) + 2 - d.val) % 3 ≠ 2; omega
    exact Or.inr (neg_eq_iff_eq_neg.mp (only_three h' en))
  · exact Or.inl (only_three h hr)

private lemma preserves_step (f : Aut k) (x : Z k) :
    f (x + 3) = f x + 3 ∨ f (x + 3) = f x - 3 := by
  have h := map_lost (shift x) (lost_three (k := k))
  change Lost (x + 0) (x + 3) at h
  rw [add_zero] at h
  have h' := map_lost (shift (-f x)) (map_lost f h)
  change Lost (-f x + f x) (-f x + f (x + 3)) at h'
  rw [neg_add_cancel] at h'
  rcases step_from_zero h' with hs | hs
  · left; linear_combination hs
  · right; linear_combination hs

private lemma inv_three (k : ℕ) : (3 : Z k) * ((k : Z k) + 2) = 1 := by
  have h : ((3 * (k + 1) + 2 : ℕ) : Z k) = 0 := ZMod.natCast_self _
  push_cast at h
  linear_combination h

private lemma six_ne (k : ℕ) : (6 : Z k) ≠ 0 := by
  cases k with
  | zero => decide
  | succ k =>
    have hv : (6 : Z (k + 1)).val = 6 := ZMod.val_natCast_of_lt (a := 6) (by unfold order; omega)
    intro h; rw [h, ZMod.val_zero] at hv; contradiction

-- The two allowed directions cannot cancel on successive steps: that would identify
-- distinct vertices at displacement six. Thus the images have zero second difference.
private lemma recurrence (f : Aut k) (x : Z k) : f (x + 3 + 3) + f x = 2 * f (x + 3) := by
  have hn : x + 3 + 3 ≠ x := by
    intro h; apply six_ne k; linear_combination h
  rcases preserves_step f x with h | h <;> rcases preserves_step f (x + 3) with h' | h'
  · linear_combination h' - h
  · exact (hn (f.injective (by rw [h', h]; ring))).elim
  · exact (hn (f.injective (by rw [h', h]; ring))).elim
  · linear_combination h' - h

private lemma determined {f g : Aut k} (h₀ : f 0 = g 0) (h₃ : f 3 = g 3) : f = g := by
  let seq (m : ℕ) : Z k := (m : Z k) * 3
  have step (m : ℕ) : seq (m + 1) = seq m + 3 := by simp [seq, add_mul]
  have eq (m : ℕ) : f (seq m) = g (seq m) := by
    induction m using Nat.twoStepInduction with
    | zero => simpa [seq] using h₀
    | one => simpa [seq] using h₃
    | more m hi hj =>
      have hf := recurrence f (seq m)
      have hg := recurrence g (seq m)
      rw [← step, ← step] at hf hg
      linear_combination hf - hg - hi + 2 * hj
  apply RelIso.ext
  intro x
  let y : Z k := x * ((k : Z k) + 2)
  have hx : seq y.val = x := by
    change (y.val : Z k) * 3 = x
    rw [ZMod.natCast_zmod_val]
    change x * ((k : Z k) + 2) * 3 = x
    rw [mul_assoc, mul_comm _ 3, inv_three, mul_one]
  exact hx ▸ eq y.val

private def action (k : ℕ) : DihedralGroup (order k) →* Aut k :=
  MonoidHom.mk' (fun | .r i => shift i | .sr i => reflect i) (by
    rintro (i | i) (j | j) <;> apply RelIso.ext <;> intro x
    · change (i + j) + x = i + (j + x); ring
    · change -(j - i) - x = i + (-j - x); ring
    · change -(i + j) - x = -i - (j + x); ring
    · change (j - i) + x = -i - (-j - x); ring)

private lemma distinguish (i j : Z k) : shift i ≠ reflect j := by
  intro h
  have h₀ := congrArg (fun f : Aut k => f 0) h
  have h₃ := congrArg (fun f : Aut k => f 3) h
  change i + 0 = -j - 0 at h₀
  change i + 3 = -j - 3 at h₃
  apply six_ne k
  linear_combination h₃ - h₀

private lemma faithful : Function.Injective (action k) := by
  rintro (i | i) (j | j) h
  · have e := congrArg (fun f : Aut k => f 0) h
    change i + 0 = j + 0 at e
    exact congrArg DihedralGroup.r (by simpa using e)
  · exact (distinguish i j h).elim
  · exact (distinguish j i h.symm).elim
  · have e := congrArg (fun f : Aut k => f 0) h
    change -i - 0 = -j - 0 at e
    exact congrArg DihedralGroup.sr (by simpa using e)

private lemma onto (f : Aut k) : ∃ d, action k d = f := by
  rcases preserves_step f 0 with h | h <;> rw [zero_add] at h
  · refine ⟨.r (f 0), determined ?_ ?_⟩
    · change f 0 + 0 = f 0; simp
    · exact h.symm
  · refine ⟨.sr (-f 0), determined ?_ ?_⟩
    · change - -f 0 - 0 = f 0; simp
    · change - -f 0 - 3 = f 3; simpa using h.symm

end AndrasfaiSymmetry

open AndrasfaiSymmetry

/-- **Automorphisms in the cyclic labels of an Andrásfai graph.** If $k\ge1$, every symmetry $f$
of the $(3k+2)$-vertex Andrásfai graph either sends every $x$ to $f(0)+x$ or sends every $x$ to
$f(0)-x$, with all labels read modulo $3k+2$.

Source: S. M. Mirafzal, *The automorphism group of the Andrásfai graph*,
[proof of Theorem 3.1, p. 62](https://www.dmlett.com/archive/v10/DML22_v10_pp60-63.pdf#page=3),
identifies the stabilizer of zero and the translations in the graph of degree $k+1$. -/
public theorem andrasfaiGraph_aut_apply {k : ℕ} (hk : 1 ≤ k)
    (f : andrasfaiGraph k ≃g andrasfaiGraph k) :
    (∀ x, f x = f 0 + x) ∨ (∀ x, f x = f 0 - x) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  obtain ⟨i | i, rfl⟩ := onto f
  · left; intro x; change i + x = (i + 0) + x; simp
  · right; intro x; change -i - x = (-i - 0) - x; simp

/-- **The automorphism group of an Andrásfai graph.** For $k\ge1$, the automorphism group of
the Andrásfai graph on $3k+2$ vertices is isomorphic to the dihedral group of order $2(3k+2)$.

Source: S. M. Mirafzal, *The automorphism group of the Andrásfai graph*,
[Theorem 3.1, p. 62](https://www.dmlett.com/archive/v10/DML22_v10_pp60-63.pdf#page=3).
The paper indexes the graph by its degree $k+1$. -/
public theorem andrasfaiGraph_aut_dihedral {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (((andrasfaiGraph k) ≃g (andrasfaiGraph k)) ≃* DihedralGroup (3 * k + 2)) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  exact ⟨(MulEquiv.ofBijective (action l) ⟨faithful, onto⟩).symm⟩

end MetaMathlibExt
