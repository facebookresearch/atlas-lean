/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic.Ring

/-!
# One weighted median for an interval of demand sites

Split a sorted list at the first site reaching half its total demand. This is an original
site even with coincident coordinates, even total weight or zero total weight. Moving the
center to the right incurs the full displacement on the left half and can save at most that
displacement on each unit on the right; moving left gives the symmetric argument.
-/

public section

namespace Cslib.Algorithms.Lean.LineKMedian

variable {V : Type*} (p : V → ℤ) (w : V → ℕ)

/-- **One-dimensional service cost.** A client pays its nonnegative demand weight
times the absolute distance from its coordinate to the center coordinate.

Source: Grønlund et al., [§4.2, p. 10](https://arxiv.org/pdf/1701.07204v4#page=10), for the
absolute-distance objective; integer demand weights are included here. -/
@[expose] def price (x j : V) := w x * (p x - p j).natAbs

/-- **Cost of serving a block at a coordinate.** Sum weighted absolute distances
with multiplicity, even if multiple sites have the same coordinate.

Source: Grønlund et al., [§4.2](https://arxiv.org/pdf/1701.07204v4#page=10), use interval
costs for unit demand. Here a site may contribute any nonnegative integer demand. -/
@[expose] def loss (xs : List V) (z : ℤ) := (xs.map (fun x => w x * (p x - z).natAbs)).sum

private def mass (xs : List V) := (xs.map w).sum
private def split? (q : ℕ) : List V → Option (List V × V × List V)
  | [] => none
  | x::xs => if q ≤ w x then some ([],x,xs) else
      (split? (q-w x) xs).map fun (l,m,r) => (x::l,m,r)

private lemma split_spec {xs : List V} (non : xs ≠ []) (q : ℕ) (bound : q ≤ mass w xs) :
    ∃ l m r, split? w q xs = some (l,m,r) ∧ xs = l ++ m::r ∧
      mass w l ≤ q-1 ∧ q ≤ mass w l + w m := by
  induction xs generalizing q with
  | nil => contradiction
  | cons x xs ih =>
    by_cases low : q ≤ w x
    · exact ⟨[],x,xs,by simp [split?,low],rfl,Nat.zero_le _,by simpa [mass] using low⟩
    · change q ≤ w x + mass w xs at bound
      have non' : xs ≠ [] := by rintro rfl; change q ≤ w x + 0 at bound; omega
      obtain ⟨l,m,r,h,eq,small,large⟩ := ih non' (q-w x) (by omega)
      refine ⟨x::l,m,r,by simp [split?,low,h],by rw [eq]; rfl,?_,?_⟩ <;>
        simp only [mass,List.map_cons,List.sum_cons] at * <;> omega

private lemma triangle (u z v : ℤ) : (u-v).natAbs ≤ (u-z).natAbs + (z-v).natAbs := by
  simpa only [sub_add_sub_cancel] using Int.natAbs_add_le (u-z) (z-v)

private lemma move_bound (xs : List V) (z v : ℤ) :
    loss p w xs v ≤ loss p w xs z + mass w xs * (z-v).natAbs := by
  induction xs with
  | nil => simp [loss,mass]
  | cons x xs ih =>
    have h := Nat.mul_le_mul_left (w x) (triangle (p x) z v); rw [Nat.mul_add] at h
    change w x * _ + loss p w xs v ≤ w x * _ + loss p w xs z + (w x + mass w xs) * _
    rw [Nat.add_mul]; omega

private lemma move_exact (xs : List V) (m z : ℤ)
    (between : ∀ x ∈ xs, (p x ≤ m ∧ m ≤ z) ∨ (z ≤ m ∧ m ≤ p x)) :
    loss p w xs z = loss p w xs m + mass w xs * (z-m).natAbs := by
  induction xs with
  | nil => simp [loss,mass]
  | cons x xs ih =>
    have h : (p x-z).natAbs = (p x-m).natAbs + (z-m).natAbs := by
      apply Int.ofNat_inj.mp
      rw [Nat.cast_add,Int.natCast_natAbs,Int.natCast_natAbs,Int.natCast_natAbs]
      rcases between x (.head _) with ⟨a,b⟩ | ⟨a,b⟩
      · rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega),abs_of_nonneg (by omega)]; omega
      · rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega),abs_of_nonpos (by omega)]; omega
    change w x * _ + loss p w xs z = w x * _ + loss p w xs m + (w x + mass w xs) * _
    rw [h,ih (fun y m => between y (.tail _ m)),Nat.mul_add,Nat.add_mul]; omega

/-- **Original weighted median index of a sorted block.** Return the first site where
the accumulated demand reaches half the total, rounded up. An all-zero nonempty block
uses its first site; an empty block has no center.

Source: Grønlund et al., [§4.2, p. 10](https://arxiv.org/pdf/1701.07204v4#page=10), for the
median center. This weighted rule always selects an input site rather than a midpoint. -/
def blockMedian (xs : List V) := (split? w ((mass w xs + 1)/2) xs).map (fun t => t.2.1)

/-- **The block median attains the least weighted distance.** On a nonempty list in
nondecreasing coordinate order the returned center is one of its indices and costs no
more than any integer center, including a center outside the block.

Source: Grønlund et al., [§4.2](https://arxiv.org/pdf/1701.07204v4#page=10), for unit-demand
medians. The weighted, original-site comparison is proved here. -/
theorem blockMedian_spec {xs : List V} (non : xs ≠ [])
    (sorted : xs.Pairwise (fun x y => p x ≤ p y)) :
    ∃ m ∈ xs, blockMedian w xs = some m ∧ ∀ z, loss p w xs (p m) ≤ loss p w xs z := by
  let t := mass w xs
  obtain ⟨l,m,r,found,eq,left,right⟩ := split_spec w non ((t+1)/2) (by dsimp [t]; omega)
  have pick : blockMedian w xs = some m := by
    change (split? w ((t+1)/2) xs).map _ = _; rw [found]; rfl
  have sum : t = mass w l + w m + mass w r := by simp [t,eq,mass,Nat.add_assoc]
  have lbound : mass w r ≤ mass w l + w m := by omega
  have rbound : mass w l ≤ w m + mass w r := by omega
  subst xs; refine ⟨m,by simp,pick,?_⟩
  have hl := (List.pairwise_append.mp sorted).2.2; have hr := (List.pairwise_cons.mp
    (List.pairwise_append.mp sorted).2.1).1
  intro z; let d := (z-p m).natAbs
  have dec (v) : loss p w (l ++ m::r) v = loss p w l v + w m * (p m-v).natAbs + loss p w r v := by
    simp [loss,Nat.add_assoc]
  rw [dec,dec]; simp only [sub_self,Int.natAbs_zero,Nat.mul_zero,Nat.add_zero]
  have sym : (p m-z).natAbs = d := by rw [← Int.natAbs_neg]; simp [d]
  rw [sym]; rcases le_total (p m) z with hz | hz
  · have a := move_exact p w l (p m) z (fun x mx => .inl ⟨hl x mx m (.head _) ,hz⟩)
    have b := move_bound p w r z (p m); have bal := Nat.mul_le_mul_right d lbound
    change loss p w l z = loss p w l (p m) + mass w l * d at a
    change loss p w r (p m) ≤ loss p w r z + mass w r * d at b; rw [Nat.add_mul] at bal; omega
  · have a := move_exact p w r (p m) z (fun x mx => .inr ⟨hz,hr x mx⟩)
    have b := move_bound p w l z (p m); have bal := Nat.mul_le_mul_right d rbound
    change loss p w r z = loss p w r (p m) + mass w r * d at a
    change loss p w l (p m) ≤ loss p w l z + mass w l * d at b; rw [Nat.add_mul] at bal; omega

end Cslib.Algorithms.Lean.LineKMedian
