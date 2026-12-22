/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.PathMinimumLatency.Table
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals

/-!
# A minimum-latency visiting order on a weighted path

Vertices are labeled in path order. The input is the list of consecutive edge lengths and the
starting vertex; a list of $m$ lengths describes $m+1$ vertices. The result is a total latency
and an attaining permutation. A bound check uses the general traveling-repairman predicate, with
the actual path distances as its metric matrix.
-/

public section

namespace Cslib.Algorithms.Lean.PathMinimumLatency

open Finset MetaMathlibExt.Complexity.NPComplete.TravelingRepairman

/-- **Coordinates from consecutive edge lengths.** The coordinate of vertex $v$ is the
sum of the lengths of the edges before it, starting at coordinate zero. A zero-length
edge preserves the distinction between its vertex labels. For indices beyond the last
vertex the function returns the final coordinate; these indices are not extra vertices.

Source: Afrati et al., [§2, pp. 80–81](https://www.numdam.org/item/ITA_1986__20_1_79_0.pdf#page=3),
for the line metric. The edge-list representation and zero lengths are included here. -/
@[expose] def position (w : List ℕ) (v : ℕ) := ∑ j ∈ range v, w.getD j 0

private lemma pos_mono (w : List ℕ) : Monotone (position w) := fun _ _ h =>
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)

/-- **Path distance.** The distance between two vertex labels is the absolute difference
of their prefix coordinates. For valid labels this is the intervening path length;
out-of-range indices have the final vertex’s coordinate. Distinct labels can have
distance zero when intervening edges have length zero.

Source: Afrati et al., [§2, Fig. 1, p. 81](https://www.numdam.org/item/ITA_1986__20_1_79_0.pdf#page=4),
for the ordered locations on a line. -/
@[expose] def pathDist (w : List ℕ) (x y : ℕ) := Nat.dist (position w x) (position w y)

/-- **Path distance is the sum of the intervening edges.** For ordered labels, prefix
coordinate subtraction counts exactly the edges from the smaller label up to, but not
including, the larger label.

Source: the line metric of Afrati et al.,
[§2, Fig. 1](https://www.numdam.org/item/ITA_1986__20_1_79_0.pdf#page=4), expressed in edge lengths here. -/
theorem pathDist_eq_sum (w : List ℕ) {x y : ℕ} (xy : x ≤ y) :
    pathDist w x y = ∑ j ∈ Ico x y, w.getD j 0 := by
  rw [pathDist,Nat.dist_eq_sub_of_le (pos_mono w xy)]
  have eq := sum_range_add_sum_Ico (fun j => w.getD j 0) xy
  unfold position; omega

/-- **Traveling-repairman instance induced by a weighted path.** Its matrix is the path
distance on the original labels, with the supplied start and budget. No return to the
start is required.

Source: Afrati et al., [§§1–2, pp. 79–81](https://www.numdam.org/item/ITA_1986__20_1_79_0.pdf#page=3),
for the prefix-delay objective and the path case. -/
@[expose] def instanceOf (w : List ℕ) (s : Fin (w.length + 1)) (K : ℕ) :
    TravelingRepairmanInstance :=
  let vs := List.range (w.length + 1)
  (w.length + 1,vs.map (fun x => vs.map (pathDist w x)),s.val,K)

private lemma read_metric (w : List ℕ) (s : Fin (w.length + 1)) (K x y : ℕ)
    (hx : x < w.length + 1) (hy : y < w.length + 1) :
    dist (instanceOf w s K) x y = pathDist w x y := by
  simp [MetaMathlibExt.Complexity.NPComplete.TravelingRepairman.dist,instanceOf,List.getD,hx,hy]

/-- **The represented instance meets the metric conventions.** The matrix is square,
the start is present, and distances are symmetric, vanish on the diagonal, and satisfy
the triangle inequality. Zero-length edges are allowed: well-formedness does not require
positive distance between distinct labels.

Source: Afrati et al., [§§1–2](https://www.numdam.org/item/ITA_1986__20_1_79_0.pdf#page=3), for
travel times along the line. -/
theorem instanceOf_wellFormed (w : List ℕ) (s : Fin (w.length + 1)) (K : ℕ) :
    WellFormed (instanceOf w s K) := by
  refine ⟨by simp [instanceOf],?_,s.isLt,?_,?_,?_⟩
  · intro row h; obtain ⟨x,_,rfl⟩ := List.mem_map.mp h; simp [instanceOf]
  · intro x hx; rw [read_metric _ _ _ _ _ hx hx]; exact Nat.dist_self _
  · intro x hx y hy; rw [read_metric _ _ _ _ _ hx hy,read_metric _ _ _ _ _ hy hx]
    exact Nat.dist_comm ..
  · intro x hx y hy z hz; rw [read_metric _ _ _ _ _ hx hz,read_metric _ _ _ _ _ hx hy,
      read_metric _ _ _ _ _ hy hz]; exact Nat.dist.triangle_inequality ..

private lemma position_take (w : List ℕ) (k : ℕ) : position w k = (w.take k).sum := by
  induction w generalizing k with
  | nil => simp [position]
  | cons a w ih =>
    cases k with
    | zero => simp [position]
    | succ k =>
      change (∑ j ∈ range (k + 1), (a::w).getD j 0) = _
      rw [sum_range_succ']; simp only [List.getD_cons_zero,List.getD_cons_succ,
        List.take_succ_cons,List.sum_cons]
      change position w k + a = _; rw [ih,Nat.add_comm]

-- Evaluate the prefix coordinates once. Outside the array use the last coordinate, just
-- as the prefix sum does; such indices are never needed by a feasible transition.
private def fastDist (w : List ℕ) : ℕ → ℕ → ℕ :=
  let coords := (w.scanl (· + ·) 0).toArray
  let last := w.sum
  fun x y => Nat.dist (coords.getD x last) (coords.getD y last)

private lemma fastDist_eq (w : List ℕ) : fastDist w = pathDist w := by
  have read (v : ℕ) : (w.scanl (· + ·) 0).toArray.getD v w.sum = position w v := by
    rw [position_take]; by_cases h : v ≤ w.length
    · simp [Array.getD,h,List.sum_eq_foldl_nat]
    · have long : w.length ≤ v := by omega
      simp [Array.getD,h,List.take_of_length_le long]
  funext x y; exact congrArg₂ Nat.dist (read x) (read y)

/-- **Minimum path latency and a visiting order.** Start with just the specified vertex
served. Read the diagonal with all the other vertices waiting, prepend the start to its
continuation, and return the sum of arrival times with the complete original-label route.

Source: Afrati et al., [§2, Theorem 1, p. 82](https://www.numdam.org/item/ITA_1986__20_1_79_0.pdf#page=5),
for reconstruction from the interval dynamic program. -/
def solve (w : List ℕ) (s : Fin (w.length + 1)) : ℕ × List ℕ :=
  let z := ((diagonal (fastDist w) (w.length + 1) w.length).getD s.val ((0,[]),(0,[]))).1
  (z.1,s.val::z.2)

private lemma initial_wait (w : List ℕ) (s : Fin (w.length + 1)) :
    waiting (w.length + 1) s.val (w.length - s.val) = (range (w.length + 1)).erase s.val := by
  ext x; have := s.isLt; simp [waiting]; omega

private lemma measured (w : List ℕ) (s : Fin (w.length + 1)) (K : ℕ) (x : ℕ) (xs : List ℕ)
    (hx : x < w.length + 1) (bound : ∀ v ∈ xs, v < w.length + 1) :
    charge (dist (instanceOf w s K)) x xs = charge (pathDist w) x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    have hy := bound y List.mem_cons_self
    simp only [charge,read_metric w s K x y hx hy,ih y hy (fun v hv => bound v (by simp [hv]))]

/-- **Global route optimality in the original metric model.** The returned list is a
permutation starting at the designated label. Its sum of route-prefix lengths equals
the reported cost and is minimal among all such permutations, including ones that jump
past an unserved label. The budget does not affect the optimizer.

Source: Afrati et al., [§2, Lemma 1, eq. (2.1) and Theorem 1, pp. 80–82](https://www.numdam.org/item/ITA_1986__20_1_79_0.pdf#page=4).
The identification with the discrete prefix-length model is proved here. -/
theorem solve_spec (w : List ℕ) (s : Fin (w.length + 1)) (K : ℕ) :
    let z := solve w s
    let I := instanceOf w s K
    z.2.Perm (List.range (w.length + 1)) ∧ z.2.head? = some s.val ∧ totalLatency I z.2 = z.1 ∧
      ∀ route : List ℕ, route.Perm (List.range (w.length + 1)) → route.head? = some s.val →
        z.1 ≤ totalLatency I route := by
  simp only [solve,fastDist_eq]
  let n := w.length + 1; let u := s.val
  let ans := ((diagonal (pathDist w) n w.length).getD u ((0,[]),(0,[]))).1
  have room : u + (w.length - u) < n := by dsimp [u,n]; omega
  have hsum : u + (w.length - u) = w.length := by dsimp [u]; omega
  have h := diagonal_spec (position w) (pos_mono w) room false
  dsimp only at h; rw [hsum] at h
  change ans.2.Nodup ∧ ans.2.toFinset = waiting n u (w.length - u) ∧
    ans.1 = charge (pathDist w) u ans.2 ∧ _ at h
  obtain ⟨nd,vs,price,least⟩ := h; rw [initial_wait w s] at vs
  have known (x) (hx : x ∈ ans.2) : x ∈ (range n).erase u := vs ▸ List.mem_toFinset.mpr hx
  have nodup : (u::ans.2).Nodup :=
    List.nodup_cons.mpr ⟨fun m => (mem_erase.mp (known _ m)).1 rfl,nd⟩
  have perm : (u::ans.2).Perm (List.range n) := by
    apply (List.perm_ext_iff_of_nodup nodup List.nodup_range).mpr; intro x
    simp only [List.mem_cons,List.mem_range]
    have hx : x ∈ ans.2 ↔ x ≠ u ∧ x < n := by rw [← List.mem_toFinset,vs]; simp [n,u]
    rw [hx]; have lt : u < n := s.isLt; omega
  refine ⟨perm,rfl,?_,?_⟩
  · change totalLatency (instanceOf w s K) (u::ans.2) = ans.1
    rw [totalLatency_eq_charge,measured _ _ _ _ _ s.isLt
      (fun v m => mem_range.mp (mem_erase.mp (known _ m)).2)]
    exact price.symm
  · intro route all start; cases route with
    | nil => contradiction
    | cons x xs =>
      obtain rfl : x = s.val := Option.some.inj start
      have nr := all.nodup_iff.mpr List.nodup_range
      obtain ⟨absent,tail⟩ := List.nodup_cons.mp nr
      have bound (v) (m : v ∈ xs) := List.mem_range.mp (all.mem_iff.mp (List.mem_cons_of_mem _ m))
      have set : xs.toFinset = waiting n u (w.length - u) := by
        rw [initial_wait w s]; ext v; simp only [List.mem_toFinset,mem_erase,mem_range]
        constructor
        · intro m; exact ⟨fun e => absent (e ▸ m),bound v m⟩
        · rintro ⟨ne,lt⟩
          exact (List.mem_cons.mp (all.mem_iff.mpr (List.mem_range.mpr lt))).resolve_left ne
      rw [totalLatency_eq_charge,measured _ _ _ _ _ s.isLt bound]; exact least xs tail set

/-- **Exact decision threshold on a weighted path.** A general traveling-repairman
instance built from the path is feasible within the supplied bound exactly when the
computed sum of arrival times is at most that bound.

Source: Afrati et al., [§2, Theorem 1](https://www.numdam.org/item/ITA_1986__20_1_79_0.pdf#page=5),
for the exact path solution. -/
theorem feasible_iff (w : List ℕ) (s : Fin (w.length + 1)) (K : ℕ) :
    TravelingRepairmanFeasible (instanceOf w s K) ↔ (solve w s).1 ≤ K := by
  obtain ⟨perm,first,eq,best⟩ := solve_spec w s K
  constructor
  · rintro ⟨p,h,start,cost⟩; exact (best p h start).trans cost
  · intro bound; exact ⟨_,perm,first,eq ▸ bound⟩

end Cslib.Algorithms.Lean.PathMinimumLatency
