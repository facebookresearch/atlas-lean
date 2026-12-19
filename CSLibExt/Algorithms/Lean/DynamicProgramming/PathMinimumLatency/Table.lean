/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.PathMinimumLatency.Waiting
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Dist
import Mathlib.Data.Finset.Sort

/-!
# Minimum latency on a nonnegatively weighted path

Read the vertices in path order. With $i$ unserved vertices to the left and $j$ to the right,
the visited interval is $[i,n-1-j]$. Each entry stores an optimum for each possible current
endpoint. Going to the nearest unserved index on either side charges the intervening distance
to all $i+j$ waiting vertices. Filling the diagonals in order of the remaining count is the
cost-to-go version of the line repairman recurrence.
-/

public section

namespace Cslib.Algorithms.Lean.PathMinimumLatency

open Finset

/-- **Unserved indices outside a visited interval.** On a path of order $n$ the first
$i$ and last $j$ vertices remain to be visited. The state is used when $i+j<n$.

Source: Afrati et al., [§2, pp. 80–81](https://www.numdam.org/item/ITA_1986__20_1_79_0.pdf#page=3),
for contiguous served intervals. -/
@[expose] def waiting (n i j : ℕ) := range i ∪ Ico (n - j) n

private theorem waiting_size {n i j : ℕ} (room : i + j ≤ n) : (waiting n i j).card = i + j := by
  have dis : Disjoint (range i) (Ico (n - j) n) := by
    apply disjoint_left.mpr; intro x hx hy; simp only [mem_range] at hx
    simp only [mem_Ico] at hy; omega
  rw [waiting,card_union_of_disjoint dis,card_range,Nat.card_Ico]; omega

private theorem left_set {n i j : ℕ} (room : i + j < n) (pos : 0 < i) :
    waiting n i j = insert (i - 1) (waiting n (i - 1) j) ∧ i - 1 ∉ waiting n (i - 1) j := by
  constructor
  · ext x; simp [waiting]; omega
  · simp [waiting]; omega

private theorem right_set {n i j : ℕ} (room : i + j < n) (pos : 0 < j) :
    waiting n i j = insert (n - j) (waiting n i (j - 1)) ∧ n - j ∉ waiting n i (j - 1) := by
  constructor
  · ext x; simp [waiting]; omega
  · simp [waiting]; omega

private abbrev Answer := ℕ × List ℕ
private abbrev zero : Answer := (0,[])
private def leg (d : ℕ → ℕ → ℕ) (r k v : ℕ) (z : Answer) : Answer :=
  (k * d r v + z.1,v::z.2)
private def cheaper (l r : Answer) := if l.1 ≤ r.1 then l else r

private def extend (d : ℕ → ℕ → ℕ) (n i j cur : ℕ) (l r : Answer) : Answer :=
  let goL := leg d cur (i + j) (i - 1) l
  let goR := leg d cur (i + j) (n - j) r
  if i = 0 then goR else if j = 0 then goL else cheaper goL goR

/-- **Two endpoint answers per interval.** When $0\le i\le k<n$, entry $i$ on
diagonal $k$ has $i$ unserved labels on the left and $k-i$ on the right. Its two
candidates start at the two ends of the served interval. They are optimal when the
distance comes from nondecreasing line coordinates. The function accepts an arbitrary
distance table and also computes diagonals $k\ge n$, where no such interval exists.

Source: Afrati et al., [§2, eqs. (2.1)–(2.2), p. 81](https://www.numdam.org/item/ITA_1986__20_1_79_0.pdf#page=4),
for the two endpoints and two transitions. Here the table stores costs to go, not elapsed costs. -/
def diagonal (d : ℕ → ℕ → ℕ) (n : ℕ) : ℕ → Array ((ℕ × List ℕ) × (ℕ × List ℕ))
  | 0 => #[(zero,zero)]
  | k + 1 =>
    let prev := diagonal d n k
    Array.ofFn (n := k + 2) fun i =>
      let j := k + 1 - i.val
      let l := (prev.getD (i.val - 1) (zero,zero)).1
      let r := (prev.getD i.val (zero,zero)).2
      (extend d n i.val j i.val l r,extend d n i.val j (n - 1 - j) l r)

/-- **Number of endpoint pairs on one diagonal.** If $k$ vertices are still waiting,
the table has $k+1$ pairs of entries, indexed by the number waiting on the left. This
counts states, not reconstruction time or arithmetic cost.

Source: the two-endpoint states of Afrati et al.,
[§2, p. 81](https://www.numdam.org/item/ITA_1986__20_1_79_0.pdf#page=4); the diagonal count is immediate here. -/
theorem diagonal_size (d : ℕ → ℕ → ℕ) (n k : ℕ) : (diagonal d n k).size = k + 1 := by
  cases k <;> simp [diagonal]

private def Best (d : ℕ → ℕ → ℕ) (cur : ℕ) (S : Finset ℕ) (z : Answer) : Prop :=
  z.2.Nodup ∧ z.2.toFinset = S ∧ z.1 = charge d cur z.2 ∧
    ∀ p : List ℕ, p.Nodup → p.toFinset = S → z.1 ≤ charge d cur p

private def Sound (d : ℕ → ℕ → ℕ) (cur : ℕ) (S : Finset ℕ) (z : Answer) : Prop :=
  z.2.Nodup ∧ z.2.toFinset = S ∧ z.1 = charge d cur z.2

private theorem leg_sound {d : ℕ → ℕ → ℕ} {S A : Finset ℕ} {cur k v : ℕ} {z : Answer}
    (split : S = insert v A ∧ v ∉ A) (size : S.card = k) (h : Best d v A z) :
    Sound d cur S (leg d cur k v z) := by
  obtain ⟨nd,vs,c,_⟩ := h; have cnt := List.toFinset_card_of_nodup nd
  rw [vs] at cnt; rw [split.1,card_insert_of_notMem split.2] at size
  refine ⟨List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_⟩
  · intro mem; exact split.2 (vs ▸ List.mem_toFinset.mpr mem)
  · simpa [leg,vs] using split.1.symm
  · simp [leg,charge,← c,← cnt,size]

private theorem leg_lower {d : ℕ → ℕ → ℕ} (tri : ∀ a b c, d a c ≤ d a b + d b c)
    {S A : Finset ℕ} {cur k x y : ℕ} {ys : List ℕ} {z : Answer}
    (split : S = insert x A ∧ x ∉ A) (size : S.card = k) (h : Best d x A z)
    (nd : (y::ys).Nodup) (vs : (y::ys).toFinset = S) (through : d cur y = d cur x + d x y) :
    (leg d cur k x z).1 ≤ charge d cur (y::ys) := by
  have mem : x ∈ y::ys := List.mem_toFinset.mp (vs ▸ split.1 ▸ mem_insert_self ..)
  have rest : ((y::ys).erase x).toFinset = A := by
    ext v; simp only [List.mem_toFinset,nd.mem_erase_iff]
    have all : v ∈ y::ys ↔ v ∈ insert x A := by rw [← split.1,← vs,List.mem_toFinset]
    rw [all,mem_insert]; by_cases eq : v = x
    · subst v; simp [split.2]
    · simp [eq]
  have lower := h.2.2.2 _ (nd.erase _) rest
  have len := List.toFinset_card_of_nodup (nd.erase x); rw [rest] at len
  have sz := size; rw [split.1,card_insert_of_notMem split.2] at sz
  apply le_trans _ (serve_on_way d tri cur x y ys mem through)
  change k * d cur x + z.1 ≤ (((y::ys).erase x).length + 1) * d cur x + charge d x _
  rw [← len,sz]; exact Nat.add_le_add_left lower _

private def D (p : ℕ → ℕ) (x y : ℕ) := Nat.dist (p x) (p y)

private theorem extend_best (p : ℕ → ℕ) (mono : Monotone p) {n i j u : ℕ} (room : i + j < n)
    (more : 0 < i + j) (low : i ≤ u) (high : u ≤ n - 1 - j) (l r : Answer)
    (hl : 0 < i → Best (D p) (i - 1) (waiting n (i - 1) j) l)
    (hr : 0 < j → Best (D p) (n - j) (waiting n i (j - 1)) r) :
    Best (D p) u (waiting n i j) (extend (D p) n i j u l r) := by
  let S := waiting n i j
  let L := leg (D p) u (i + j) (i - 1) l; let R := leg (D p) u (i + j) (n - j) r
  let out := extend (D p) n i j u l r; have sz : S.card = i + j := waiting_size room.le
  have left (h : 0 < i) : Sound (D p) u S L := leg_sound (left_set room h) sz (hl h)
  have right (h : 0 < j) : Sound (D p) u S R := leg_sound (right_set room h) sz (hr h)
  have sound : Sound (D p) u S out := by
    by_cases ix : i = 0
    · simpa [out,extend,ix,R] using right (by omega)
    · by_cases jx : j = 0
      · simpa [out,extend,ix,jx,L] using left (by omega)
      · change Sound _ _ _ (if i = 0 then R else if j = 0 then L else cheaper L R)
        rw [ite_eq_right ix,ite_eq_right jx,cheaper]; split
        · exact left (by omega)
        · exact right (by omega)
  have atL (ix : 0 < i) : out.1 ≤ L.1 := by
    change (if i = 0 then R else if j = 0 then L else cheaper L R).1 ≤ L.1
    rw [ite_eq_right (by omega : i ≠ 0)]; split
    · rfl
    · unfold cheaper; split <;> omega
  have atR (jx : 0 < j) : out.1 ≤ R.1 := by
    change (if i = 0 then R else if j = 0 then L else cheaper L R).1 ≤ R.1
    rw [ite_eq_right (by omega : j ≠ 0)]; split
    · rfl
    · unfold cheaper; split <;> omega
  refine ⟨sound.1,sound.2.1,sound.2.2,?_⟩
  intro xs nd vs; cases xs with
  | nil => have emp : S = ∅ := vs.symm; rw [emp,card_empty] at sz; omega
  | cons y ys =>
    have ymem : y ∈ waiting n i j := by rw [← vs]; simp
    have triangle (a b c) : D p a c ≤ D p a b + D p b c := Nat.dist.triangle_inequality ..
    rcases mem_union.mp ymem with a | b
    · have ylt := mem_range.mp a; have ix : 0 < i := by omega
      apply (atL ix).trans (leg_lower triangle (left_set room ix) sz (hl ix) nd vs ?_)
      have h1 := mono (show y ≤ i - 1 by omega); have h2 := mono (show i - 1 ≤ u by omega)
      unfold D Nat.dist; omega
    · obtain ⟨le,lt⟩ := mem_Ico.mp b; have jx : 0 < j := by omega
      apply (atR jx).trans (leg_lower triangle (right_set room jx) sz (hr jx) nd vs ?_)
      have h1 := mono (show u ≤ n - j by omega); have h2 := mono le; unfold D Nat.dist; omega

private theorem diag_best (p : ℕ → ℕ) (mono : Monotone p) (n k i j : ℕ) (sum : i + j = k)
    (room : k < n) :
    let z := (diagonal (D p) n k).getD i (zero,zero)
    Best (D p) i (waiting n i j) z.1 ∧ Best (D p) (n - 1 - j) (waiting n i j) z.2 := by
  induction k generalizing i j with
  | zero =>
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    have empty (u) : Best (D p) u ∅ zero := by simp [Best,charge]
    simpa [diagonal,waiting,Array.getD] using And.intro (empty 0) (empty (n - 1))
  | succ k ih =>
    let prev := diagonal (D p) n k
    let l := (prev.getD (i - 1) (zero,zero)).1; let r := (prev.getD i (zero,zero)).2
    have lSpec (pos : 0 < i) := (ih (i - 1) j (by omega) (by omega)).1
    have rSpec (pos : 0 < j) := (ih i (j - 1) (by omega) (by omega)).2
    have rfix (pos : 0 < j) : Best (D p) (n - j) (waiting n i (j - 1)) r := by
      simpa only [show n - 1 - (j - 1) = n - j by omega] using rSpec pos
    have a := extend_best p mono (n := n) (i := i) (j := j) (u := i) (by omega) (by omega)
      le_rfl (by omega) l r lSpec rfix
    have b := extend_best p mono (n := n) (i := i) (j := j) (u := n - 1 - j) (by omega) (by omega)
      (by omega) le_rfl l r lSpec rfix
    have atIndex : i < k + 2 := by omega
    have offset : k + 1 - i = j := by omega
    simpa [diagonal,Array.getD,atIndex,offset,l,r,prev] using And.intro a b

/-- **Optimal endpoint continuation at each reachable state.** For a nondecreasing
coordinate map, each endpoint entry visits every outstanding vertex exactly once and
attains the least remaining sum of arrival times over all orders of those vertices,
provided $i+j<n$ so the served interval is nonempty.
No contiguous-interval assumption is imposed on the competing order.

Source: Afrati et al., [§2, Lemma 1 and eq. (2.1)](https://www.numdam.org/item/ITA_1986__20_1_79_0.pdf#page=4),
for interval states and waiting-count transitions. The equal-coordinate case is proved here. -/
theorem diagonal_spec (p : ℕ → ℕ) (mono : Monotone p) {n i j : ℕ}
    (room : i + j < n) (right : Bool) :
    let d := fun x y => Nat.dist (p x) (p y)
    let pair := (diagonal d n (i + j)).getD i ((0,[]),(0,[]))
    let z := if right then pair.2 else pair.1
    let cur := if right then n - 1 - j else i
    z.2.Nodup ∧ z.2.toFinset = waiting n i j ∧ z.1 = charge d cur z.2 ∧
      ∀ xs : List ℕ, xs.Nodup → xs.toFinset = waiting n i j → z.1 ≤ charge d cur xs := by
  have h := diag_best p mono n (i + j) i j rfl room; cases right with
  | false => exact h.1
  | true => exact h.2

end Cslib.Algorithms.Lean.PathMinimumLatency
