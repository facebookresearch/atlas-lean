/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Counting Schreier sparse sets

The number of Schreier sparse sets with maximum `n ≥ 1` is the partition number of `n - 1`.
The bijection of Beanland and Chu increments each consecutive gap and adds one part of size
one for each unit by which the minimum exceeds the cardinality. Fixing the minimum at `m + 1`
with `m + 1 ≤ n` restricts this bijection to partitions with exactly `m` parts. This includes
`m = 0`, for which only a partition of zero can have zero parts.

For `k ≥ 2`, the sparse `ℓ`-strong Schreier sets with maximum `n + 1` and `k + 1` elements whose
two largest gaps are equal are as many as the partitions of `n` into exactly `k` parts, all at
least `ℓ + 1`. The bijection of Beanland and Chu adds `ℓ` to every gap, then adds the excess of
the minimum over `ℓ k + 1` to one of the two largest parts.
When `n ≥ ℓ + 1`, summing over `k ≥ 2` and adding the one-part partition gives the total count.

For `n ≥ 1` and `ℓ ≥ 0`, the strongly sparse `ℓ`-strong Schreier sets with maximum `n` match
partitions of the integers `0` through `n - 1` into distinct parts at least `ℓ + 1`.
Adding `ℓ` to each positive, strictly increasing gap gives the parts; the maximum
determines the starting point for reconstructing the set.

For `n ≥ 1` and `ℓ ≥ 1`, the sparse `ℓ`-strong Schreier sets with maximum `n` match the partitions
of `n - 1` with no part from `2` through `ℓ`. Transferring `ℓ - 1` units from the padding into
each gap makes every non-one part exceed `ℓ`.

## References

* Kevin Beanland and Hùng Việt Chu, *On Schreier-Type Sets, Partitions, and Compositions*,
  Journal of Integer Sequences 27 (2024), Article 24.4.4, pp. 1–13, Proposition 2, p. 2,
  Corollaries 3, 12 and 13, and Theorems 6 and 7, identities (4) and (5), p. 4.
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Beanland/bean4.pdf>

The proof with prescribed minimum restricts this module's bijections
`GapData.toSet_bijective` and `GapData.toPartition_bijective`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.SchreierTypeSetsWanted

/-- **Schreier sets.** A finite set $A$ of natural numbers is *Schreier* if $|A| \le a$ for
every $a \in A$; equivalently, $A$ is empty or $\min A \ge |A|$. -/
def IsSchreier (A : Finset ℕ) : Prop := ∀ a ∈ A, A.card ≤ a

instance (A : Finset ℕ) : Decidable (IsSchreier A) := by
  unfold IsSchreier; infer_instance

/-- **Sparse sets.** A finite set of natural numbers is *sparse* if the differences between
consecutive elements in increasing order are non-decreasing. -/
def IsSparse (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c →
    (∀ x ∈ A, a < x → b ≤ x) → (∀ x ∈ A, b < x → c ≤ x) →
      b - a ≤ c - b

instance (A : Finset ℕ) : Decidable (IsSparse A) := by
  unfold IsSparse; infer_instance

/-- **The partition number $p(u)$.** For a natural number $u$, $p(u)$ is the number of partitions
of $u$, that is, of multisets of positive integers summing to $u$; in particular $p(0) = 1$. -/
def partitionCount (u : ℕ) : ℕ := Fintype.card (Nat.Partition u)

-- The partition number is the cardinality of the Mathlib partition type.
theorem partitionCount_eq_card (u : ℕ) : partitionCount u = Fintype.card (Nat.Partition u) := rfl

/-- **Number of Schreier sparse sets with maximum $n$.** For a natural number $n$, $|F_n|$ is the
number of sets $F \subseteq \{1, \dots, n\}$ with $n \in F$ that are Schreier and sparse. -/
def schreierSparseCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter (fun F => IsSchreier F ∧
    IsSparse F ∧ n ∈ F)).card

-- The count is the cardinality of the filtered powerset of the interval.
theorem schreierSparseCount_eq_card_filter (n : ℕ) :
    schreierSparseCount n = ((Finset.Icc 1 n).powerset.filter
      fun F => IsSchreier F ∧ IsSparse F ∧ n ∈ F).card := rfl

/-- **Strongly sparse sets.** A finite set of natural numbers is *strongly sparse* if the
differences between consecutive elements in increasing order are strictly increasing. -/
def IsStronglySparse (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c →
    (∀ x ∈ A, a < x → b ≤ x) → (∀ x ∈ A, b < x → c ≤ x) →
      b - a < c - b

instance (A : Finset ℕ) : Decidable (IsStronglySparse A) := by
  unfold IsStronglySparse; infer_instance

private def GapsRel (r : ℕ → ℕ → Prop) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c →
    (∀ x ∈ A, a < x → b ≤ x) → (∀ x ∈ A, b < x → c ≤ x) →
      r (b - a) (c - b)

-- Removing the minimum preserves every consecutive triple except the first.
private theorem gapsRel_cons (r : ℕ → ℕ → Prop) {a b c : ℕ} {t : List ℕ}
    (hs : (a :: b :: c :: t).Pairwise (· < ·)) :
    GapsRel r (a :: b :: c :: t).toFinset ↔
      r (b - a) (c - b) ∧ GapsRel r (b :: c :: t).toFinset := by
  obtain ⟨hab, ht⟩ := List.pairwise_cons_cons_iff_of_trans.mp hs
  have hbc := (List.pairwise_cons_cons_iff_of_trans.mp ht).1
  have hct := List.pairwise_cons.mp (List.pairwise_cons.mp ht).2 |>.1
  simp only [GapsRel, List.mem_toFinset, List.mem_cons]
  constructor
  · intro h
    constructor
    · apply h a (by simp) b (by simp) c (by simp) hab hbc <;> grind
    · intro x hx y hy z hz hxy hyz h₁ h₂
      apply h x (Or.inr hx) y (Or.inr hy) z (Or.inr hz) hxy hyz <;> grind
  · rintro ⟨hgap, htail⟩ x hx y hy z hz hxy hyz h₁ h₂
    rcases hx with rfl | hx
    · have : y = b := by grind
      have : z = c := by grind
      grind
    · apply htail x hx y (by grind) z (by grind) hxy hyz <;> grind

-- The partial sums start at the prescribed minimum and end at the maximum.
private abbrev points (a : ℕ) (ds : List ℕ) := ds.scanl (· + ·) a

private theorem mem_bounds {a x : ℕ} {ds : List ℕ} (hx : x ∈ points a ds) :
    a ≤ x ∧ x ≤ a + ds.sum := by
  induction ds generalizing a with
  | nil => simp_all [points]
  | cons d ds ih =>
    simp only [points, List.scanl_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp
    · have := ih hx
      simp only [List.sum_cons]
      omega

private theorem endpoints_mem (a : ℕ) (ds : List ℕ) :
    a ∈ points a ds ∧ a + ds.sum ∈ points a ds := by
  induction ds generalizing a with
  | nil => simp [points]
  | cons d ds ih =>
    simpa [points, Nat.add_assoc] using
      (show a ∈ a :: points (a + d) ds ∧ a + d + ds.sum ∈ a :: points (a + d) ds from
        ⟨List.mem_cons_self, List.mem_cons_of_mem _ (ih _).2⟩)

private theorem points_sorted (a : ℕ) {ds : List ℕ} (hp : ∀ d ∈ ds, 0 < d) :
    (points a ds).Pairwise (· < ·) := by
  induction ds generalizing a with
  | nil => simp [points]
  | cons d ds ih =>
    rw [points, List.scanl_cons]
    refine List.pairwise_cons.mpr ⟨?_, ih _ (fun x hx => hp _ (.tail _ hx))⟩
    intro x hx
    exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (hp d (.head _))) (mem_bounds hx).1

private theorem points_gapsRel_iff (r : ℕ → ℕ → Prop) [IsTrans ℕ r]
    (a : ℕ) {ds : List ℕ} (hp : ∀ d ∈ ds, 0 < d) :
    GapsRel r (points a ds).toFinset ↔ ds.Pairwise r := by
  induction ds generalizing a with
  | nil => simp [points, GapsRel]
  | cons d ds ih =>
    cases ds with
    | nil => simp [points, GapsRel]
    | cons e es =>
      rw [List.pairwise_cons_cons_iff_of_trans]
      rw [← ih (a + d) (fun x hx => hp _ (.tail _ hx))]
      have hs := points_sorted a hp
      have he : points (a + d + e) es = (a + d + e) :: (points (a + d + e) es).tail := by
        cases es <;> simp [points]
      simp only [points, List.scanl_cons] at hs ⊢
      unfold points at he
      rw [he] at hs ⊢
      simpa using gapsRel_cons r hs

private theorem points_sparse_iff (a : ℕ) {ds : List ℕ} (hp : ∀ d ∈ ds, 0 < d) :
    IsSparse (points a ds).toFinset ↔ ds.Pairwise (· ≤ ·) :=
  points_gapsRel_iff (· ≤ ·) a hp

/-- **Strong sparsity of cumulative sums.** Starting at `a` and taking the cumulative sums
of a list of positive natural-number gaps gives a strongly sparse set exactly when the list
of gaps is strictly increasing. -/
theorem isStronglySparse_scanl_iff (a : ℕ) {ds : List ℕ} (hp : ∀ d ∈ ds, 0 < d) :
    IsStronglySparse (ds.scanl (· + ·) a).toFinset ↔ ds.Pairwise (· < ·) :=
  points_gapsRel_iff (· < ·) a hp

private theorem exists_points (a : ℕ) (t : List ℕ) (hs : (a :: t).Pairwise (· < ·)) :
    ∃ ds, (∀ d ∈ ds, 0 < d) ∧ points a ds = a :: t := by
  induction t generalizing a with
  | nil => exact ⟨[], by simp, by simp [points]⟩
  | cons b t ih =>
    obtain ⟨hab, ht⟩ := List.pairwise_cons_cons_iff_of_trans.mp hs
    obtain ⟨ds, hp, hd⟩ := ih b ht
    refine ⟨(b - a) :: ds, ?_, ?_⟩
    · simpa using And.intro (Nat.sub_pos_of_lt hab) hp
    · simpa only [points, List.scanl_cons, Nat.add_sub_of_le hab.le] using congrArg (a :: ·) hd

private theorem points_inj {a b : ℕ} {ds es : List ℕ} (h : points a ds = points b es) :
    a = b ∧ ds = es := by
  have hab : a = b := by simpa [points] using congrArg List.head? h
  subst b
  refine ⟨rfl, ?_⟩
  induction ds generalizing a es with
  | nil => simpa [points, List.scanl_iff_nil] using h.symm
  | cons d ds ih =>
    cases es with
    | nil => simp [points] at h
    | cons e es =>
      simp only [points, List.scanl_cons, List.cons.injEq, true_and] at h
      have : a + d = a + e := by simpa using congrArg List.head? h
      obtain rfl : d = e := by omega
      rw [ih h]

-- With maximum u + 1, the padding and the incremented gaps together sum to u.
private structure GapData (u : ℕ) where
  ones : ℕ
  gaps : List ℕ
  positive : ∀ d ∈ gaps, 0 < d
  ordered : gaps.Pairwise (· ≤ ·)
  total : ones + gaps.length + gaps.sum = u

private abbrev GapData.start {u : ℕ} (c : GapData u) := c.ones + c.gaps.length + 1

private abbrev family (n : ℕ) :=
  (Finset.Icc 1 n).powerset.filter (fun F => IsSchreier F ∧ IsSparse F ∧ n ∈ F)

private def GapData.toSet {u : ℕ} (c : GapData u) : family (u + 1) := by
  let xs := points c.start c.gaps
  have hlast : c.start + c.gaps.sum = u + 1 := by
    unfold GapData.start
    have := c.total
    omega
  have ends := endpoints_mem c.start c.gaps
  have hcard : xs.toFinset.card = c.gaps.length + 1 := by
    rw [List.toFinset_card_of_nodup (points_sorted c.start c.positive).sortedLT.nodup]
    simp [points]
  refine ⟨xs.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨lo, hi⟩ := mem_bounds (List.mem_toFinset.mp hx : x ∈ points c.start c.gaps)
    exact Finset.mem_Icc.mpr ⟨(Nat.succ_le_succ (Nat.zero_le _)).trans lo, hi.trans_eq hlast⟩
  · intro x hx
    have hstart : c.gaps.length + 1 ≤ c.start := Nat.succ_le_succ (Nat.le_add_left _ _)
    exact hcard.le.trans (hstart.trans (mem_bounds (List.mem_toFinset.mp hx)).1)
  · exact (points_sparse_iff _ c.positive).mpr c.ordered
  · exact List.mem_toFinset.mpr (hlast ▸ ends.2)

private theorem GapData.toSet_bijective (u : ℕ) :
    Function.Bijective (GapData.toSet (u := u)) := by
  constructor
  · intro c d h
    have sort_points (v : GapData u) : v.toSet.val.sort = points v.start v.gaps := by
      have hs := (points_sorted v.start v.positive).sortedLT
      exact (List.toFinset_sort _ hs.nodup).mpr hs.sortedLE.pairwise
    have he := congrArg (fun v : family (u + 1) => v.val.sort) h
    rw [sort_points, sort_points] at he
    obtain ⟨hstart, hgaps⟩ := points_inj he
    cases c
    cases d
    simp_all [GapData.start]
  · rintro ⟨F, hF⟩
    obtain ⟨hsub, hsch, hsp, hmax⟩ := Finset.mem_filter.mp hF
    replace hsub := Finset.mem_powerset.mp hsub
    have hs := F.sortedLT_sort.pairwise
    cases he : F.sort with
    | nil =>
      have hm : u + 1 ∈ F.sort := (Finset.mem_sort _).mpr hmax
      simp [he] at hm
    | cons a t =>
      rw [he] at hs
      obtain ⟨ds, hp, hds⟩ := exists_points a t hs
      have hlist := hds.trans he.symm
      have heq : (points a ds).toFinset = F := by simp [hlist]
      have hlen : ds.length + 1 = F.card := by
        simpa [points] using congrArg List.length hlist
      obtain ⟨ha, hend⟩ := endpoints_mem a ds
      have mem_iff (x : ℕ) : x ∈ points a ds ↔ x ∈ F := by simp [hlist]
      have hmin := hsch a ((mem_iff _).mp ha)
      have hlast := (Finset.mem_Icc.mp (hsub ((mem_iff _).mp hend))).2
      have hbound := (mem_bounds ((mem_iff _).mpr hmax)).2
      let c : GapData u := {
        ones := a - (ds.length + 1)
        gaps := ds
        positive := hp
        ordered := (points_sparse_iff a hp).mp (heq ▸ hsp)
        total := by omega }
      have hstart : c.start = a := by dsimp [c, GapData.start]; omega
      refine ⟨c, Subtype.ext ?_⟩
      change (points c.start ds).toFinset = F
      rwa [hstart]

private def partList (k : ℕ) (ds : List ℕ) : List ℕ := List.replicate k 1 ++ ds.map Nat.succ

private theorem partList_sum (k : ℕ) (ds : List ℕ) :
    (partList k ds).sum = k + ds.length + ds.sum := by
  have h : (ds.map Nat.succ).sum = ds.length + ds.sum := by
    induction ds with
    | nil => rfl
    | cons d ds ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; omega
  simp [partList, h, Nat.add_assoc]

private theorem partList_sorted (k : ℕ) {ds : List ℕ} (hs : ds.Pairwise (· ≤ ·)) :
    (partList k ds).Pairwise (· ≤ ·) := by
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_replicate_of_refl, hs.map Nat.succ (fun _ _ => Nat.succ_le_succ), ?_⟩
  intro a ha b hb
  obtain rfl := List.eq_of_mem_replicate ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hb
  omega

private theorem partList_inj {k m : ℕ} {ds es : List ℕ}
    (hd : ∀ x ∈ ds, 0 < x) (he : ∀ x ∈ es, 0 < x) (h : partList k ds = partList m es) :
    k = m ∧ ds = es := by
  have recover (k : ℕ) (gs : List ℕ) (hp : ∀ x ∈ gs, 0 < x) :
      (partList k gs).filter (1 < ·) = gs.map Nat.succ := by
    simpa [partList] using hp
  have hg := congrArg (List.filter (decide <| 1 < ·)) h
  rw [recover _ _ hd, recover _ _ he] at hg
  have hds : ds = es := List.map_injective_iff.mpr Nat.succ_injective hg
  exact ⟨by simpa [partList, hds] using congrArg List.length h, hds⟩

private theorem exists_partList (xs : List ℕ) (hp : ∀ x ∈ xs, 0 < x)
    (hs : xs.Pairwise (· ≤ ·)) :
    ∃ k ds, (∀ d ∈ ds, 0 < d) ∧ ds.Pairwise (· ≤ ·) ∧ partList k ds = xs := by
  induction xs with
  | nil => exact ⟨0, [], by simp, by simp, rfl⟩
  | cons x xs ih =>
    by_cases hx : x = 1
    · subst x
      obtain ⟨k, ds, hd, hs', h⟩ := ih (fun y hy => hp y (.tail _ hy)) hs.tail
      refine ⟨k + 1, ds, hd, hs', ?_⟩
      simpa [partList, List.replicate_succ] using congrArg (1 :: ·) h
    · have hlarge : ∀ y ∈ x :: xs, 1 < y := by
        have := hp x (.head _)
        have := List.pairwise_cons.mp hs |>.1
        grind
      refine ⟨0, (x :: xs).map Nat.pred, ?_, hs.map Nat.pred (fun _ _ => Nat.pred_le_pred), ?_⟩
      · intro d hd
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hd
        exact Nat.lt_pred_iff.mpr (hlarge y hy)
      · simp only [partList, List.replicate_zero, List.nil_append, List.map_map]
        exact List.map_congr_left (fun y hy => Nat.succ_pred_eq_of_pos (hp y hy)) |>.trans
          (List.map_id _)

private def GapData.toPartition {u : ℕ} (c : GapData u) : Nat.Partition u where
  parts := partList c.ones c.gaps
  parts_pos := by
    intro x hx
    change x ∈ partList c.ones c.gaps at hx
    rcases List.mem_append.mp hx with hx | hx
    · simp [List.eq_of_mem_replicate hx]
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
      exact Nat.succ_pos _
  parts_sum := (Multiset.sum_coe _).trans ((partList_sum _ _).trans c.total)

private theorem GapData.toPartition_bijective (u : ℕ) :
    Function.Bijective (GapData.toPartition (u := u)) := by
  constructor
  · intro c d h
    have he := congrArg Nat.Partition.parts h
    have hp := Multiset.coe_eq_coe.mp he
    have hl := hp.eq_of_pairwise' (partList_sorted c.ones c.ordered)
      (partList_sorted d.ones d.ordered)
    obtain ⟨hk, hg⟩ := partList_inj c.positive d.positive hl
    cases c
    cases d
    simp_all
  · intro p
    obtain ⟨k, ds, hd, hs, h⟩ := exists_partList p.parts.sort
      (fun x hx => p.parts_pos ((Multiset.mem_sort _).mp hx)) (Multiset.pairwise_sort _ _)
    have he : (↑(partList k ds) : Multiset ℕ) = p.parts := by simp [h]
    have hsum := congrArg Multiset.sum he
    simp only [Multiset.sum_coe, partList_sum, p.parts_sum] at hsum
    exact ⟨⟨k, ds, hd, hs, hsum⟩, Nat.Partition.ext he⟩

/-- **Partitions into exactly $k$ parts.** For natural numbers $u$ and $k$, $p(u, k)$ is the
number of partitions of $u$ into exactly $k$ parts. -/
def partitionExactCount (u k : ℕ) : ℕ :=
  (Finset.univ.filter (fun P : Nat.Partition u =>
    P.parts.card = k)).card

/-- **Number of Schreier sparse sets with given minimum and maximum.** For natural numbers $n$
and $m$, $|F_{n,m}|$ is the number of sets $F \subseteq \{1, \dots, n\}$ that are Schreier and
sparse, contain $n$, and have minimum $m$. -/
def schreierSparseMinCount (n m : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter (fun F => IsSchreier F ∧
    IsSparse F ∧ n ∈ F ∧ m ∈ F ∧ ∀ a ∈ F, m ≤ a)).card

/-- **Schreier sparse sets with given minimum as sparse subsets of an interval.** For natural
numbers $n$ and $m$, the number $|F_{n,m}|$ of Schreier sparse sets $F \subseteq \{1, \dots, n\}$
with $n \in F$ and $\min F = m$ equals the number of sparse sets $F \subseteq \{m, \dots, n\}$
with $m, n \in F$ and $|F| \le m$. -/
theorem schreierSparseMinCount_eq_card_filter (n m : ℕ) :
    schreierSparseMinCount n m = ((Finset.Icc m n).powerset.filter
      fun F => IsSparse F ∧ n ∈ F ∧ m ∈ F ∧ F.card ≤ m).card := by
  unfold schreierSparseMinCount
  congr 1
  ext F
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hs, hSch, hSparse, hn, hmF, hmin⟩
    exact ⟨fun a ha => Finset.mem_Icc.mpr ⟨hmin a ha, (Finset.mem_Icc.mp (hs ha)).2⟩,
      hSparse, hn, hmF, hSch m hmF⟩
  · rintro ⟨hs, hSparse, hn, hmF, hcard⟩
    have hmin (a : ℕ) (ha : a ∈ F) := (Finset.mem_Icc.mp (hs ha)).1
    refine ⟨?_, fun a ha => hcard.trans (hmin a ha), hSparse, hn, hmF, hmin⟩
    intro a ha
    exact Finset.mem_Icc.mpr
      ⟨((Finset.card_pos.mpr ⟨m, hmF⟩).trans_le hcard).trans_le (hmin a ha),
        (Finset.mem_Icc.mp (hs ha)).2⟩

/-- **Schreier sparse sets with given minimum and maximum.** For natural numbers $m$ and $n$
with $m + 1 \le n$, the number of Schreier sparse sets $F \subseteq \{1, \dots, n\}$ with
$n \in F$ and $\min F = m + 1$ equals $p(n - 1, m)$, the number of partitions of $n - 1$ into
exactly $m$ parts.

Source: Kevin Beanland and Hùng Việt Chu, "On Schreier-Type
Sets, Partitions, and Compositions", Proposition 2. -/
theorem schreierSparseMinCount_eq (m n : ℕ) (hmn : m + 1 ≤ n) :
    schreierSparseMinCount n (m + 1) = partitionExactCount (n - 1) m := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [schreierSparseMinCount_eq_card_filter]
  unfold partitionExactCount
  let A := (Finset.Icc (m + 1) (u + 1)).powerset.filter
    fun F => IsSparse F ∧ u + 1 ∈ F ∧ m + 1 ∈ F ∧ F.card ≤ m + 1
  let B := Finset.univ.filter (fun P : Nat.Partition u => P.parts.card = m)
  change A.card = B.card
  let eset := Equiv.ofBijective _ (GapData.toSet_bijective u)
  let epart := Equiv.ofBijective _ (GapData.toPartition_bijective u)
  let e := eset.symm.trans epart
  have hpart (c : GapData u) : c.toPartition ∈ B ↔ c.start = m + 1 := by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    change (partList c.ones c.gaps : Multiset ℕ).card = m ↔ c.start = m + 1
    simp [partList, GapData.start]
  have hset (c : GapData u) : c.toSet.val ∈ A ↔ c.start = m + 1 := by
    have hbase := Finset.mem_filter.mp c.toSet.property
    have hSub := Finset.mem_powerset.mp hbase.1
    have hStart : c.start ∈ c.toSet.val := List.mem_toFinset.mpr (endpoints_mem _ _).1
    have hLow (x : ℕ) (hx : x ∈ c.toSet.val) : c.start ≤ x :=
      (mem_bounds (List.mem_toFinset.mp hx)).1
    constructor
    · intro hc
      have hc' := Finset.mem_filter.mp hc
      exact le_antisymm (hLow _ hc'.2.2.2.1)
        (Finset.mem_Icc.mp ((Finset.mem_powerset.mp hc'.1) hStart)).1
    · intro hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hbase.2.2.1, hbase.2.2.2,
        hc ▸ hStart, hc ▸ hbase.2.1 c.start hStart⟩
      intro x hx
      exact Finset.mem_Icc.mpr ⟨hc ▸ hLow x hx, (Finset.mem_Icc.mp (hSub hx)).2⟩
  have sub (F : Finset ℕ) (hF : F ∈ A) : F ∈ family (u + 1) := by
    obtain ⟨hs, hSparse, hn, hmF, hcard⟩ := Finset.mem_filter.mp hF
    have hbounds (x : ℕ) (hx : x ∈ F) := Finset.mem_Icc.mp ((Finset.mem_powerset.mp hs) hx)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx =>
      Finset.mem_Icc.mpr ⟨by have := (hbounds x hx).1; omega, (hbounds x hx).2⟩,
      fun x hx => hcard.trans (hbounds x hx).1, hSparse, hn⟩
  have hmem (F : family (u + 1)) : e F ∈ B ↔ F.val ∈ A := by
    obtain ⟨c, rfl⟩ := (GapData.toSet_bijective u).2 F
    change epart (eset.symm (eset c)) ∈ B ↔ c.toSet.val ∈ A
    rw [Equiv.symm_apply_apply]
    exact (hpart c).trans (hset c).symm
  rw [← Fintype.card_coe A, ← Fintype.card_coe B]
  apply Fintype.card_congr
  exact {
    toFun := fun F => ⟨e ⟨F.val, sub _ F.property⟩, (hmem _).2 F.property⟩
    invFun := fun P => ⟨(e.symm P.val).val, (hmem _).1 (by simp)⟩
    left_inv := fun F => Subtype.ext (by simp)
    right_inv := fun P => Subtype.ext (by
      change e (e.symm P.val) = P.val
      exact e.apply_symm_apply _) }

/-- **Counting Schreier sparse sets by partition numbers.** For every integer $n \ge 1$, the
number of Schreier sparse sets $F \subseteq \{1, \dots, n\}$ with $n \in F$ equals $p(n - 1)$,
the number of partitions of $n - 1$.

Source: Kevin Beanland and Hùng Việt Chu, "On Schreier-Type
Sets, Partitions, and Compositions", Corollary 3. -/
theorem schreierSparseCount_eq (n : ℕ) (hn : 1 ≤ n) :
    schreierSparseCount n = partitionCount (n - 1) := by
  obtain _ | u := n
  · omega
  rw [schreierSparseCount_eq_card_filter, partitionCount_eq_card, Nat.succ_sub_one,
    ← Fintype.card_coe (family (u + 1))]
  exact Fintype.card_congr ((Equiv.ofBijective _ (GapData.toSet_bijective u)).symm.trans
    (Equiv.ofBijective _ (GapData.toPartition_bijective u)))

/-! ### Refined Schreier sets with a given number of elements -/

/-- **Strong Schreier sets.** For a natural number $\ell$, a finite set $A$ of natural numbers is
*$\ell$-strong Schreier* if $\ell |A| + 1 \le a + \ell$ for every $a \in A$; equivalently, $A$ is
empty or $\min A \ge \ell |A| - \ell + 1$. -/
def IsStrongSchreier (l : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, l * A.card + 1 ≤ a + l

instance (l : ℕ) (A : Finset ℕ) : Decidable (IsStrongSchreier l A) := by
  unfold IsStrongSchreier; infer_instance

/-- **Partitions with a given number of parts, all at least a given size.** For natural numbers
$n$, $\ell$ and $k$, $|E_{n,\ell,k}|$ is the number of partitions of $n$ into exactly $k$ parts,
all of which are at least $\ell$. -/
def partitionMinPartExactCount (n l k : ℕ) : ℕ :=
  ((Nat.Partition.restricted n (fun x => l ≤ x)).filter
    (fun P => P.parts.card = k)).card

/-- **The refined Schreier family $F_{n,\ell}$.** For natural numbers $n$ and $\ell$, a finite
set $A$ of natural numbers belongs to $F_{n,\ell}$ if $n + 1$ is the largest element of $A$,
$A$ has at least three elements, $A$ is sparse and $\ell$-strong Schreier, and the two largest
elements $a < b$ of $A$ below $n + 1$ satisfy $n + 1 + a = 2b$. -/
def IsRefinedSchreier (n l : ℕ) (A : Finset ℕ) : Prop :=
  n + 1 ∈ A ∧ (∀ x ∈ A, x ≤ n + 1) ∧ 3 ≤ A.card ∧ IsSparse A ∧
    IsStrongSchreier l A ∧
      ∃ a ∈ A, ∃ b ∈ A, a < b ∧ b < n + 1 ∧
        (∀ x ∈ A, x ≤ b ∨ x = n + 1) ∧
          (∀ x ∈ A, x ≤ a ∨ x = b ∨ x = n + 1) ∧
            n + 1 + a = 2 * b

instance (n l : ℕ) (A : Finset ℕ) :
    Decidable (IsRefinedSchreier n l A) := by
  unfold IsRefinedSchreier; infer_instance

/-- **Refined Schreier sets with a given number of elements.** For natural numbers $n$ and
$\ell$, let $F_{n,\ell}$ be the family of finite sets $A$ of natural numbers such that $A$ has
largest element $n + 1$ and at least three elements, $A$ is sparse (the differences of
consecutive elements, in increasing order, are non-decreasing) and $\ell$-strong Schreier
($\ell|A| + 1 \le a + \ell$ for every $a \in A$), and the second and third largest elements
$b > a$ of $A$ satisfy $n + 1 + a = 2b$. For a natural number $k$, $|F_{n,\ell,k}|$ is the
number of sets in $F_{n,\ell}$ with exactly $k$ elements. -/
def refinedSchreierCardCount (n l k : ℕ) : ℕ :=
  ((Finset.Icc 0 (n + 1)).powerset.filter
    (fun A => IsRefinedSchreier n l A ∧ A.card = k)).card

-- The cardinality filter selects the refined sets of size `k`.
theorem refinedSchreierCardCount_eq_card_filter (n l k : ℕ) :
    refinedSchreierCardCount n l k = ((Finset.Icc 0 (n + 1)).powerset.filter
      fun A => IsRefinedSchreier n l A ∧ A.card = k).card := rfl

private theorem foldl_add_eq (a : ℕ) (ds : List ℕ) : ds.foldl (· + ·) a = a + ds.sum := by
  induction ds generalizing a with
  | nil => simp
  | cons d ds ih => simp [ih, Nat.add_assoc]

-- Two final gaps add two final points.
private theorem mem_points_append_pair {a d e x : ℕ} {ds : List ℕ} :
    x ∈ points a (ds ++ [d, e]) ↔
      x ∈ points a ds ∨ x = a + ds.sum + d ∨ x = a + ds.sum + d + e := by
  simp [points, List.scanl_append, foldl_add_eq]

private theorem sum_map_add (l : ℕ) (ds : List ℕ) :
    (ds.map (· + l)).sum = ds.sum + l * ds.length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.mul_succ]
    omega

-- A list with at least two entries ends with two entries.
private theorem exists_append_pair (xs : List ℕ) (h : 2 ≤ xs.length) :
    ∃ ys u v, xs = ys ++ [u, v] := by
  rcases hr : xs.reverse with _ | ⟨v, _ | ⟨u, rest⟩⟩
  · have := congrArg List.length hr
    rw [List.length_reverse] at this
    simp only [List.length_nil] at this
    omega
  · have := congrArg List.length hr
    rw [List.length_reverse] at this
    simp only [List.length_cons, List.length_nil] at this
    omega
  · refine ⟨rest.reverse, u, v, ?_⟩
    rw [← List.reverse_reverse xs, hr]
    simp

-- A refined set with `k + 1` elements starts at `l * k + 1 + extra`, and its gaps are `low`
-- followed by two equal largest gaps `top`; the partition has parts `low + l`, `top + l` and
-- `top + extra + l`.
private structure RefinedData (n l k : ℕ) where
  extra : ℕ
  top : ℕ
  low : List ℕ
  top_pos : 0 < top
  positive : ∀ d ∈ low, 0 < d
  ordered : low.Pairwise (· ≤ ·)
  le_top : ∀ d ∈ low, d ≤ top
  length : low.length + 2 = k
  total : l * k + extra + low.sum + 2 * top = n

private abbrev RefinedData.start {n l k : ℕ} (c : RefinedData n l k) := l * k + 1 + c.extra

private abbrev RefinedData.gaps {n l k : ℕ} (c : RefinedData n l k) := c.low ++ [c.top, c.top]

private theorem RefinedData.gaps_positive {n l k : ℕ} (c : RefinedData n l k) :
    ∀ d ∈ c.gaps, 0 < d := by
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact c.positive d hd
  · have : d = c.top := by simpa using hd
    exact this ▸ c.top_pos

private abbrev refinedFamily (n l k : ℕ) :=
  (Finset.Icc 0 (n + 1)).powerset.filter (fun A => IsRefinedSchreier n l A ∧ A.card = k)

private def RefinedData.toSet {n l k : ℕ} (c : RefinedData n l k) :
    refinedFamily n l (k + 1) := by
  let A := (points c.start c.gaps).toFinset
  have hstart : c.start = l * k + 1 + c.extra := rfl
  have hlen := c.length
  have hlast : c.start + c.low.sum + c.top + c.top = n + 1 := by
    have := c.total
    omega
  have hcard : A.card = k + 1 := by
    rw [List.toFinset_card_of_nodup (points_sorted c.start c.gaps_positive).sortedLT.nodup]
    simp [points, ← c.length]
  have hmem (x : ℕ) : x ∈ A ↔ x ∈ points c.start c.low ∨ x = c.start + c.low.sum + c.top ∨
      x = c.start + c.low.sum + c.top + c.top := by
    simp only [A, List.mem_toFinset]
    exact mem_points_append_pair
  have hs : c.start + c.low.sum ∈ points c.start c.low := (endpoints_mem _ _).2
  have htop := c.top_pos
  -- every point is at least the start, and the last three points are the largest
  have hbound (x : ℕ) (hx : x ∈ A) : c.start ≤ x ∧ (x ≤ c.start + c.low.sum ∨
      x = c.start + c.low.sum + c.top ∨ x = c.start + c.low.sum + c.top + c.top) := by
    rcases (hmem x).mp hx with hx | rfl | rfl
    · exact ⟨(mem_bounds hx).1, Or.inl (mem_bounds hx).2⟩
    · exact ⟨by omega, Or.inr (Or.inl rfl)⟩
    · exact ⟨by omega, Or.inr (Or.inr rfl)⟩
  refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hcard⟩⟩
  · intro x hx
    have := hbound x hx
    rw [Finset.mem_Icc]
    omega
  · exact (hmem _).mpr (Or.inr (Or.inr hlast.symm))
  · intro x hx
    have := hbound x hx
    omega
  · omega
  · refine (points_sparse_iff _ c.gaps_positive).mpr (List.pairwise_append.mpr
      ⟨c.ordered, by simp, fun a ha b hb => ?_⟩)
    have : b = c.top := by simpa using hb
    exact this ▸ c.le_top a ha
  · intro x hx
    have := (hbound x hx).1
    rw [hcard, Nat.mul_succ]
    omega
  · refine ⟨c.start + c.low.sum, (hmem _).mpr (Or.inl hs), c.start + c.low.sum + c.top,
      (hmem _).mpr (Or.inr (Or.inl rfl)), by omega, by omega, fun x hx => ?_, fun x hx => ?_,
      by omega⟩
    · have := hbound x hx
      omega
    · have := hbound x hx
      omega

private theorem RefinedData.toSet_bijective (n l k : ℕ) (hk : 2 ≤ k) :
    Function.Bijective (RefinedData.toSet (n := n) (l := l) (k := k)) := by
  constructor
  · intro c d h
    have sort_points (v : RefinedData n l k) : v.toSet.val.sort = points v.start v.gaps := by
      have hs := (points_sorted v.start v.gaps_positive).sortedLT
      exact (List.toFinset_sort _ hs.nodup).mpr hs.sortedLE.pairwise
    have he := congrArg (fun v : refinedFamily n l (k + 1) => v.val.sort) h
    simp only [sort_points] at he
    obtain ⟨hstart, hgaps⟩ := points_inj he
    obtain ⟨hlow, htop⟩ := List.append_inj' hgaps rfl
    have htop' : c.top = d.top := by simpa using htop
    have hextra : c.extra = d.extra := by
      simp only [RefinedData.start] at hstart
      omega
    cases c
    cases d
    simp_all
  · rintro ⟨A, hA⟩
    obtain ⟨-, ⟨hmax, hle, -, hsp, hstrong, a', ha', b, hb, hab, hbn, hb_top, ha_top, hrel⟩,
      hcard⟩ := Finset.mem_filter.mp hA
    have hs := A.sortedLT_sort.pairwise
    cases he : A.sort with
    | nil =>
      have hm : n + 1 ∈ A.sort := (Finset.mem_sort _).mpr hmax
      simp [he] at hm
    | cons a t =>
      rw [he] at hs
      obtain ⟨ds, hp, hds⟩ := exists_points a t hs
      have hlist := hds.trans he.symm
      have mem_iff (x : ℕ) : x ∈ points a ds ↔ x ∈ A := by simp [hlist]
      have hlen : ds.length + 1 = A.card := by
        simpa [points] using congrArg List.length hlist
      obtain ⟨low, d, e, rfl⟩ := exists_append_pair ds (by omega)
      have hd : 0 < d := hp d (by simp)
      have he' : 0 < e := hp e (by simp)
      have hord := (points_sparse_iff a hp).mp (by
        have heq : (points a (low ++ [d, e])).toFinset = A := by simp [hlist]
        exact heq ▸ hsp)
      obtain ⟨hlow_ord, hde, hcross⟩ := List.pairwise_append.mp hord
      have hmem (x : ℕ) : x ∈ A ↔ x ∈ points a low ∨ x = a + low.sum + d ∨
          x = a + low.sum + d + e := by
        rw [← mem_iff]
        exact mem_points_append_pair
      have hbound (x : ℕ) (hx : x ∈ A) : a ≤ x ∧ (x ≤ a + low.sum ∨
          x = a + low.sum + d ∨ x = a + low.sum + d + e) := by
        rcases (hmem x).mp hx with hx | rfl | rfl
        · exact ⟨(mem_bounds hx).1, Or.inl (mem_bounds hx).2⟩
        · exact ⟨by omega, Or.inr (Or.inl rfl)⟩
        · exact ⟨by omega, Or.inr (Or.inr rfl)⟩
      have hs_mem : a + low.sum ∈ A := (hmem _).mpr (Or.inl (endpoints_mem _ _).2)
      have hsd_mem : a + low.sum + d ∈ A := (hmem _).mpr (Or.inr (Or.inl rfl))
      have hsde_mem : a + low.sum + d + e ∈ A := (hmem _).mpr (Or.inr (Or.inr rfl))
      have h1 := hle _ hsde_mem
      have h2 := hbound _ hmax
      have h3 := hbound _ hb
      have h4 := hbound _ ha'
      have h5 := hb_top _ hsd_mem
      have h6 := ha_top _ hs_mem
      have ha_mem : a ∈ A := (mem_iff a).mp (endpoints_mem a _).1
      have h7 := hstrong a ha_mem
      rw [hcard, Nat.mul_succ] at h7
      have hlen' : low.length + 2 = k := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        omega
      -- the last two gaps are equal
      have hed : e = d := by omega
      subst hed
      let c : RefinedData n l k := {
        extra := a - (l * k + 1)
        top := e
        low := low
        top_pos := hd
        positive := fun x hx => hp x (by simp [hx])
        ordered := hlow_ord
        le_top := fun x hx => hcross x hx e (by simp)
        length := hlen'
        total := by omega }
      have hstart : c.start = a := by
        simp only [c, RefinedData.start]
        omega
      refine ⟨c, Subtype.ext ?_⟩
      change (points c.start (low ++ [e, e])).toFinset = A
      rw [hstart]
      simp [hlist]

private abbrev partFamily (n l k : ℕ) :=
  (Nat.Partition.restricted n (fun x => l + 1 ≤ x)).filter (fun P => P.parts.card = k)

private abbrev RefinedData.partsList {n l k : ℕ} (c : RefinedData n l k) : List ℕ :=
  c.low.map (· + l) ++ [c.top + l, c.top + c.extra + l]

private theorem RefinedData.partsList_sorted {n l k : ℕ} (c : RefinedData n l k) :
    c.partsList.Pairwise (· ≤ ·) := by
  refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr (c.ordered.imp (by omega)),
    by simp, fun x hx y hy => ?_⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  have := c.le_top z hz
  simp at hy
  omega

private def RefinedData.toPartition {n l k : ℕ} (c : RefinedData n l k) : partFamily n l k := by
  have hall : ∀ x ∈ c.partsList, l + 1 ≤ x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
      have := c.positive z hz
      omega
    · have := c.top_pos
      simp at hx
      omega
  have hsum : c.partsList.sum = n := by
    have := c.total
    have hmul : l * (c.low.length + 2) = l * k := congrArg (l * ·) c.length
    rw [Nat.mul_add] at hmul
    simp only [RefinedData.partsList, List.sum_append, sum_map_add, List.sum_cons, List.sum_nil]
    omega
  refine ⟨⟨c.partsList, fun hx => ?_, ?_⟩, ?_⟩
  · have := hall _ (Multiset.mem_coe.mp hx)
    omega
  · rw [Multiset.sum_coe]
    exact hsum
  · simp only [partFamily, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and,
      Multiset.mem_coe, Multiset.coe_card]
    refine ⟨hall, ?_⟩
    simpa using c.length

-- Subtracting the offset from each part can be undone when the parts exceed the offset.
private theorem unshift_parts {l : ℕ} {ps : List ℕ} (h : ∀ p ∈ ps, l + 1 ≤ p) :
    ((ps.map (· - l)).map (· + l)) = ps := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id ps]
  exact List.map_congr_left fun p hp => Nat.sub_add_cancel (Nat.le_of_succ_le (h p hp))

private theorem RefinedData.toPartition_bijective (n l k : ℕ) (hk : 2 ≤ k) :
    Function.Bijective (RefinedData.toPartition (n := n) (l := l) (k := k)) := by
  constructor
  · intro c d h
    have he : (c.partsList : Multiset ℕ) = d.partsList :=
      congrArg (fun v : partFamily n l k => v.val.parts) h
    have hl := (Multiset.coe_eq_coe.mp he).eq_of_pairwise' c.partsList_sorted d.partsList_sorted
    obtain ⟨hlow, htail⟩ := List.append_inj' hl rfl
    have hlow' : c.low = d.low := List.map_injective_iff.mpr (add_left_injective l) hlow
    simp only [List.cons.injEq, and_true] at htail
    have htop : c.top = d.top := by omega
    have hextra : c.extra = d.extra := by omega
    cases c
    cases d
    simp_all
  · rintro ⟨P, hP⟩
    simp only [partFamily, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
      true_and] at hP
    obtain ⟨hge, hcard⟩ := hP
    have hsorted : (P.parts.sort).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
    have hxsP : ((P.parts.sort : List ℕ) : Multiset ℕ) = P.parts := Multiset.sort_eq _ _
    have hlen : (P.parts.sort).length = k := by
      rw [Multiset.length_sort]
      exact hcard
    obtain ⟨ys, u, v, hdec⟩ := exists_append_pair P.parts.sort (by omega)
    have hmem (x : ℕ) (hx : x ∈ ys ++ [u, v]) : l + 1 ≤ x :=
      hge x ((Multiset.mem_sort _).mp (hdec ▸ hx))
    have hsum : ys.sum + u + v = n := by
      have := congrArg Multiset.sum hxsP
      rw [Multiset.sum_coe, P.parts_sum, hdec] at this
      simpa [Nat.add_assoc] using this
    rw [hdec] at hsorted hlen
    obtain ⟨hys, huv, hcross⟩ := List.pairwise_append.mp hsorted
    have huv' : u ≤ v := by simpa using huv
    have hyu (y : ℕ) (hy : y ∈ ys) : y ≤ u := hcross y hy u (by simp)
    have hyl (y : ℕ) (hy : y ∈ ys) : l + 1 ≤ y := hmem y (by simp [hy])
    have hul : l + 1 ≤ u := hmem u (by simp)
    have hback : (ys.map (· - l)).map (· + l) = ys := unshift_parts hyl
    have hsum' : (ys.map (· - l)).sum + l * ys.length = ys.sum := by
      have := sum_map_add l (ys.map (· - l))
      rw [hback, List.length_map] at this
      omega
    have hlen' : ys.length + 2 = k := by
      simpa using hlen
    refine ⟨{
      extra := v - u
      top := u - l
      low := ys.map (· - l)
      top_pos := by omega
      positive := ?_
      ordered := ?_
      le_top := ?_
      length := by simpa using hlen'
      total := ?_ }, ?_⟩
    · intro d hd
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hd
      have := hyl y hy
      omega
    · exact List.pairwise_map.mpr (hys.imp (fun h => Nat.sub_le_sub_right h l))
    · intro d hd
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hd
      exact Nat.sub_le_sub_right (hyu y hy) l
    · rw [← hlen', Nat.mul_add]
      omega
    · apply Subtype.ext
      apply Nat.Partition.ext
      change ((List.map (· + l) (List.map (· - l) ys) ++
        [u - l + l, u - l + (v - u) + l] : List ℕ) : Multiset ℕ) = P.parts
      rw [hback, ← hxsP, hdec]
      have h1 : u - l + l = u := by omega
      have h2 : u - l + (v - u) + l = v := by omega
      rw [h1, h2]

-- The source states the identity for `n ≥ ℓ + 1`; the bijection does not need this bound.
set_option linter.unusedVariables false in
/-- **Partitions with a fixed number of large parts and refined Schreier sets.** Let $n$,
$\ell$ and $k$ be natural numbers with $n \ge \ell + 1$ and $k \ge 2$. Let $F_{n,\ell}$ be the
family of finite sets $A$ of natural numbers such that $A$ has largest element $n + 1$ and at
least three elements, $A$ is sparse (the differences of consecutive elements, in increasing
order, are non-decreasing) and $\ell$-strong Schreier ($\ell|A| + 1 \le a + \ell$ for every
$a \in A$), and the second and third largest elements $b > a$ of $A$ satisfy
$n + 1 + a = 2b$. Then the number $|E_{n,\ell+1,k}|$ of partitions of $n$ into exactly $k$
parts, all at least $\ell + 1$, equals the number $|F_{n,\ell,k+1}|$ of sets in $F_{n,\ell}$
with exactly $k + 1$ elements.

Source: Kevin Beanland and Hùng Việt Chu, "On Schreier-Type
Sets, Partitions, and Compositions", Corollary 12. -/
theorem partitionMinPartExactCount_eq_refined (n l k : ℕ)
    (hn : l + 1 ≤ n) (hk : 2 ≤ k) :
    partitionMinPartExactCount n (l + 1) k =
      refinedSchreierCardCount n l (k + 1) := by
  rw [refinedSchreierCardCount_eq_card_filter]
  change (partFamily n l k).card = (refinedFamily n l (k + 1)).card
  rw [← Fintype.card_coe, ← Fintype.card_coe (refinedFamily n l (k + 1))]
  exact Fintype.card_congr
    ((Equiv.ofBijective _ (RefinedData.toPartition_bijective n l k hk)).symm.trans
      (Equiv.ofBijective _ (RefinedData.toSet_bijective n l k hk)))

/-! ### Total counts -/

/-- **Partitions with all parts at least a given size.** For natural numbers $n$ and $\ell$,
$|E_{n,\ell}|$ is the number of partitions of $n$ all of whose parts are at least $\ell$. -/
def partitionMinPartCount (n l : ℕ) : ℕ :=
  (Nat.Partition.restricted n (fun x => l ≤ x)).card

/-- **Refined Schreier count.** For natural numbers $n$ and $\ell$, $|F_{n,\ell}|$ is the number of
finite sets $A$ of natural numbers such that $n + 1 \in A$, every element of $A$ is at most
$n + 1$, $A$ has at least three elements, $A$ is sparse and $\ell$-strong Schreier, and the two
largest elements $a < b$ of $A$ below $n + 1$ satisfy $n + 1 + a = 2b$. Every such set is
contained in $\{0, \dots, n + 1\}$. -/
def refinedSchreierCount (n l : ℕ) : ℕ :=
  ((Finset.Icc 0 (n + 1)).powerset.filter
    (IsRefinedSchreier n l)).card

-- The total counts all refined sets in the interval, without a size constraint.
theorem refinedSchreierCount_eq_card_filter (n l : ℕ) :
    refinedSchreierCount n l = ((Finset.Icc 0 (n + 1)).powerset.filter
      (IsRefinedSchreier n l)).card := rfl

private theorem partitionMinPartExactCount_one (n l : ℕ) (hn : l + 1 ≤ n) :
    partitionMinPartExactCount n (l + 1) 1 = 1 := by
  have hp := Nat.Partition.indiscrete_parts (n := n) (by omega)
  have hf : partFamily n l 1 = {Nat.Partition.indiscrete n} := by
    ext P
    simp only [partFamily, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hcard⟩
      obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hcard
      have hsum := P.parts_sum
      rw [ha, Multiset.sum_singleton] at hsum
      exact Nat.Partition.ext (by rw [hp, ha, hsum])
    · rintro rfl
      simp [hp, hn]
  change (partFamily n l 1).card = 1
  rw [hf, Finset.card_singleton]

/-- **Partitions into large parts and the refined Schreier family.** Let $n$ and $\ell$ be
natural numbers with $n \ge \ell + 1$. Let $F_{n,\ell}$ be the family of finite sets $A$ of
natural numbers such that $A$ has largest element $n + 1$ and at least three elements, $A$ is
sparse (the differences of consecutive elements, in increasing order, are non-decreasing) and
$\ell$-strong Schreier ($\ell|A| + 1 \le a + \ell$ for every $a \in A$), and the second and
third largest elements $b > a$ of $A$ satisfy $n + 1 + a = 2b$. Then the number
$|E_{n,\ell+1}|$ of partitions of $n$ into parts that are all at least $\ell + 1$ equals
$|F_{n,\ell}| + 1$.

Source: Kevin Beanland and Hùng Việt Chu, "On Schreier-Type
Sets, Partitions, and Compositions", Corollary 13. -/
theorem partitionMinPartCount_eq_refined_add_one (n l : ℕ)
    (hn : l + 1 ≤ n) :
    partitionMinPartCount n (l + 1) = refinedSchreierCount n l + 1 := by
  have hp : partitionMinPartCount n (l + 1) =
      ∑ k ∈ insert 1 (Finset.Icc 2 (n + 1)), partitionMinPartExactCount n (l + 1) k := by
    unfold partitionMinPartCount
    refine Finset.card_eq_sum_card_fiberwise (f := fun P : Nat.Partition n => P.parts.card) ?_
    intro P _
    have hpos : 0 < P.parts.card := by
      apply Nat.pos_of_ne_zero
      intro hzero
      have hz := Multiset.card_eq_zero.mp hzero
      have hn0 : n ≠ 0 := by omega
      exact hn0 (by simpa [hz] using P.parts_sum.symm)
    have hle : P.parts.card ≤ n := by
      simpa [P.parts_sum] using Multiset.card_nsmul_le_sum (a := 1) (fun _ hx => P.parts_pos hx)
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hf : refinedSchreierCount n l =
      ∑ j ∈ Finset.Icc 3 (n + 2), refinedSchreierCardCount n l j := by
    rw [refinedSchreierCount_eq_card_filter]
    rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.Icc 3 (n + 2))]
    · simp only [refinedSchreierCardCount_eq_card_filter, Finset.filter_filter, and_comm]
    · intro A hA
      obtain ⟨hsub, href⟩ := Finset.mem_filter.mp hA
      refine Finset.mem_Icc.mpr ⟨href.2.2.1, ?_⟩
      simpa using Finset.card_le_card (Finset.mem_powerset.mp hsub)
  have hsum : (∑ k ∈ Finset.Icc 2 (n + 1), partitionMinPartExactCount n (l + 1) k) =
      ∑ j ∈ Finset.Icc 3 (n + 2), refinedSchreierCardCount n l j := by
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro a _ b _ h
      exact Nat.add_right_cancel h
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro k hk
      exact partitionMinPartExactCount_eq_refined n l k hn (Finset.mem_Icc.mp hk).1
  rw [hp, Finset.sum_insert (by simp), partitionMinPartExactCount_one n l hn, hsum, hf, add_comm]

/-! ### Strongly sparse sets and partitions into distinct parts -/

/-- **Number of strongly sparse strong Schreier sets with a given maximum.** For natural numbers
$n$ and $\ell$, $|A^s_{n,\ell}|$ is the number of sets $A \subseteq \{1, \dots, n\}$ with $n \in A$
that are strongly sparse, meaning that the differences between consecutive elements of $A$ in
increasing order are strictly increasing, and $\ell$-strong Schreier, meaning that every element
of $A$ is at least $\ell|A| - \ell + 1$. -/
def stronglySparseStrongCount (n l : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter (fun A => n ∈ A ∧
    IsStronglySparse A ∧ IsStrongSchreier l A)).card

/-- **Partitions into distinct parts at least $\ell$.** For natural numbers $n$ and $\ell$, let
$E^d_{n,\ell}$ be the set of partitions of $n$ into pairwise distinct parts, each at least
$\ell$. This is its number of elements $|E^d_{n,\ell}|$. -/
def partitionDistinctMinPartCount (n l : ℕ) : ℕ :=
  (Nat.Partition.restricted n (fun x => l ≤ x) ∩
    Nat.Partition.distincts n).card

/-- **One set below the first two-element maximum.** If `1 ≤ n ≤ l + 1`, the number of
strongly sparse `l`-strong Schreier sets with maximum `n` is one. -/
theorem stronglySparseStrongCount_eq_one (n l : ℕ) (hn : 1 ≤ n) (hle : n ≤ l + 1) :
    stronglySparseStrongCount n l = 1 := by
  -- The only such set is the singleton `{n}`.
  have hfamily : (Finset.Icc 1 n).powerset.filter (fun A => n ∈ A ∧
      IsStronglySparse A ∧ IsStrongSchreier l A) = {{n}} := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hnA, -, hstrong⟩
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hnA, fun a ha => ?_⟩
      by_contra hne
      have hcard : 2 ≤ A.card := Finset.one_lt_card.mpr ⟨a, ha, n, hnA, hne⟩
      have hmul := Nat.mul_le_mul_left l hcard
      have hmin := hstrong a ha
      have hmax := (Finset.mem_Icc.mp (hsub ha)).2
      omega
    · rintro rfl
      refine ⟨by simpa, Finset.mem_singleton_self _, ?_, ?_⟩
      · simpa [points] using (isStronglySparse_scanl_iff n (ds := []) (by simp)).mpr (by simp)
      · simp only [IsStrongSchreier, Finset.mem_singleton, Finset.card_singleton, mul_one]
        rintro _ rfl
        omega
  unfold stronglySparseStrongCount
  rw [hfamily, Finset.card_singleton]

private abbrev partSets (i l : ℕ) :=
  (Finset.Icc (l + 1) i).powerset.filter (fun S => ∑ x ∈ S, x = i)

/-- **Counting distinct-part partitions by sets of parts.** For natural numbers `i` and `l`, the
partitions of `i` into distinct parts at least `l + 1` correspond to subsets of the interval
`[l + 1, i]` whose elements sum to `i`. -/
theorem partitionDistinctMinPartCount_eq_card_powerset (i l : ℕ) :
    partitionDistinctMinPartCount i (l + 1) =
      ((Finset.Icc (l + 1) i).powerset.filter (fun S => ∑ x ∈ S, x = i)).card := by
  unfold partitionDistinctMinPartCount
  refine Finset.card_bij (fun P _ => P.parts.toFinset) ?_ ?_ ?_
  · intro P hP
    simp only [Nat.Partition.restricted, Nat.Partition.distincts, Finset.mem_inter,
      Finset.mem_filter, Finset.mem_univ, true_and] at hP
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro x hx
      have hx' := Multiset.mem_toFinset.mp hx
      exact Finset.mem_Icc.mpr ⟨hP.1 x hx', (Multiset.le_sum_of_mem hx').trans_eq P.parts_sum⟩
    · rw [Finset.sum_eq_multiset_sum, Multiset.map_id']
      change P.parts.dedup.sum = i
      rw [Multiset.dedup_eq_self.mpr hP.2, P.parts_sum]
  · intro P hP Q hQ h
    simp only [Finset.mem_inter, Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ,
      true_and] at hP hQ
    apply Nat.Partition.ext
    have hval : P.parts.dedup = Q.parts.dedup := congrArg Finset.val h
    simpa only [Multiset.dedup_eq_self.mpr hP.2, Multiset.dedup_eq_self.mpr hQ.2] using hval
  · intro S hS
    obtain ⟨hsub, hsum⟩ := Finset.mem_filter.mp hS
    have hlo (x : ℕ) (hx : x ∈ S) : l + 1 ≤ x :=
      (Finset.mem_Icc.mp (Finset.mem_powerset.mp hsub hx)).1
    let P : Nat.Partition i := ⟨S.val, fun {x} hx => Nat.zero_lt_of_lt (hlo x hx), by
      simpa only [Finset.sum_eq_multiset_sum, Multiset.map_id'] using hsum⟩
    refine ⟨P, ?_, Finset.val_toFinset _⟩
    simp only [Nat.Partition.restricted, Nat.Partition.distincts, Finset.mem_inter,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hlo, S.nodup⟩

private theorem partSets_le_of_mem_sort {i l : ℕ} {S : Finset ℕ} (hS : S ∈ partSets i l)
    {p : ℕ} (hp : p ∈ S.sort) : l + 1 ≤ p :=
  (Finset.mem_Icc.mp
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 ((Finset.mem_sort _).mp hp))).1

private theorem partSets_gaps_pos {i l : ℕ} {S : Finset ℕ} (hS : S ∈ partSets i l) :
    ∀ d ∈ S.sort.map (· - l), 0 < d := by
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  have := partSets_le_of_mem_sort hS hp
  omega

private theorem sum_sort (S : Finset ℕ) : S.sort.sum = ∑ x ∈ S, x := by
  rw [Finset.sum_eq_multiset_sum, Multiset.map_id', ← Multiset.sum_coe]
  exact congrArg Multiset.sum (Finset.sort_eq _ _)

/-- **Strongly sparse strong Schreier sets and partitions into distinct parts.** For all natural
numbers $n \ge 1$ and $\ell \ge 0$, the number $|A^s_{n,\ell}|$ of strongly sparse $\ell$-strong
Schreier sets $A \subseteq \{1, \dots, n\}$ with $n \in A$ equals
$\sum_{i=0}^{n-1} |E^d_{i,\ell+1}|$, where $|E^d_{i,\ell+1}|$ is the number of partitions of $i$
into distinct parts that are all at least $\ell + 1$ (so $|E^d_{0,\ell+1}| = 1$). Here $A$ is
strongly sparse when the differences between consecutive elements of $A$, listed in increasing
order, are strictly increasing, and $\ell$-strong Schreier when every element of $A$ is at least
$\ell|A| - \ell + 1$.

Source: Kevin Beanland and Hùng Việt Chu, "On Schreier-Type
Sets, Partitions, and Compositions", Theorem 6. -/
theorem stronglySparseStrongCount_eq_sum (n l : ℕ)
    (hn : 1 ≤ n) :
    stronglySparseStrongCount n l =
      ∑ i ∈ Finset.range n, partitionDistinctMinPartCount i (l + 1) := by
  simp_rw [partitionDistinctMinPartCount_eq_card_powerset]
  by_cases hsmall : n ≤ l + 1
  · rw [stronglySparseStrongCount_eq_one n l hn hsmall]
    symm
    rw [Finset.sum_eq_single 0]
    · rw [Finset.Icc_eq_empty_of_lt (Nat.zero_lt_succ l), Finset.powerset_empty,
        Finset.filter_singleton]
      simp
    · intro i hi hi0
      have hlt := (Finset.mem_range.mp hi).trans_le hsmall
      simp [Finset.Icc_eq_empty_of_lt hlt, Finset.powerset_empty, hi0.symm]
    · exact fun h => (h (Finset.mem_range.mpr hn)).elim
  let family := (Finset.Icc 1 n).powerset.filter (fun A => n ∈ A ∧
    IsStronglySparse A ∧ IsStrongSchreier l A)
  let parts := (Finset.range n).sigma (fun i => partSets i l)
  change family.card = ∑ i ∈ Finset.range n, (partSets i l).card
  rw [← Finset.card_sigma]
  symm
  change parts.card = family.card
  refine Finset.card_bij (fun p _ =>
    (points (n - (p.2.sort.map (· - l)).sum) (p.2.sort.map (· - l))).toFinset) ?_ ?_ ?_
  · rintro ⟨i, S⟩ hS
    obtain ⟨hi, hs⟩ := Finset.mem_sigma.mp hS
    let ds := S.sort.map (· - l)
    have hshift : ds.map (· + l) = S.sort := unshift_parts fun _ => partSets_le_of_mem_sort hs
    have hsum : ∑ p ∈ S, p = i := (Finset.mem_filter.mp hs).2
    have hmass : ds.sum + l * ds.length = i := by rw [← sum_map_add, hshift, sum_sort, hsum]
    have hlt : i < n := Finset.mem_range.mp hi
    have hpos : ∀ d ∈ ds, 0 < d := partSets_gaps_pos hs
    have hord : ds.Pairwise (· < ·) := by
      apply List.pairwise_map.mpr
      refine S.sortedLT_sort.pairwise.imp_of_mem ?_
      intro p q hp _ hpq
      have := partSets_le_of_mem_sort hs hp
      omega
    let a := n - ds.sum
    have ha : l * ds.length + 1 ≤ a := by dsimp [a]; omega
    have hlast : a + ds.sum = n := by dsimp [a]; omega
    have hcard : (points a ds).toFinset.card = ds.length + 1 := by
      rw [List.toFinset_card_of_nodup (points_sorted a hpos).sortedLT.nodup]
      simp [points]
    change (points a ds).toFinset ∈ family
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_,
      (isStronglySparse_scanl_iff a hpos).2 hord, ?_⟩
    · intro x hx
      obtain ⟨hmin, hmax⟩ := mem_bounds (a := a) (ds := ds) (List.mem_toFinset.mp hx)
      exact Finset.mem_Icc.mpr ⟨by omega, hmax.trans_eq hlast⟩
    · rw [← hlast, List.mem_toFinset]
      exact (endpoints_mem a ds).2
    · intro x hx
      have := (mem_bounds (a := a) (ds := ds) (List.mem_toFinset.mp hx)).1
      rw [hcard, Nat.mul_succ]
      omega
  · rintro ⟨i, S⟩ hS ⟨j, T⟩ hT heq
    obtain ⟨-, hs⟩ := Finset.mem_sigma.mp hS
    obtain ⟨-, ht⟩ := Finset.mem_sigma.mp hT
    have sorted {U : Finset ℕ} {v : ℕ} (hu : U ∈ partSets v l) :
        (points (n - (U.sort.map (· - l)).sum) (U.sort.map (· - l))).toFinset.sort =
          points (n - (U.sort.map (· - l)).sum) (U.sort.map (· - l)) := by
      have h := (points_sorted (n - (U.sort.map (· - l)).sum) (partSets_gaps_pos hu)).sortedLT
      exact (List.toFinset_sort _ h.nodup).2 h.sortedLE.pairwise
    have hpoints := congrArg (fun A : Finset ℕ => A.sort) heq
    change _ = _ at hpoints
    rw [sorted hs, sorted ht] at hpoints
    have hsort := congrArg (List.map (· + l)) (points_inj hpoints).2
    rw [unshift_parts (fun _ => partSets_le_of_mem_sort hs),
      unshift_parts (fun _ => partSets_le_of_mem_sort ht)] at hsort
    have hST : S = T := by simpa using congrArg List.toFinset hsort
    subst T
    have hij : i = j := ((Finset.mem_filter.mp hs).2).symm.trans (Finset.mem_filter.mp ht).2
    subst j
    rfl
  · intro A hA
    obtain ⟨hsub, hmax, hsp, hstrong⟩ := Finset.mem_filter.mp hA
    have hs := A.sortedLT_sort.pairwise
    cases he : A.sort with
    | nil =>
      have hm : n ∈ A.sort := (Finset.mem_sort _).mpr hmax
      simp [he] at hm
    | cons a t =>
      rw [he] at hs
      obtain ⟨ds, hpos, hds⟩ := exists_points a t hs
      have hlist := hds.trans he.symm
      have hset : (points a ds).toFinset = A := by simp [hlist]
      have hlen : ds.length + 1 = A.card := by
        simpa [points] using congrArg List.length hlist
      have ha := hstrong a (hset ▸ List.mem_toFinset.mpr (endpoints_mem a ds).1)
      rw [← hlen, Nat.mul_succ] at ha
      have hupper := (Finset.mem_Icc.mp (Finset.mem_powerset.mp hsub
        (hset ▸ List.mem_toFinset.mpr (endpoints_mem a ds).2))).2
      have hlower := (mem_bounds (a := a) (ds := ds)
        (List.mem_toFinset.mp (hset.symm ▸ hmax))).2
      have hmass : (ds.map (· + l)).sum < n := by rw [sum_map_add]; omega
      let ps := ds.map (· + l)
      have hps : ps.Pairwise (· < ·) :=
        ((isStronglySparse_scanl_iff a hpos).1 (hset.symm ▸ hsp)).map _
          (fun _ _ h => Nat.add_lt_add_right h _)
      let S := ps.toFinset
      have hsSort : S.sort = ps :=
        (List.toFinset_sort _ hps.sortedLT.nodup).2 hps.sortedLT.sortedLE.pairwise
      have hback : S.sort.map (· - l) = ds := by simp [hsSort, ps, List.map_map, Function.comp_def]
      have hstart : n - ds.sum = a := by omega
      refine ⟨⟨ps.sum, S⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hmass, ?_⟩, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
        · intro p hp
          have hp' := List.mem_toFinset.mp hp
          refine Finset.mem_Icc.mpr ⟨?_, List.le_sum_of_mem hp'⟩
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp'
          have := hpos d hd
          omega
        · rw [← sum_sort, hsSort]
      · change (points (n - (S.sort.map (· - l)).sum) (S.sort.map (· - l))).toFinset = A
        rw [hback, hstart, hset]

/-! ### Sparse strong Schreier sets and partitions avoiding small parts -/

/-- **Number of sparse strong Schreier sets with maximum $n$.** For natural numbers $n$ and
$\ell$, $|A_{n,\ell}|$ is the number of sets $A \subseteq \{1, \dots, n\}$ with $n \in A$ that
are sparse and $\ell$-strong Schreier. -/
def sparseStrongCount (n l : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter (fun A => n ∈ A ∧
    IsSparse A ∧ IsStrongSchreier l A)).card

/-- **Partitions avoiding parts from 2 up to a bound.** For natural numbers $n$ and $\ell$,
$|G_{n,\ell}|$ is the number of partitions of $n$ none of whose parts lies in
$\{2, \dots, \ell\}$. -/
def partitionNoSmallPartCount (n l : ℕ) : ℕ :=
  (Nat.Partition.restricted n (fun x => ¬ (2 ≤ x ∧ x ≤ l))).card

private theorem shiftGap_up_down (t : ℕ) (xs : List ℕ) :
    ((xs.map (· + t)).map (· - t)) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, Nat.add_sub_cancel, ih]

private theorem GapData.eq_of_ones_gaps {u : ℕ} {c d : GapData u}
    (hk : c.ones = d.ones) (hg : c.gaps = d.gaps) : c = d := by
  cases c
  cases d
  simp_all

-- Transfer t units from the padding into every gap. The ordinary partition
-- bijection adds one more unit, so the resulting non-one parts exceed t + 1.
private def GapData.shiftOut {u : ℕ} (t : ℕ)
    (c : {v : GapData u // t * v.gaps.length ≤ v.ones}) :
    {v : GapData u // ∀ d ∈ v.gaps, t < d} := by
  refine ⟨⟨c.val.ones - t * c.val.gaps.length, c.val.gaps.map (· + t), ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    have := c.val.positive d hd
    omega
  · exact c.val.ordered.map (· + t) (fun _ _ h => Nat.add_le_add_right h t)
  · simp only [List.length_map, sum_map_add]
    have := c.property
    have := c.val.total
    omega
  · intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    have := c.val.positive d hd
    omega

private def GapData.shiftIn {u : ℕ} (t : ℕ)
    (c : {v : GapData u // ∀ d ∈ v.gaps, t < d}) :
    {v : GapData u // t * v.gaps.length ≤ v.ones} := by
  have hsum := sum_map_add t (c.val.gaps.map (· - t))
  rw [unshift_parts (fun x hx => Nat.add_one_le_of_lt (c.property x hx)), List.length_map] at hsum
  refine ⟨⟨c.val.ones + t * c.val.gaps.length, c.val.gaps.map (· - t), ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact Nat.sub_pos_of_lt (c.property d hd)
  · exact c.val.ordered.map (· - t) (fun _ _ h => Nat.sub_le_sub_right h t)
  · simp only [List.length_map]
    have := c.val.total
    omega
  · change t * (c.val.gaps.map (· - t)).length ≤ c.val.ones + t * c.val.gaps.length
    simp

private def GapData.shiftEquiv (u t : ℕ) :
    {v : GapData u // t * v.gaps.length ≤ v.ones} ≃
      {v : GapData u // ∀ d ∈ v.gaps, t < d} where
  toFun := GapData.shiftOut t
  invFun := GapData.shiftIn t
  left_inv c := by
    apply Subtype.ext
    apply GapData.eq_of_ones_gaps
    · change (c.val.ones - t * c.val.gaps.length) +
          t * (c.val.gaps.map (· + t)).length = c.val.ones
      simpa only [List.length_map] using Nat.sub_add_cancel c.property
    · exact shiftGap_up_down t c.val.gaps
  right_inv c := by
    apply Subtype.ext
    apply GapData.eq_of_ones_gaps
    · change (c.val.ones + t * c.val.gaps.length) -
          t * (c.val.gaps.map (· - t)).length = c.val.ones
      simp
    · exact unshift_parts (fun x hx => Nat.add_one_le_of_lt (c.property x hx))

private theorem GapData.noSmall_iff {u t : ℕ} (c : GapData u) :
    c.toPartition ∈ Nat.Partition.restricted u (fun x => ¬ (2 ≤ x ∧ x ≤ t + 1)) ↔
      ∀ d ∈ c.gaps, t < d := by
  classical
  simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
  change (∀ x ∈ partList c.ones c.gaps, ¬ (2 ≤ x ∧ x ≤ t + 1)) ↔ _
  constructor
  · intro h d hd
    have hpos := c.positive d hd
    have hpart : d.succ ∈ partList c.ones c.gaps :=
      List.mem_append.mpr (.inr (List.mem_map.mpr ⟨d, hd, rfl⟩))
    have := h _ hpart
    omega
  · intro h x hx
    rcases List.mem_append.mp hx with hx | hx
    · have := List.eq_of_mem_replicate hx
      omega
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
      have := h d hd
      omega

private abbrev strongFamily (n l : ℕ) :=
  (Finset.Icc 1 n).powerset.filter (fun A => n ∈ A ∧ IsSparse A ∧ IsStrongSchreier l A)

private theorem partitionPart_le_of_mem_sort {i l : ℕ} {P : Nat.Partition i}
    (hP : P ∈ Nat.Partition.restricted i (fun x => l + 1 ≤ x)) {x : ℕ}
    (hx : x ∈ P.parts.sort) : l + 1 ≤ x :=
  (Finset.mem_filter.mp hP).2 x ((Multiset.mem_sort _).mp hx)

private theorem partitionGaps_pos {i l : ℕ} {P : Nat.Partition i}
    (hP : P ∈ Nat.Partition.restricted i (fun x => l + 1 ≤ x)) :
    ∀ d ∈ P.parts.sort.map (· - l), 0 < d := by
  intro d hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  have := partitionPart_le_of_mem_sort hP hx
  omega

-- For a partition of `i < n` whose parts are at least `l + 1`, subtracting `l` from each sorted
-- part gives the gaps of a set ending at `n`.
private def partitionPoints (n l : ℕ) {i : ℕ} (P : Nat.Partition i) : List ℕ :=
  let ds := P.parts.sort.map (· - l)
  points (n - ds.sum) ds

/-- **Sparse strong Schreier sets as a sum of partition counts.** For every integer $n \ge 1$
 and every natural number $\ell$, the number of sparse $\ell$-strong Schreier sets
$A \subseteq \{1, \dots, n\}$ with $n \in A$ equals $\sum_{i=0}^{n-1} |E_{i,\ell+1}|$, where
$|E_{i,\ell+1}|$ is the number of partitions of $i$ into parts that are all at least $\ell + 1$.

The bijection adds $\ell$ to each consecutive gap. It retains repeated gaps as repeated
parts, and the singleton $\{n\}$ gives the empty partition.

Source: Kevin Beanland and Hùng Việt Chu, *On Schreier-Type Sets, Partitions, and Compositions*,
Journal of Integer Sequences 27 (2024), Article 24.4.4, Theorem 6, equation (3). -/
theorem sparseStrongCount_eq_sum (n l : ℕ) (hn : 1 ≤ n) :
    sparseStrongCount n l =
      ∑ i ∈ Finset.range n, partitionMinPartCount i (l + 1) := by
  classical
  change (strongFamily n l).card =
    ∑ i ∈ Finset.range n, (Nat.Partition.restricted i (fun x => l + 1 ≤ x)).card
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun p _ => (partitionPoints n l p.2).toFinset) ?_ ?_ ?_
  · rintro ⟨i, P⟩ hP
    obtain ⟨hi, hp⟩ := Finset.mem_sigma.mp hP
    let ds := P.parts.sort.map (· - l)
    have hshift : ds.map (· + l) = P.parts.sort :=
      unshift_parts fun _ hx => partitionPart_le_of_mem_sort hp hx
    have hsort : (↑P.parts.sort : Multiset ℕ) = P.parts := by simp
    have hsum : P.parts.sort.sum = i := by
      simpa only [Multiset.sum_coe] using (congrArg Multiset.sum hsort).trans P.parts_sum
    have hmass : ds.sum + l * ds.length = i := by
      rw [← sum_map_add, hshift, hsum]
    have hi' : i < n := Finset.mem_range.mp hi
    have hpos : ∀ d ∈ ds, 0 < d := partitionGaps_pos hp
    have hord : ds.Pairwise (· ≤ ·) :=
      (Multiset.pairwise_sort _ _).map _ (fun _ _ hab => Nat.sub_le_sub_right hab l)
    let a := n - ds.sum
    have ha : l * ds.length + 1 ≤ a := by dsimp [a]; omega
    have hlast : a + ds.sum = n := by dsimp [a]; omega
    have hcard : (points a ds).toFinset.card = ds.length + 1 := by
      rw [List.toFinset_card_of_nodup (points_sorted a hpos).sortedLT.nodup]
      simp [points]
    change (points a ds).toFinset ∈ strongFamily n l
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_,
      (points_sparse_iff a hpos).2 hord, ?_⟩
    · intro x hx
      obtain ⟨hxlo, hxhi⟩ := mem_bounds (a := a) (ds := ds) (List.mem_toFinset.mp hx)
      exact Finset.mem_Icc.mpr ⟨by omega, hxhi.trans_eq hlast⟩
    · rw [← hlast, List.mem_toFinset]
      exact (endpoints_mem a ds).2
    · intro x hx
      have := (mem_bounds (a := a) (ds := ds) (List.mem_toFinset.mp hx)).1
      rw [hcard, Nat.mul_succ]
      omega
  · rintro ⟨i, P⟩ hP ⟨j, Q⟩ hQ heq
    obtain ⟨-, hp⟩ := Finset.mem_sigma.mp hP
    obtain ⟨-, hq⟩ := Finset.mem_sigma.mp hQ
    have sorted {k : ℕ} {R : Nat.Partition k}
        (hr : R ∈ Nat.Partition.restricted k (fun x => l + 1 ≤ x)) :
        (partitionPoints n l R).toFinset.sort = partitionPoints n l R := by
      have hs := (points_sorted (n - (R.parts.sort.map (· - l)).sum)
        (partitionGaps_pos hr)).sortedLT
      exact (List.toFinset_sort _ hs.nodup).2 hs.sortedLE.pairwise
    have hpoints := congrArg (fun A : Finset ℕ => A.sort) heq
    change (partitionPoints n l P).toFinset.sort = (partitionPoints n l Q).toFinset.sort at hpoints
    rw [sorted hp, sorted hq] at hpoints
    have hg := congrArg (List.map (· + l)) (points_inj hpoints).2
    rw [unshift_parts (fun _ => partitionPart_le_of_mem_sort hp),
      unshift_parts (fun _ => partitionPart_le_of_mem_sort hq)] at hg
    have hparts : P.parts = Q.parts := by
      simpa using congrArg (fun xs : List ℕ => (xs : Multiset ℕ)) hg
    have hij : i = j := P.parts_sum.symm.trans ((congrArg Multiset.sum hparts).trans Q.parts_sum)
    subst j
    obtain rfl : P = Q := Nat.Partition.ext hparts
    rfl
  · intro A hA
    obtain ⟨hsub, hnA, hsp, hstrong⟩ := Finset.mem_filter.mp hA
    have hs := A.sortedLT_sort.pairwise
    cases he : A.sort with
    | nil =>
      have hm : n ∈ A.sort := (Finset.mem_sort _).mpr hnA
      simp [he] at hm
    | cons a t =>
      rw [he] at hs
      obtain ⟨ds, hpos, hds⟩ := exists_points a t hs
      have hlist := hds.trans he.symm
      have hset : (points a ds).toFinset = A := by simp [hlist]
      have hlen : ds.length + 1 = A.card := by
        simpa [points] using congrArg List.length hlist
      have ha := hstrong a (hset ▸ List.mem_toFinset.mpr (endpoints_mem a ds).1)
      rw [← hlen, Nat.mul_succ] at ha
      have hupper := (Finset.mem_Icc.mp (Finset.mem_powerset.mp hsub
        (hset ▸ List.mem_toFinset.mpr (endpoints_mem a ds).2))).2
      have hlower := (mem_bounds (a := a) (ds := ds)
        (List.mem_toFinset.mp (hset.symm ▸ hnA))).2
      let ps := ds.map (· + l)
      have hmass : ps.sum < n := by
        have hle : ps.sum ≤ n - 1 := by
          dsimp [ps]
          rw [sum_map_add]
          omega
        exact hle.trans_lt (Nat.sub_lt hn (by decide))
      let P : Nat.Partition ps.sum :=
        { parts := ps
          parts_pos := by
            intro x hx
            change x ∈ ps at hx
            obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
            exact (hpos d hd).trans_le (Nat.le_add_right _ _)
          parts_sum := Multiset.sum_coe _ }
      have hps : ps.Pairwise (· ≤ ·) :=
        ((points_sparse_iff a hpos).1 (hset.symm ▸ hsp)).map _
          (fun _ _ h => Nat.add_le_add_right h _)
      have hsort : P.parts.sort = ps := by
        have hms : (↑P.parts.sort : Multiset ℕ) = (↑ps : Multiset ℕ) :=
          Multiset.sort_eq P.parts (· ≤ ·)
        exact (Multiset.coe_eq_coe.mp hms).eq_of_pairwise' (Multiset.pairwise_sort _ _) hps
      have hback : P.parts.sort.map (· - l) = ds := by
        simp [hsort, ps, List.map_map, Function.comp_def]
      have hstart : n - ds.sum = a := by omega
      refine ⟨⟨ps.sum, P⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hmass, ?_⟩, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro x hx
        change x ∈ ps at hx
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
        have := hpos d hd
        omega
      · change (partitionPoints n l P).toFinset = A
        simpa [partitionPoints, hback, hstart] using hset

private theorem strongFamily_sub {u t : ℕ} {F : Finset ℕ}
    (hF : F ∈ strongFamily (u + 1) (t + 1)) : F ∈ family (u + 1) := by
  obtain ⟨hsub, hmax, hsp, hstrong⟩ := Finset.mem_filter.mp hF
  refine Finset.mem_filter.mpr ⟨hsub, ?_, hsp, hmax⟩
  intro x hx
  have h := hstrong x hx
  have hc : 1 ≤ F.card := Finset.card_pos.mpr ⟨_, hmax⟩
  have ht : t ≤ t * F.card := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left t hc
  simp only [Nat.add_mul, Nat.one_mul] at h
  omega

private theorem GapData.strong_iff {u t : ℕ} (c : GapData u) :
    c.toSet.val ∈ strongFamily (u + 1) (t + 1) ↔ t * c.gaps.length ≤ c.ones := by
  have hcard : c.toSet.val.card = c.gaps.length + 1 := by
    change (points c.start c.gaps).toFinset.card = _
    rw [List.toFinset_card_of_nodup (points_sorted c.start c.positive).sortedLT.nodup]
    simp [points]
  have hmin : c.start ∈ c.toSet.val := List.mem_toFinset.mpr (endpoints_mem _ _).1
  have hlow (x : ℕ) (hx : x ∈ c.toSet.val) : c.start ≤ x :=
    (mem_bounds (List.mem_toFinset.mp hx)).1
  have harith : (t + 1) * c.toSet.val.card + 1 ≤ c.start + (t + 1) ↔
      t * c.gaps.length ≤ c.ones := by
    simp only [hcard, GapData.start, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
    omega
  have hbase := Finset.mem_filter.mp c.toSet.property
  constructor
  · intro h
    exact harith.mp ((Finset.mem_filter.mp h).2.2.2 _ hmin)
  · intro h
    exact Finset.mem_filter.mpr ⟨hbase.1, hbase.2.2.2, hbase.2.2.1,
      fun x hx => (harith.mpr h).trans (Nat.add_le_add_right (hlow x hx) _)⟩

private noncomputable def GapData.strongSetEquiv (u t : ℕ) :
    {v : GapData u // t * v.gaps.length ≤ v.ones} ≃ strongFamily (u + 1) (t + 1) :=
  ((Equiv.ofBijective _ (GapData.toSet_bijective u)).subtypeEquiv
    (q := fun F => F.val ∈ strongFamily (u + 1) (t + 1))
    (fun c => (GapData.strong_iff (t := t) c).symm)).trans
    (Equiv.subtypeSubtypeEquivSubtype strongFamily_sub)

private noncomputable def GapData.noSmallEquiv (u t : ℕ) :
    {v : GapData u // ∀ d ∈ v.gaps, t < d} ≃
      (Nat.Partition.restricted u (fun x => ¬ (2 ≤ x ∧ x ≤ t + 1))) :=
  (Equiv.ofBijective _ (GapData.toPartition_bijective u)).subtypeEquiv
    fun c => (GapData.noSmall_iff (t := t) c).symm

/-- **Sparse strong Schreier sets and partitions avoiding small parts.** For all integers
$n \ge 1$ and $\ell \ge 1$, the number of sparse $\ell$-strong Schreier sets
$A \subseteq \{1, \dots, n\}$ with $n \in A$ equals the number of partitions of $n - 1$ with no
part in $\{2, \dots, \ell\}$.

The identity fails at $\ell = 0$; the paper's $\mathbb{N}$ is the positive integers.

Source: Kevin Beanland and Hùng Việt Chu, "On Schreier-Type
Sets, Partitions, and Compositions", Theorem 7. -/
theorem sparseStrongCount_eq_noSmall (n l : ℕ) (hn : 1 ≤ n)
    (hl : 1 ≤ l) :
    sparseStrongCount n l = partitionNoSmallPartCount (n - 1) l := by
  obtain _ | u := n
  · omega
  obtain _ | t := l
  · omega
  let A := strongFamily (u + 1) (t + 1)
  let B := Nat.Partition.restricted u (fun x => ¬ (2 ≤ x ∧ x ≤ t + 1))
  change A.card = B.card
  rw [← Fintype.card_coe A, ← Fintype.card_coe B]
  exact Fintype.card_congr (((GapData.strongSetEquiv u t).symm.trans
    (GapData.shiftEquiv u t)).trans (GapData.noSmallEquiv u t))

end MathlibExt.Combinatorics.Enumerative.SchreierTypeSetsWanted
