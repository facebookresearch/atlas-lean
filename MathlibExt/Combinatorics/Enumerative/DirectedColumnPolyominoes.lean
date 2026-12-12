/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Avoid2313124
-- Compare the first-column count with the existing least-entry decomposition.
import all MathlibExt.Combinatorics.Enumerative.Avoid2313124
import Mathlib.Data.Int.Interval
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Basic.Finite.Prod
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.NormNum

/-!
# First-column decomposition of directed column-convex polyominoes

The first column is a nonempty interval at the origin. If a second column is present,
its bottom attaches to one of the cells of the first column. Removing the first column and
translating leaves another directed column-convex polyomino. The resulting recurrence
is also the recurrence by position of the least entry in the avoiding permutations. We
obtain existence of an equivalence from this count, rather than implementing the
label-reading algorithm.

See [Gil, Xu and Zhu, Proposition 12,
pp. 17–18](https://math.colgate.edu/~integers/z79/z79.pdf#page=17).
-/

namespace MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

@[expose] public section

/-- A directed column-convex polyomino, as a finite set of
unit cells `(x, y) ∈ ℤ × ℤ` translated so that its source
cell is the origin: it contains `(0, 0)`, every other cell
has its south or west neighbour in the set (so it is built
from `(0, 0)` by adding cells on the right or on top of
existing cells), and every column is contiguous. Its area is
its cardinality.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Section 5.1. -/
def IsDCCPolyomino (S : Finset (ℤ × ℤ)) : Prop :=
  (0, 0) ∈ S ∧ (∀ c ∈ S, c ≠ (0, 0) → (c.1, c.2 - 1) ∈ S ∨ (c.1 - 1, c.2) ∈ S) ∧
    ∀ c ∈ S, ∀ d ∈ S, c.1 = d.1 → ∀ y : ℤ, c.2 ≤ y → y ≤ d.2 → (c.1, y) ∈ S

end

namespace FirstColumn

open Finset

private abbrev Cell := ℤ × ℤ
private abbrev Shape (n : ℕ) := {S : Finset Cell // IsDCCPolyomino S ∧ S.card = n + 1}

-- A predecessor lowers the coordinate sum. Finiteness rules out a stray component
-- with a negative coordinate: a minimum bad cell would have a still smaller bad predecessor.
private lemma nonneg {S : Finset Cell} (hs : IsDCCPolyomino S) {c} (hc : c ∈ S) :
    0 ≤ c.1 ∧ 0 ≤ c.2 := by
  by_contra bad
  let B := S.filter fun p => ¬ (0 ≤ p.1 ∧ 0 ≤ p.2)
  obtain ⟨⟨x, y⟩, hmem, hmin⟩ := B.exists_min_image (fun p => p.1 + p.2)
    ⟨c, mem_filter.mpr ⟨hc, bad⟩⟩
  obtain ⟨hin, hbad⟩ := mem_filter.mp hmem
  have hn : (x, y) ≠ (0, 0) := by rintro ⟨⟩; exact hbad ⟨le_rfl, le_rfl⟩
  rcases hs.2.1 (x, y) hin hn with h | h
  · have z := hmin (x, y - 1) (mem_filter.mpr ⟨h, by dsimp at *; omega⟩)
    dsimp at z; omega
  · have z := hmin (x - 1, y) (mem_filter.mpr ⟨h, by dsimp at *; omega⟩)
    dsimp at z; omega

private def col (h : ℕ) : Finset Cell := {0} ×ˢ Ico 0 (h : ℤ)

private lemma in_col {x y : ℤ} {h : ℕ} : (x, y) ∈ col h ↔ x = 0 ∧ 0 ≤ y ∧ y < h := by
  simp [col]; grind

private lemma col_card (h : ℕ) : (col h).card = h := by simp [col]

private lemma valid_col {h : ℕ} (hh : 0 < h) : IsDCCPolyomino (col h) := by
  refine ⟨in_col.mpr ⟨rfl, le_rfl, by exact_mod_cast hh⟩, ?_, ?_⟩
  · rintro ⟨x, y⟩ hc hn
    obtain ⟨rfl, hy, hy'⟩ := in_col.mp hc
    left; apply in_col.mpr; simp only [true_and]; have : y ≠ 0 := by simpa using hn
    exact ⟨by omega, by omega⟩
  · rintro ⟨x, y⟩ hc ⟨x', z⟩ hd rfl t ht ht'
    exact in_col.mpr ⟨(in_col.mp hc).1, (in_col.mp hc).2.1.trans ht,
      ht'.trans_lt (in_col.mp hd).2.2⟩

private def shift (b : ℤ) : Cell ≃ Cell where
  toFun p := (p.1 + 1, p.2 + b)
  invFun p := (p.1 - 1, p.2 - b)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

private def glue (h : ℕ) (b : ℤ) (T : Finset Cell) := col h ∪ T.map (shift b).toEmbedding

private lemma in_tail {T : Finset Cell} {b x y : ℤ} :
    (x, y) ∈ T.map (shift b).toEmbedding ↔ (x - 1, y - b) ∈ T := by
  rw [mem_map_equiv]; rfl

private lemma in_glue {T : Finset Cell} {b x y : ℤ} {h : ℕ} :
    (x, y) ∈ glue h b T ↔ (x = 0 ∧ 0 ≤ y ∧ y < h) ∨ (x - 1, y - b) ∈ T := by
  rw [glue, mem_union, in_col, in_tail]

private lemma valid_glue {T : Finset Cell} (ht : IsDCCPolyomino T) {h : ℕ} (b : Fin h) :
    IsDCCPolyomino (glue h b.val T) := by
  have vb := valid_col (h := h) (Nat.zero_lt_of_lt b.isLt)
  refine ⟨mem_union_left _ vb.1, ?_, ?_⟩
  · rintro ⟨x, y⟩ hc hn
    rcases mem_union.mp hc with left | right
    · exact (vb.2.1 (x, y) left hn).imp (mem_union_left _) (mem_union_left _)
    · have hT := in_tail.mp right
      by_cases hz : (x - 1, y - (b.val : ℤ)) = (0, 0)
      · right; apply in_glue.mpr; left
        have hx := congrArg Prod.fst hz; have hy := congrArg Prod.snd hz
        dsimp at hx hy ⊢; have := b.isLt; exact ⟨hx, by omega, by omega⟩
      · rcases ht.2.1 _ hT hz with hs | hw
        · left; exact in_glue.mpr (.inr (by simpa only [sub_right_comm y 1] using hs))
        · right; exact in_glue.mpr (.inr hw)
  · rintro ⟨x, y⟩ hc ⟨x', z⟩ hd he t ha hb
    change x = x' at he; subst x'
    by_cases hx : x = 0
    · have first {q : ℤ} (hq : (x, q) ∈ glue h b.val T) : (x, q) ∈ col h := by
        rcases mem_union.mp hq with hm | hm
        · exact hm
        · have he := (nonneg ht (in_tail.mp hm)).1; dsimp at he; omega
      exact mem_union_left _ (vb.2.2 _ (first hc) _ (first hd) rfl t ha hb)
    · have tail {q : ℤ} (hq : (x, q) ∈ glue h b.val T) : (x - 1, q - b.val) ∈ T :=
        (in_glue.mp hq).resolve_left fun h => hx h.1
      exact in_glue.mpr (.inr (ht.2.2 _ (tail hc) _ (tail hd) rfl _
        (sub_le_sub_right ha _) (sub_le_sub_right hb _)))

private lemma glue_card {T : Finset Cell} (ht : IsDCCPolyomino T) (h : ℕ) (b : ℤ) :
    (glue h b T).card = h + T.card := by
  rw [glue, card_union_of_disjoint, col_card, card_map]
  apply disjoint_left.mpr; rintro ⟨x, y⟩ hc hT
  have hx := (in_col.mp hc).1; have hn := (nonneg ht (in_tail.mp hT)).1
  dsimp at hn; omega

private lemma first_height {S : Finset Cell} (hs : IsDCCPolyomino S) :
    ∃ h : ℕ, 0 < h ∧ ∀ y : ℤ, (0, y) ∈ S ↔ 0 ≤ y ∧ y < h := by
  let A := S.filter fun p => p.1 = 0
  obtain ⟨⟨x, z⟩, hz, hmax⟩ := A.exists_max_image Prod.snd ⟨(0, 0), mem_filter.mpr ⟨hs.1, rfl⟩⟩
  obtain ⟨hzS, rfl⟩ := mem_filter.mp hz
  have hz0 := (nonneg hs hzS).2
  have cast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
  refine ⟨z.toNat + 1, by omega, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · have hle := hmax (0, y) (mem_filter.mpr ⟨hy, rfl⟩)
    exact ⟨(nonneg hs hy).2, by dsimp at hle; omega⟩
  · exact hs.2.2 (0, 0) hs.1 (0, z) hzS rfl y hy.1 (by omega)

private lemma right_bottom {S : Finset Cell} (hs : IsDCCPolyomino S)
    (hr : (S.filter fun p => 0 < p.1).Nonempty) :
    ∃ b : ℤ, (0, b) ∈ S ∧ (1, b) ∈ S ∧ ∀ x y : ℤ, 0 < x → (x, y) ∈ S → b ≤ y := by
  let B := S.filter fun p => 0 < p.1
  obtain ⟨⟨x, b⟩, hm, hmin⟩ := B.exists_min_image Prod.snd hr
  have low (x y : ℤ) (h : 0 < x) (hxy : (x, y) ∈ S) : b ≤ y := hmin _ (mem_filter.mpr ⟨hxy, h⟩)
  let L := B.filter fun p => p.2 = b
  obtain ⟨⟨t, y⟩, hL, hleft⟩ := L.exists_min_image Prod.fst ⟨(x, b), mem_filter.mpr ⟨hm, rfl⟩⟩
  obtain ⟨hB, rfl⟩ := mem_filter.mp hL
  obtain ⟨hS, ht⟩ := mem_filter.mp hB
  change 0 < t at ht
  have hn : (t, y) ≠ (0, 0) := by
    intro e; have := congrArg Prod.fst e; dsimp at this; omega
  rcases hs.2.1 (t, y) hS hn with south | west
  · have := low t (y - 1) ht south; omega
  · have ht1 : t = 1 := by
      by_contra! ne
      have hpos : 0 < t - 1 := by omega
      have he := hleft (t - 1, y) (mem_filter.mpr ⟨mem_filter.mpr ⟨west, hpos⟩, rfl⟩)
      dsimp at he; omega
    subst t; exact ⟨y, by simpa using west, hS, low⟩

-- Removing the left column and translating the bottom of the next one to the origin
-- preserves directedness. In that new left column the missing west edge is replaced
-- by a south edge, since every column is an interval.
private lemma split {S : Finset Cell} (hs : IsDCCPolyomino S) :
    ∃ h : ℕ, 0 < h ∧ (S = col h ∨
      ∃ (b : Fin h) (T : Finset Cell), IsDCCPolyomino T ∧ S = glue h b.val T) := by
  obtain ⟨h, hp, hfirst⟩ := first_height hs
  refine ⟨h, hp, ?_⟩
  let B := S.filter fun p => 0 < p.1
  by_cases hr : B.Nonempty
  · right
    obtain ⟨b, h0, h1, low⟩ := right_bottom hs hr
    obtain ⟨hb0, hbh⟩ := (hfirst b).mp h0
    let o : Fin h := ⟨b.toNat, by omega⟩
    have ho : (o.val : ℤ) = b := Int.toNat_of_nonneg hb0
    let T := B.map (shift b).symm.toEmbedding
    have mem (x y : ℤ) : (x, y) ∈ T ↔ (x + 1, y + b) ∈ S ∧ 0 < x + 1 := by
      change (x, y) ∈ B.map (shift b).symm.toEmbedding ↔ _
      simp [B, shift, mem_map_equiv]
    refine ⟨o, T, ⟨(mem 0 0).mpr ⟨by simpa using h1, by decide⟩, ?_, ?_⟩, ?_⟩
    · rintro ⟨x, y⟩ hc hn
      obtain ⟨hxy, hx⟩ := (mem x y).mp hc
      have hy := low _ _ hx hxy
      by_cases hz : x = 0
      · subst x; left; apply (mem _ _).mpr
        have hy' : y ≠ 0 := by simpa using hn
        refine ⟨hs.2.2 (1, b) h1 (1, y + b) (by simpa using hxy) rfl _ (by dsimp; omega)
          (by dsimp; omega), by norm_num⟩
      · have ne : (x + 1, y + b) ≠ (0, 0) := by
          intro eq; have := congrArg Prod.fst eq; dsimp at this; omega
        rcases hs.2.1 _ hxy ne with south | west
        · left; apply (mem _ _).mpr; exact ⟨by simpa [sub_add_eq_add_sub] using south, hx⟩
        · right; apply (mem _ _).mpr; exact ⟨by simpa using west, by dsimp; omega⟩
    · rintro ⟨x, y⟩ hc ⟨x', z⟩ hd he t ht ht'
      change x = x' at he; subst x'
      obtain ⟨hy, hx⟩ := (mem x y).mp hc
      exact (mem _ _).mpr ⟨hs.2.2 _ hy _ ((mem x z).mp hd).1 rfl _
        (by dsimp at *; omega) (by dsimp at *; omega), hx⟩
    · ext ⟨x, y⟩; rw [in_glue, ho, mem]; simp only [sub_add_cancel]
      by_cases hx : x = 0
      · subst x; simp [hfirst]
      · have hpos (hxy : (x, y) ∈ S) : 0 < x := by
          have := (nonneg hs hxy).1; dsimp at this; omega
        simpa [hx] using hpos
  · left; ext ⟨x, y⟩; rw [in_col]
    constructor
    · intro hc
      have hx : x = 0 := by
        have hne : ¬0 < x := fun e => hr ⟨_, mem_filter.mpr ⟨hc, e⟩⟩
        exact le_antisymm (le_of_not_gt hne) (nonneg hs hc).1
      subst x; exact ⟨rfl, (hfirst y).mp hc⟩
    · rintro ⟨rfl, hy⟩; exact (hfirst y).mpr hy

private lemma pure_ne_glue (v h : ℕ) (b : ℤ) {T : Finset Cell} (ht : IsDCCPolyomino T) :
    col v ≠ glue h b T := by
  intro e
  have mem : ((1, b) : Cell) ∈ glue h b T := in_glue.mpr (.inr (by simpa using ht.1))
  rw [← e] at mem; exact one_ne_zero (in_col.mp mem).1

private lemma glue_data {h h' : ℕ} {b b' : ℤ} {T U : Finset Cell}
    (ht : IsDCCPolyomino T) (hu : IsDCCPolyomino U) (he : glue h b T = glue h' b' U) :
    h = h' ∧ b = b' ∧ T = U := by
  have zero {h : ℕ} {b : ℤ} {T : Finset Cell} (hv : IsDCCPolyomino T) (y : ℤ) :
      (0, y) ∈ glue h b T ↔ 0 ≤ y ∧ y < h := by
    rw [in_glue]; simp only [true_and]
    apply or_iff_left_of_imp; intro hm; have := (nonneg hv hm).1; dsimp at this; omega
  have hi (y : ℤ) : (0 ≤ y ∧ y < h) ↔ (0 ≤ y ∧ y < h') := by
    rw [← zero (b := b) ht, he, zero hu]
  have hh : h = h' := by have := hi h; have := hi h'; omega
  have lower {h : ℕ} {b : ℤ} {T : Finset Cell} (hv : IsDCCPolyomino T) {y : ℤ}
      (hm : (1, y) ∈ glue h b T) : b ≤ y := by
    have hv' := (in_glue.mp hm).resolve_left (by simp)
    have he' := (nonneg hv hv').2; dsimp at he'; omega
  have first {h : ℕ} {b : ℤ} {T : Finset Cell} (hv : IsDCCPolyomino T) :
      (1, b) ∈ glue h b T := in_glue.mpr (.inr (by simpa using hv.1))
  have hb : b = b' := le_antisymm (lower ht (he.symm ▸ first hu)) (lower hu (he ▸ first ht))
  refine ⟨hh, hb, ?_⟩; subst h' b'
  ext ⟨x, y⟩
  by_cases hx : 0 ≤ x
  · have pos : x + 1 ≠ 0 := by omega
    have eq := Iff.of_eq (congrArg (fun S : Finset Cell => (x + 1, y + b) ∈ S) he)
    simpa [in_glue, pos] using eq
  · exact iff_of_false (fun hm => hx (nonneg ht hm).1) (fun hm => hx (nonneg hu hm).1)

-- A shape of area n + 1 is either a single column, or a tail of area k + 1 attached
-- to one of the n - k cells in its first column.
private abbrev Pieces (n : ℕ) := Unit ⊕ Σ k : Fin n, Fin (n - k.val) × Shape k.val

private def join (n : ℕ) : Pieces n → Shape n
  | .inl _ => ⟨col (n + 1), valid_col (Nat.succ_pos n), col_card _⟩
  | .inr ⟨k, b, t⟩ => ⟨glue (n - k.val) b.val t.val, valid_glue t.property.1 b, by
      rw [glue_card t.property.1, t.property.2]; omega⟩

private lemma join_injective (n : ℕ) : Function.Injective (join n) := by
  rintro (a | ⟨k, b, t⟩) (a' | ⟨k', b', t'⟩) he
  · cases a; cases a'; rfl
  · exact (pure_ne_glue _ _ _ t'.property.1 (congrArg Subtype.val he)).elim
  · exact (pure_ne_glue _ _ _ t.property.1 (congrArg Subtype.val he.symm)).elim
  · obtain ⟨hh, hb, ht⟩ := glue_data t.property.1 t'.property.1 (congrArg Subtype.val he)
    change n - k.val = n - k'.val at hh
    obtain rfl : k = k' := Fin.ext (by have := k.isLt; have := k'.isLt; omega)
    obtain rfl : b = b' := Fin.ext (by exact_mod_cast hb)
    obtain rfl : t = t' := Subtype.ext ht
    rfl

private lemma join_surjective (n : ℕ) : Function.Surjective (join n) := by
  rintro ⟨S, hs, hc⟩
  obtain ⟨h, hp, e | ⟨b, T, ht, e⟩⟩ := split hs
  · subst S; rw [col_card] at hc
    exact ⟨.inl (), Subtype.ext (congrArg col hc.symm)⟩
  · subst S; rw [glue_card ht] at hc
    have hpos := card_pos.mpr (show T.Nonempty from ⟨_, ht.1⟩)
    let k : Fin n := ⟨T.card - 1, by omega⟩
    have hk : T.card = k.val + 1 := by dsimp [k]; omega
    have hh : n - k.val = h := by omega
    refine ⟨.inr ⟨k, ⟨b.val, hh.symm ▸ b.isLt⟩, ⟨T, ht, hk⟩⟩, Subtype.ext ?_⟩
    change glue (n - k.val) b.val T = glue h b.val T
    rw [hh]

private noncomputable def cutEquiv (n : ℕ) : Pieces n ≃ Shape n :=
  Equiv.ofBijective _ ⟨join_injective n, join_surjective n⟩

private lemma finite_shape (n : ℕ) : Finite (Shape n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have (k : Fin n) : Finite (Shape k.val) := ih k.val k.isLt
    exact Finite.of_equiv (Pieces n) (cutEquiv n)

private lemma count_eq (n : ℕ) : Nat.card (Shape n) = card_avoid_231_3124.count n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have (k : Fin n) : Finite (Shape k.val) := finite_shape _
    rw [← Nat.card_congr (cutEquiv n), card_avoid_231_3124.count_eq_sum]
    simp only [Pieces, Nat.card_sum, Nat.card_unique, Nat.card_sigma, Nat.card_prod, Nat.card_fin]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun k => (n - k) * card_avoid_231_3124.count k) n]
    apply sum_congr rfl; intro k _; rw [ih k.val k.isLt]

end FirstColumn

open FirstColumn in
/-- **Proposition 12**: the directed column-convex
polyominoes of area `n` (see `IsDCCPolyomino`) are in
bijection with `Sₙ(231, 3124)`.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Proposition 12. -/
public theorem dccPolyomino_equiv_avoid_231_3124 (n : ℕ) (hn : 1 ≤ n) :
    Nonempty ({S : Finset (ℤ × ℤ) // IsDCCPolyomino S ∧ S.card = n} ≃
      {σ : Equiv.Perm (Fin n) // ¬ HasPattern σ pat231 ∧ ¬ HasPattern σ pat3124}) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have := finite_shape k
  exact ⟨(Finite.equivFinOfCardEq (count_eq k)).trans (Finite.equivFin _).symm⟩

end MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted
