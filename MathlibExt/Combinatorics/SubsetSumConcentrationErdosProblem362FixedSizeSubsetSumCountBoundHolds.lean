/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Data.Finset.Sort
import MathlibExt.Combinatorics.LittlewoodOfford

/-!
# Concentration of fixed-size subset sums

`fixedSizeSubsetSumCountBound` states the uniform bound on subsets of a fixed size and sum.
`fixedSizeSubsetSumCountBound_holds` proves it with the absolute constant `64`.

Source: T. F. Bloom, Erdős Problems, Problem #362,
https://www.erdosproblems.com/362 (status PROVED (LEAN)). UnsolvedMath record UM-30006838
(`EP-362`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0. Resolution: A. Sárközy and E. Szemerédi,
Über ein Problem von Erdős und Moser, Acta Arith. (1965), 205-208; G. Halász, Estimates for the
concentration function of combinatorial number theory and probability, Period. Math. Hungar. (1977),
197-211, erdosproblems.com/362: the first question answered by Sárközy and Szemerédi, the second by
Halász as a consequence of a multi-dimensional result.

The implied constant is absolute (uniform in `A`, `t` and `l`); `A` is nonempty so that the powers
of `N` are positive. `A` may contain `0`, which at most doubles the counts. The fixed-size bound is
equivalent to the corresponding formal-conjectures statement `ErdosProblems/362.lean`
(no code imported).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SubsetSumConcentrationErdosProblem362Wanted

/-- **Erdős Problem 362: subsets of a given size with a given sum.** There is a real constant $C$
such that for every nonempty finite set $A \subseteq \mathbb{N}$ with $N$ elements and all
$l, t \in \mathbb{N}$, the number of $l$-element subsets $S \subseteq A$ with
$\sum_{n \in S} n = t$ is at most $C \cdot 2^N / N^2$. -/
def fixedSizeSubsetSumCountBound : Prop :=
  ∃ C : ℝ, ∀ (A : Finset ℕ) (l t : ℕ), A.Nonempty →
    (((A.powersetCard l).filter fun S => ∑ n ∈ S, n = t).card : ℝ) ≤
      C * 2 ^ A.card / (A.card : ℝ) ^ 2


open Finset

private def initialSet {n : ℕ} (e : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  univ.filter fun i => (e.symm i : ℕ) < k

private lemma initialSet_card {n k : ℕ} (e : Equiv.Perm (Fin n)) (hk : k ≤ n) :
    (initialSet e k).card = k := by
  have he : initialSet e k = (univ.filter fun i : Fin n => (i : ℕ) < k).map e.toEmbedding := by
    ext i
    simp [initialSet]
  rw [he, card_map]
  simpa [Nat.min_eq_right hk] using (Fin.card_filter_val_lt (n := n) (m := k))

private lemma initialSet_trans {n : ℕ} (e f : Equiv.Perm (Fin n)) (k : ℕ) :
    initialSet (e.trans f) k = (initialSet e k).map f.toEmbedding := by
  ext i
  simp only [initialSet, mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply]
  constructor
  · intro h
    exact ⟨f.symm i, h, f.apply_symm_apply i⟩
  · rintro ⟨j, h, rfl⟩
    change (e.symm (f.symm (f j)) : ℕ) < k
    simpa only [Equiv.symm_apply_apply] using h

private def orders {n : ℕ} (s : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun e => initialSet e s.card = s

private lemma orders_card_eq {n : ℕ} (s t : Finset (Fin n)) (h : s.card = t.card) :
    (orders s).card = (orders t).card := by
  obtain ⟨f, hf⟩ := Equiv.Perm.exists_map_finset_eq s t h
  apply card_bij (fun e _ => e.trans f)
  · intro e he
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rw [← h, initialSet_trans, (mem_filter.mp he).2, hf]
  · intro e he d hd hed
    apply Equiv.ext
    intro i
    exact f.injective (congrArg (fun g : Equiv.Perm (Fin n) => g i) hed)
  · intro e he
    refine ⟨e.trans f.symm, ?_, ?_⟩
    · apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      rw [h, initialSet_trans, (mem_filter.mp he).2, ← hf]
      rw [map_map]
      ext i
      simp
    · ext i
      simp

private lemma orders_count {n : ℕ} (s : Finset (Fin n)) :
    n.choose s.card * (orders s).card = Fintype.card (Equiv.Perm (Fin n)) := by
  let k := s.card
  have hk : k ≤ n := by simpa using s.card_le_univ
  have hf := card_eq_sum_card_fiberwise (s := (univ : Finset (Equiv.Perm (Fin n))))
    (t := (univ : Finset (Fin n)).powersetCard k) (f := fun e => initialSet e k)
    (by intro e _; simp [mem_powersetCard, initialSet_card e hk])
  have hcount (t : Finset (Fin n)) (ht : t ∈ univ.powersetCard k) :
      (univ.filter fun e : Equiv.Perm (Fin n) => initialSet e k = t).card = (orders s).card := by
    have htcard : t.card = s.card := (mem_powersetCard.mp ht).2
    simpa only [orders, htcard] using orders_card_eq t s htcard
  rw [sum_congr rfl hcount] at hf
  simpa [k] using hf.symm

private lemma orders_comparable {n : ℕ} (s t : Finset (Fin n))
    (e : Equiv.Perm (Fin n)) (hs : e ∈ orders s) (ht : e ∈ orders t) :
    s ⊆ t ∨ t ⊆ s := by
  have hs' : initialSet e s.card = s := (mem_filter.mp hs).2
  have ht' : initialSet e t.card = t := (mem_filter.mp ht).2
  obtain h | h := le_total s.card t.card
  · left
    rw [← hs', ← ht']
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hi).2).trans_le h⟩
  · right
    rw [← hs', ← ht']
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hi).2).trans_le h⟩

private lemma pair_bound {n m : ℕ}
    (F : Finset (Finset (Fin n) × Finset (Fin m)))
    (hF : ∀ s ∈ F, ∀ t ∈ F, (s.1 ⊆ t.1 ∨ t.1 ⊆ s.1) →
      (s.2 ⊆ t.2 ∨ t.2 ⊆ s.2) → s = t) :
    F.card ≤ n.choose (n / 2) * m.choose (m / 2) := by
  classical
  let P (s : Finset (Fin n) × Finset (Fin m)) := orders s.1 ×ˢ orders s.2
  let D := F.sigma P
  let f (x : Σ _ : (Finset (Fin n) × Finset (Fin m)),
      (Equiv.Perm (Fin n) × Equiv.Perm (Fin m))) := x.2
  have hinj : Set.InjOn f (↑D) := by
    intro x hx y hy he
    obtain ⟨hxF, hxP⟩ := mem_sigma.mp hx
    obtain ⟨hyF, hyP⟩ := mem_sigma.mp hy
    obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
    obtain ⟨hy1, hy2⟩ := mem_product.mp hyP
    have he1 := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    have hxy := hF x.1 hxF y.1 hyF
      (orders_comparable x.1.1 y.1.1 x.2.1 hx1 (he1 ▸ hy1))
      (orders_comparable x.1.2 y.1.2 x.2.2 hx2 (he2 ▸ hy2))
    exact Sigma.ext hxy (heq_of_eq he)
  have hd : D.card ≤ Fintype.card (Equiv.Perm (Fin n)) *
      Fintype.card (Equiv.Perm (Fin m)) := by
    simpa only [card_univ, Fintype.card_prod] using
      (card_le_card_of_injOn (s := D) (t := univ) f
        (fun _ _ => mem_univ _) hinj)
  let T := Fintype.card (Equiv.Perm (Fin n)) * Fintype.card (Equiv.Perm (Fin m))
  let K := n.choose (n / 2) * m.choose (m / 2)
  have hs (s : Finset (Fin n) × Finset (Fin m)) : T ≤ K * (P s).card := by
    have h1 := orders_count s.1
    have h2 := orders_count s.2
    calc
      T = (n.choose s.1.card * m.choose s.2.card) *
          ((orders s.1).card * (orders s.2).card) := by dsimp [T]; rw [← h1, ← h2]; ring
      _ ≤ K * ((orders s.1).card * (orders s.2).card) := by
        dsimp [K]
        gcongr
        · exact Nat.choose_le_middle _ _
        · exact Nat.choose_le_middle _ _
      _ = K * (P s).card := by simp only [P, card_product]
  have hsum : F.card * T ≤ K * D.card := by
    calc
      _ = ∑ _s ∈ F, T := by simp
      _ ≤ ∑ s ∈ F, K * (P s).card := sum_le_sum (fun s _ => hs s)
      _ = K * D.card := by simp only [D, card_sigma, mul_sum]
  have hc : F.card * T ≤ K * T := hsum.trans (Nat.mul_le_mul_left K hd)
  have hT : 0 < T := by simp [T, Fintype.card_perm, Nat.factorial_pos]
  exact Nat.le_of_mul_le_mul_right hc hT

private lemma pair_bound_finite (L B : Finset ℕ)
    (F : Finset (Finset L × Finset B))
    (hF : ∀ s ∈ F, ∀ t ∈ F, (s.1 ⊆ t.1 ∨ t.1 ⊆ s.1) →
      (s.2 ⊆ t.2 ∨ t.2 ⊆ s.2) → s = t) :
    F.card ≤ L.card.choose (L.card / 2) * B.card.choose (B.card / 2) := by
  classical
  let e := (L.orderIsoOfFin rfl).toEquiv.symm
  let f := (B.orderIsoOfFin rfl).toEquiv.symm
  let g (x : Finset L × Finset B) := (x.1.map e.toEmbedding, x.2.map f.toEmbedding)
  have hg : Function.Injective g := by
    intro x y h
    apply Prod.ext
    · exact map_injective e.toEmbedding (congrArg Prod.fst h)
    · exact map_injective f.toEmbedding (congrArg Prod.snd h)
  rw [← card_image_of_injective F hg]
  apply pair_bound
  intro s hs t ht h1 h2
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
  obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
  apply congrArg g
  apply hF x hx y hy
  · simpa only [g, map_subset_map] using h1
  · simpa only [g, map_subset_map] using h2

private def window (A : Finset ℕ) (k : ℕ) (u : ℤ) (p : ℕ) : Finset (Finset ℕ) :=
  (A.powersetCard k).filter fun s => u ≤ ∑ a ∈ s, (a : ℤ) ∧ (∑ a ∈ s, (a : ℤ)) < u + p

private lemma outer_unique (L B : Finset ℕ) (q p : ℕ) (hp : 0 < p)
    (hL : ∀ a ∈ L, a ≤ q) (hB : ∀ b ∈ B, q + p ≤ b)
    (x y : Finset L × Finset B)
    (hcard : x.1.card + x.2.card = y.1.card + y.2.card)
    (hgap : |((∑ a ∈ x.1, ((a : ℕ) : ℤ)) + ∑ b ∈ x.2, ((b : ℕ) : ℤ)) -
      ((∑ a ∈ y.1, ((a : ℕ) : ℤ)) + ∑ b ∈ y.2, ((b : ℕ) : ℤ))| < p)
    (h1 : x.1 ⊆ y.1 ∨ y.1 ⊆ x.1) (h2 : x.2 ⊆ y.2 ∨ y.2 ⊆ x.2) : x = y := by
  have forward (x y : Finset L × Finset B)
      (hc : x.1.card + x.2.card = y.1.card + y.2.card)
      (hg : ((∑ a ∈ x.1, ((a : ℕ) : ℤ)) + ∑ b ∈ x.2, ((b : ℕ) : ℤ)) -
        ((∑ a ∈ y.1, ((a : ℕ) : ℤ)) + ∑ b ∈ y.2, ((b : ℕ) : ℤ)) < p)
      (hxy : x.1 ⊆ y.1) (hyx : y.2 ⊆ x.2) : x = y := by
    by_cases he : x.1 = y.1
    · apply Prod.ext he
      exact eq_of_subset_of_card_le hyx (by rw [he] at hc; omega) |>.symm
    have hd : 0 < (y.1 \ x.1).card := card_pos.mpr (sdiff_nonempty.mpr (by
      intro h; exact he (Subset.antisymm hxy h)))
    have hdc : (y.1 \ x.1).card = (x.2 \ y.2).card := by
      rw [card_sdiff_of_subset hxy, card_sdiff_of_subset hyx]
      omega
    have hsL : (∑ a ∈ y.1 \ x.1, ((a : ℕ) : ℤ)) ≤ (y.1 \ x.1).card * (q : ℤ) := by
      calc
        _ ≤ ∑ _a ∈ y.1 \ x.1, (q : ℤ) := sum_le_sum (fun a _ => by exact_mod_cast hL a a.2)
        _ = _ := by simp
    have hsB : (x.2 \ y.2).card * ((q : ℤ) + p) ≤ ∑ b ∈ x.2 \ y.2, ((b : ℕ) : ℤ) := by
      calc
        _ = ∑ _b ∈ x.2 \ y.2, ((q : ℤ) + p) := by simp
        _ ≤ _ := sum_le_sum (fun b _ => by exact_mod_cast hB b b.2)
    have hsumL := sum_sdiff hxy (f := fun a : L => ((a : ℕ) : ℤ))
    have hsumB := sum_sdiff hyx (f := fun b : B => ((b : ℕ) : ℤ))
    rw [← hdc] at hsB
    have hd' : (1 : ℤ) ≤ (y.1 \ x.1).card := by exact_mod_cast hd
    have hp' : (0 : ℤ) ≤ p := by positivity
    have hmul := mul_le_mul_of_nonneg_right hd' hp'
    nlinarith
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · apply Prod.ext
    · exact eq_of_subset_of_card_le h1 (by have := card_le_card h2; omega)
    · exact eq_of_subset_of_card_le h2 (by have := card_le_card h1; omega)
  · exact forward x y hcard (abs_lt.mp hgap).2 h1 h2
  · apply Eq.symm
    apply forward y x hcard.symm _ h1 h2
    have := (abs_lt.mp hgap).1
    linarith
  · apply Prod.ext
    · exact (eq_of_subset_of_card_le h1 (by have := card_le_card h2; omega)).symm
    · exact (eq_of_subset_of_card_le h2 (by have := card_le_card h1; omega)).symm

private lemma window_card (A L B : Finset ℕ) (hdisj : Disjoint L B)
    (q p k : ℕ) (u : ℤ) (hp : 0 < p)
    (hL : ∀ a ∈ L, a ≤ q) (hB : ∀ b ∈ B, q + p ≤ b) :
    (window A k u p).card ≤ 2 ^ (A \ (L ∪ B)).card *
      L.card.choose (L.card / 2) * B.card.choose (B.card / 2) := by
  classical
  let M := A \ (L ∪ B)
  let layer (s : Finset ℕ) := univ.filter fun x : Finset L × Finset B =>
    s.card + x.1.card + x.2.card = k ∧
    u ≤ (∑ a ∈ s, (a : ℤ)) + (∑ a ∈ x.1, ((a : ℕ) : ℤ)) + ∑ b ∈ x.2, ((b : ℕ) : ℤ) ∧
    (∑ a ∈ s, (a : ℤ)) + (∑ a ∈ x.1, ((a : ℕ) : ℤ)) + ∑ b ∈ x.2, ((b : ℕ) : ℤ) < u + p
  have hlayer (s : Finset ℕ) : (layer s).card ≤
      L.card.choose (L.card / 2) * B.card.choose (B.card / 2) := by
    apply pair_bound_finite L B
    intro x hx y hy h1 h2
    obtain ⟨hxc, hxlo, hxhi⟩ := (mem_filter.mp hx).2
    obtain ⟨hyc, hylo, hyhi⟩ := (mem_filter.mp hy).2
    apply outer_unique L B q p hp hL hB x y (by omega) _ h1 h2
    rw [abs_lt]
    constructor <;> linarith
  let join (x : Σ _ : Finset ℕ, Finset L × Finset B) :=
    x.1 ∪ x.2.1.map (Function.Embedding.subtype _) ∪ x.2.2.map (Function.Embedding.subtype _)
  have hsub : window A k u p ⊆ (M.powerset.sigma layer).image join := by
    intro s hs
    obtain ⟨hsk, hlo, hhi⟩ := mem_filter.mp hs
    obtain ⟨hsA, hcard⟩ := mem_powersetCard.mp hsk
    let sm := s \ (L ∪ B)
    let sl := s.subtype (· ∈ L)
    let sb := s.subtype (· ∈ B)
    let pl := sl.map (Function.Embedding.subtype _)
    let pb := sb.map (Function.Embedding.subtype _)
    have hpl : pl ⊆ L := by intro a ha; obtain ⟨i, _, rfl⟩ := mem_map.mp ha; exact i.2
    have hpb : pb ⊆ B := by intro a ha; obtain ⟨i, _, rfl⟩ := mem_map.mp ha; exact i.2
    have hml : Disjoint sm pl := by
      apply disjoint_left.mpr
      intro a ha hb
      exact (mem_sdiff.mp ha).2 (mem_union.mpr (Or.inl (hpl hb)))
    have hmb : Disjoint sm pb := by
      apply disjoint_left.mpr
      intro a ha hb
      exact (mem_sdiff.mp ha).2 (mem_union.mpr (Or.inr (hpb hb)))
    have hlb : Disjoint pl pb := hdisj.mono hpl hpb
    have hmb' : Disjoint (sm ∪ pl) pb := disjoint_union_left.mpr ⟨hmb, hlb⟩
    have hsplit : sm ∪ pl ∪ pb = s := by
      ext a
      simp only [sm, pl, pb, sl, sb, subtype_map, filter_mem_eq_inter,
        mem_union, mem_sdiff, mem_inter]
      tauto
    have hsize : sm.card + sl.card + sb.card = s.card := by
      have h := card_union_of_disjoint hmb'
      rw [card_union_of_disjoint hml, hsplit] at h
      simpa only [pl, pb, card_map] using h.symm
    have hsum : (∑ a ∈ sm, (a : ℤ)) + (∑ a ∈ sl, ((a : ℕ) : ℤ)) +
        (∑ b ∈ sb, ((b : ℕ) : ℤ)) = ∑ a ∈ s, (a : ℤ) := by
      have h := sum_union hmb' (f := fun a : ℕ => (a : ℤ))
      rw [sum_union hml, hsplit] at h
      simpa only [pl, pb, sum_map, Function.Embedding.subtype_apply] using h.symm
    have hsm : sm ⊆ M := by
      intro a ha
      exact mem_sdiff.mpr ⟨hsA (mem_sdiff.mp ha).1, (mem_sdiff.mp ha).2⟩
    apply mem_image.mpr
    refine ⟨⟨sm, sl, sb⟩, mem_sigma.mpr ⟨mem_powerset.mpr hsm, ?_⟩, hsplit⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    dsimp only [layer]
    exact ⟨hsize.trans hcard, hsum ▸ hlo, hsum ▸ hhi⟩
  calc
    _ ≤ ((M.powerset.sigma layer).image join).card := card_le_card hsub
    _ ≤ (M.powerset.sigma layer).card := card_image_le
    _ = ∑ s ∈ M.powerset, (layer s).card := card_sigma _ _
    _ ≤ ∑ _s ∈ M.powerset, L.card.choose (L.card / 2) * B.card.choose (B.card / 2) :=
      sum_le_sum (fun s _ => hlayer s)
    _ = _ := by simp [M, mul_assoc]

private lemma edit_count (A T : Finset ℕ) (l t q p : ℕ)
    (hT : T ⊆ A) (hlo : ∀ a ∈ T, q ≤ a) (hhi : ∀ a ∈ T, a < q + p) :
    (((A.powersetCard l).filter fun s => ∑ a ∈ s, a = t).card) * T.card ≤
      (window A (l - 1) ((t : ℤ) - q - p + 1) p).card +
      (window A (l + 1) ((t : ℤ) + q) p).card := by
  classical
  let F := (A.powersetCard l).filter fun s => ∑ a ∈ s, a = t
  let D := F ×ˢ T
  let Dm := D.filter fun x => x.2 ∈ x.1
  let Dp := D.filter fun x => x.2 ∉ x.1
  have hm : Dm.card ≤ (window A (l - 1) ((t : ℤ) - q - p + 1) p).card := by
    apply card_le_card_of_injOn (fun x : Finset ℕ × ℕ => x.1.erase x.2)
    · intro x hx
      obtain ⟨hxD, hxmem⟩ := mem_filter.mp hx
      obtain ⟨hxF, hxa⟩ := mem_product.mp hxD
      obtain ⟨hxA, hxsum⟩ := mem_filter.mp hxF
      obtain ⟨hxsub, hxcard⟩ := mem_powersetCard.mp hxA
      have hs := sum_erase_add x.1 (fun a : ℕ => (a : ℤ)) hxmem
      have hxsum' : (∑ a ∈ x.1, (a : ℤ)) = t := by
        simpa only [Nat.cast_sum] using congrArg (fun z : ℕ => (z : ℤ)) hxsum
      have hlow : (q : ℤ) ≤ x.2 := by exact_mod_cast hlo x.2 hxa
      have hhigh : (x.2 : ℤ) < q + p := by exact_mod_cast hhi x.2 hxa
      apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hxsub, ?_⟩, ?_⟩
      · rw [card_erase_of_mem hxmem, hxcard]
      · dsimp only at hs hxsum' ⊢
        constructor <;> omega
    · rintro ⟨s, a⟩ hs ⟨v, b⟩ hv he
      obtain ⟨hsD, hsa⟩ := mem_filter.mp hs
      obtain ⟨hvD, hvb⟩ := mem_filter.mp hv
      have hst := (mem_filter.mp (mem_product.mp hsD).1).2
      have hvt := (mem_filter.mp (mem_product.mp hvD).1).2
      dsimp only at hst hvt
      have hsSum := sum_erase_add s (fun a => a) hsa
      have hvSum := sum_erase_add v (fun a => a) hvb
      change s.erase a = v.erase b at he
      dsimp only at hsSum hvSum
      rw [he] at hsSum
      have hab : a = b := by omega
      subst b
      have hsv : s = v := by
        have h := congrArg (insert a) he
        simpa only [insert_erase hsa, insert_erase hvb] using h
      exact Prod.ext hsv rfl
  have hp : Dp.card ≤ (window A (l + 1) ((t : ℤ) + q) p).card := by
    apply card_le_card_of_injOn (fun x : Finset ℕ × ℕ => insert x.2 x.1)
    · intro x hx
      obtain ⟨hxD, hxmem⟩ := mem_filter.mp hx
      obtain ⟨hxF, hxa⟩ := mem_product.mp hxD
      obtain ⟨hxA, hxsum⟩ := mem_filter.mp hxF
      obtain ⟨hxsub, hxcard⟩ := mem_powersetCard.mp hxA
      have hs := sum_insert hxmem (f := fun a : ℕ => (a : ℤ))
      have hxsum' : (∑ a ∈ x.1, (a : ℤ)) = t := by
        simpa only [Nat.cast_sum] using congrArg (fun z : ℕ => (z : ℤ)) hxsum
      have hlow : (q : ℤ) ≤ x.2 := by exact_mod_cast hlo x.2 hxa
      have hhigh : (x.2 : ℤ) < q + p := by exact_mod_cast hhi x.2 hxa
      apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨insert_subset (hT hxa) hxsub, ?_⟩, ?_⟩
      · rw [card_insert_of_notMem hxmem, hxcard]
      · dsimp only at hs hxsum' ⊢
        constructor <;> omega
    · rintro ⟨s, a⟩ hs ⟨v, b⟩ hv he
      obtain ⟨hsD, hsa⟩ := mem_filter.mp hs
      obtain ⟨hvD, hvb⟩ := mem_filter.mp hv
      have hst := (mem_filter.mp (mem_product.mp hsD).1).2
      have hvt := (mem_filter.mp (mem_product.mp hvD).1).2
      dsimp only at hst hvt
      have hsSum := sum_insert hsa (f := fun a : ℕ => a)
      have hvSum := sum_insert hvb (f := fun a : ℕ => a)
      change insert a s = insert b v at he
      dsimp only at hsSum hvSum
      rw [he] at hsSum
      have hab : a = b := by omega
      subst b
      have hsv : s = v := by
        have h := congrArg (fun z : Finset ℕ => z.erase a) he
        simpa only [erase_insert hsa, erase_insert hvb] using h
      exact Prod.ext hsv rfl
  have hcard : Dm.card + Dp.card = F.card * T.card := by
    simpa only [Dm, Dp, D, card_product] using card_filter_add_card_filter_not (s := D)
      (p := fun x => x.2 ∈ x.1)
  exact hcard ▸ Nat.add_le_add hm hp

private lemma split_fixed_count (A : Finset ℕ) (l t : ℕ) (hn : 4 ≤ A.card) :
    let k := A.card / 4
    let b := A.card - 3 * k
    (((A.powersetCard l).filter fun s => ∑ a ∈ s, a = t).card) * (2 * k) ≤
      2 * 2 ^ (2 * k) * k.choose (k / 2) * b.choose (b / 2) := by
  classical
  let k := A.card / 4
  have hk : 0 < k := by dsimp [k]; omega
  let e := A.orderEmbOfFin rfl
  let i : Fin A.card := ⟨k, by dsimp [k]; omega⟩
  let j : Fin A.card := ⟨3 * k, by dsimp [k]; omega⟩
  let L := (Iio i).map e.toEmbedding
  let T := (Ico i j).map e.toEmbedding
  let B := A \ (L ∪ T)
  let q := e i
  let p := e j - q
  have hij : i < j := by change k < 3 * k; omega
  have hqr : q < e j := e.strictMono hij
  have hqp : q + p = e j := Nat.add_sub_of_le hqr.le
  have hp : 0 < p := Nat.sub_pos_of_lt hqr
  have hLsub : L ⊆ A := by
    intro a ha
    obtain ⟨v, _, rfl⟩ := mem_map.mp ha
    exact A.orderEmbOfFin_mem rfl v
  have hTsub : T ⊆ A := by
    intro a ha
    obtain ⟨v, _, rfl⟩ := mem_map.mp ha
    exact A.orderEmbOfFin_mem rfl v
  have hLT : Disjoint L T := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨v, hv, heva⟩ := mem_map.mp ha
    obtain ⟨w, hw, hewa⟩ := mem_map.mp hb
    have hvw : v = w := e.injective (heva.trans hewa.symm)
    subst w
    exact (mem_Iio.mp hv).not_ge (mem_Ico.mp hw).1
  have hLB : Disjoint L B := by
    apply disjoint_left.mpr
    intro a ha hb
    exact (mem_sdiff.mp hb).2 (mem_union.mpr (Or.inl ha))
  have hLlow : ∀ a ∈ L, a ≤ q := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := mem_map.mp ha
    exact (e.strictMono (mem_Iio.mp hv)).le
  have hTlo : ∀ a ∈ T, q ≤ a := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := mem_map.mp ha
    exact e.monotone (mem_Ico.mp hv).1
  have hThi : ∀ a ∈ T, a < q + p := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := mem_map.mp ha
    rw [hqp]
    exact e.strictMono (mem_Ico.mp hv).2
  have hBhi : ∀ a ∈ B, q + p ≤ a := by
    intro a ha
    obtain ⟨haA, haLT⟩ := mem_sdiff.mp ha
    obtain ⟨v, rfl⟩ := (show a ∈ Set.range e by rwa [A.range_orderEmbOfFin rfl])
    rw [hqp]
    apply e.monotone
    by_contra! hv
    apply haLT
    by_cases hvi : v < i
    · exact mem_union.mpr (Or.inl (mem_map.mpr ⟨v, mem_Iio.mpr hvi, rfl⟩))
    · exact mem_union.mpr (Or.inr (mem_map.mpr ⟨v, mem_Ico.mpr ⟨le_of_not_gt hvi, hv⟩, rfl⟩))
  have hsizeL : L.card = k := by simp [L, i]
  have hsizeT : T.card = 2 * k := by
    simp only [T, card_map, Fin.card_Ico, i, j]
    omega
  have hsizeB : B.card = A.card - 3 * k := by
    simp only [B, card_sdiff_of_subset (union_subset hLsub hTsub),
      card_union_of_disjoint hLT, hsizeL, hsizeT]
    congr 1
    omega
  have hmiddle : A \ (L ∪ B) = T := by
    ext a
    have haL : a ∈ L → a ∈ A := fun h => hLsub h
    have haT : a ∈ T → a ∈ A := fun h => hTsub h
    have haLT : ¬(a ∈ L ∧ a ∈ T) := fun h => disjoint_left.mp hLT h.1 h.2
    simp only [B, mem_sdiff, mem_union]
    tauto
  have hw := window_card A L B hLB q p (hp := hp) (hL := hLlow) (hB := hBhi)
  have he := edit_count A T l t q p hTsub hTlo hThi
  have h := he.trans (Nat.add_le_add (hw _ _) (hw _ _))
  simpa only [hmiddle, hsizeL, hsizeT, hsizeB, ← two_mul, mul_assoc] using h

private lemma binomial_product_bound (k b : ℕ) (hkb : k ≤ b) :
    k * k.choose (k / 2) * b.choose (b / 2) ≤ 2 ^ (k + b) := by
  have hk := MathlibExt.Combinatorics.ScottishBook179Wanted.mul_choose_half_sq_le_four_pow k
  have hb := MathlibExt.Combinatorics.ScottishBook179Wanted.mul_choose_half_sq_le_four_pow b
  have hsq : (k * k.choose (k / 2) * b.choose (b / 2)) ^ 2 ≤ (2 ^ (k + b)) ^ 2 := by
    calc
      _ = (k * k.choose (k / 2) ^ 2) * (k * b.choose (b / 2) ^ 2) := by ring
      _ ≤ (k * k.choose (k / 2) ^ 2) * (b * b.choose (b / 2) ^ 2) := by gcongr
      _ ≤ 4 ^ k * 4 ^ b := Nat.mul_le_mul hk hb
      _ = _ := by rw [← pow_add, ← pow_right_comm]; norm_num
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) hsq

private lemma fixed_count_nat (A : Finset ℕ) (l t : ℕ) :
    (((A.powersetCard l).filter fun s => ∑ a ∈ s, a = t).card) * A.card ^ 2 ≤
      64 * 2 ^ A.card := by
  classical
  let f := ((A.powersetCard l).filter fun s => ∑ a ∈ s, a = t).card
  by_cases hn : 4 ≤ A.card
  · let k := A.card / 4
    let b := A.card - 3 * k
    have hk : 0 < k := by dsimp [k]; omega
    have hkb : k ≤ b := by dsimp [k, b]; omega
    have hN : A.card ≤ 8 * k := by dsimp [k]; omega
    have hsplit : f * (2 * k) ≤ 2 * 2 ^ (2 * k) * k.choose (k / 2) * b.choose (b / 2) :=
      split_fixed_count A l t hn
    have hbin := binomial_product_bound k b hkb
    have hpow : 2 * k + (k + b) = A.card := by dsimp [k, b]; omega
    have hsmall : f * k ^ 2 ≤ 2 ^ A.card := by
      have hmul := Nat.mul_le_mul_right k hsplit
      have hmul' : 2 * (f * k ^ 2) ≤
          2 * 2 ^ (2 * k) * (k * k.choose (k / 2) * b.choose (b / 2)) := by
        convert hmul using 1 <;> ring
      have hresult := hmul'.trans (Nat.mul_le_mul_left (2 * 2 ^ (2 * k)) hbin)
      rw [mul_assoc 2, ← pow_add, hpow] at hresult
      omega
    calc
      f * A.card ^ 2 ≤ f * (8 * k) ^ 2 := by gcongr
      _ = 64 * (f * k ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 64 hsmall
  · have hcard : f ≤ 2 ^ A.card := by
      calc
        f ≤ (A.powersetCard l).card := card_filter_le _ _
        _ ≤ A.powerset.card :=
          card_le_card (fun s hs => mem_powerset.mpr (mem_powersetCard.mp hs).1)
        _ = _ := card_powerset _
    have hsquare : A.card ^ 2 ≤ 64 := by
      calc
        A.card ^ 2 ≤ 3 ^ 2 := by gcongr; omega
        _ ≤ 64 := by decide
    calc
      f * A.card ^ 2 ≤ 2 ^ A.card * 64 := Nat.mul_le_mul hcard hsquare
      _ = _ := Nat.mul_comm _ _

/--
**Halász's bound on subsets of a given size with a given sum.** There is a real constant $C$ such
that for every nonempty finite set $A \subseteq \mathbb{N}$ with $N$ elements and all
$l, t \in \mathbb{N}$, the number of $l$-element subsets $S \subseteq A$ with
$\sum_{n \in S} n = t$ is at most $C \cdot 2^N / N^2$.

Halász proved this as a consequence of a multi-dimensional concentration estimate.

Source: T. F. Bloom, Erdős Problems, Problem #362,
https://www.erdosproblems.com/362 (status PROVED (LEAN)); resolution: A. Sárközy and E. Szemerédi,
Über ein Problem von Erdős und Moser, Acta Arith. (1965), 205-208; G. Halász, Estimates for the
concentration function of combinatorial number theory and probability, Period. Math. Hungar. (1977),
197-211, erdosproblems.com/362: the first question answered by Sárközy and Szemerédi, the second by
Halász as a consequence of a multi-dimensional result.
-/
public theorem fixedSizeSubsetSumCountBound_holds : fixedSizeSubsetSumCountBound := by
  refine ⟨64, ?_⟩
  intro A l t hA
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  apply (le_div_iff₀ (sq_pos_of_pos hn)).mpr
  exact_mod_cast fixed_count_nat A l t

end MathlibExt.Combinatorics.SubsetSumConcentrationErdosProblem362Wanted
