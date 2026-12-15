/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.TranspositionOddCycles
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.GroupTheory.Perm.Option
import Mathlib.Algebra.BigOperators.Option

/-!
# Upper bounds for sorting by adjacent block transpositions

The defect of a framed permutation is the number of black edges minus the number of odd
alternating cycles. The fixed point at zero in `Framed.cyc` contributes zero to the defect.
We prove an upper bound of three moves for every four units of defect and a saving when
an even alternating cycle is present.

The proof first reduces long cycles by inserting a letter. This replaces a cycle of length
`d ≥ 4` by cycles of lengths `d - 2` and `3`, preserving the defect. Deleting the new letter
projects each sorting move to a move or to the identity. With cycles of length at most three,
the order of the vertices of at most three cycles determines a local move certificate.
The finite tables provide only cut positions: Lean checks their legality and change in defect.
Order-preserving embeddings lift these moves to the whole permutation. Induction on defect
then gives the two sorting bounds, including the diameter case in which the odd count is zero.

## References

* [V. Bafna and P. A. Pevzner, *Sorting by transpositions*
  (Corollaries 6.10–6.11)][bafna1998sorting].
* [D. A. Christie, *Genome rearrangement problems*
  (§1.6, p. 11; §3.4, pp. 63–76; §3.5.3, p. 81)][christie1998genome].
* [A. Labarre, *Combinatorial aspects of genome rearrangements and haplotype networks*
  (Theorem 3.4)][labarre2008combinatorial].
-/

public section

namespace WantedExt.Biology.ComputationalBiology.TranspositionWanted

open MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions
open Equiv Finset

section Diameter

open Equiv Finset

private theorem pa {α : Type*} (f : Perm α) (x : α) : f (f⁻¹ x) = x := f.apply_symm_apply x
private theorem ip {α : Type*} (f : Perm α) (x : α) : f⁻¹ (f x) = x := f.symm_apply_apply x

/-! ### Orbits and the defect -/

private def orb {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) (x : α) : Finset (α) :=
  univ.image fun t : Fin (Fintype.card α) => (σ ^ (t : ℕ)) x

private theorem exists_lt_pow_eq {α : Type*} [Fintype α] (σ : Perm α) (x : α)
    (n : ℕ) :
    ∃ t < Fintype.card α, (σ ^ t) x = (σ ^ n) x := by
  classical
  by_cases h0 : #(σ.cycleOf x).support = 0
  · have hx : σ x = x := by
      by_contra hx
      have := Equiv.Perm.two_le_card_support_cycleOf_iff.2 hx
      omega
    refine ⟨0, Fintype.card_pos_iff.mpr ⟨x⟩, ?_⟩
    rw [pow_zero, Perm.one_apply, Perm.pow_apply_eq_self_of_apply_eq_self hx]
  · refine ⟨n % #(σ.cycleOf x).support, ?_, Perm.pow_mod_card_support_cycleOf_self_apply σ n x⟩
    have h1 := Nat.mod_lt n (Nat.pos_of_ne_zero h0)
    have h2 : #(σ.cycleOf x).support ≤ Fintype.card α := by
      simpa using card_le_univ (σ.cycleOf x).support
    omega

private theorem mem_orb {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α} {x y : α} :
    y ∈ orb σ x ↔ ∃ n : ℕ, (σ ^ n) x = y := by
  unfold orb
  rw [mem_image]
  constructor
  · rintro ⟨t, -, rfl⟩; exact ⟨t, rfl⟩
  · rintro ⟨n, rfl⟩
    obtain ⟨t, ht, he⟩ := exists_lt_pow_eq σ x n
    exact ⟨⟨t, by simpa using ht⟩, mem_univ _, he⟩

private theorem mem_orb_self {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) (x : α) : x ∈
    orb σ x :=
  mem_orb.2 ⟨0, rfl⟩

private theorem mem_orb_iff_sameCycle {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α} {x y :
    α} :
    y ∈ orb σ x ↔ σ.SameCycle x y := by
  rw [mem_orb]
  constructor
  · rintro ⟨n, rfl⟩; exact ⟨n, by simp⟩
  · intro h; exact h.exists_nat_pow_eq

private theorem orb_eq_of_mem {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α} {x y : α} (h :
    y ∈ orb σ x) :
    orb σ y = orb σ x := by
  ext z
  rw [mem_orb_iff_sameCycle, mem_orb_iff_sameCycle]
  rw [mem_orb_iff_sameCycle] at h
  exact ⟨fun h' => h.trans h', fun h' => h.symm.trans h'⟩

private def wt (l : ℕ) : ℚ := if Even l then 1 else ((l : ℚ) - 1) / l

/-- Sum of the cycle defect, distributing each odd cycle's unit discount over its vertices. -/
private def Dq {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) : ℚ := ∑ x, wt #(orb σ x)

private theorem wt_nonneg (l : ℕ) : 0 ≤ wt l := by
  unfold wt; split_ifs with h
  · norm_num
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp
    · apply div_nonneg _ (by positivity); have : (1 : ℚ) ≤ l := by exact_mod_cast hl
      linarith

private theorem wt_le_one (l : ℕ) : wt l ≤ 1 := by
  unfold wt; split_ifs with h
  · norm_num
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp
    · rw [div_le_one (by positivity)]; linarith

private theorem wt_one : wt 1 = 0 := by norm_num [wt]

private theorem wt_pos {l : ℕ} (hl : 2 ≤ l) : 0 < wt l := by
  unfold wt; split_ifs with h
  · norm_num
  · apply div_pos _ (by positivity); have : (2 : ℚ) ≤ l := by exact_mod_cast hl
    linarith

/-! ### Conjugation -/

private theorem orb_conj {m : ℕ} (σ s : Perm (Fin m)) (x : Fin m) :
    orb (s⁻¹ * σ * s) x = (orb σ (s x)).map s.symm.toEmbedding := by
  ext y
  rw [mem_map, mem_orb]
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨(σ ^ n) (s x), mem_orb.2 ⟨n, rfl⟩, ?_⟩
    have : (s⁻¹ * σ * s) ^ n = s⁻¹ * σ ^ n * s := by
      rw [show s⁻¹ * σ * s = MulAut.conj s⁻¹ σ by simp only [MulAut.conj_apply, inv_inv], ← map_pow]
      simp
    rw [this]; simp [Perm.mul_apply]
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨n, rfl⟩ := mem_orb.1 hz
    refine ⟨n, ?_⟩
    have : (s⁻¹ * σ * s) ^ n = s⁻¹ * σ ^ n * s := by
      rw [show s⁻¹ * σ * s = MulAut.conj s⁻¹ σ by simp only [MulAut.conj_apply, inv_inv], ← map_pow]
      simp
    rw [this]; simp [Perm.mul_apply]

private theorem Dq_conj {m : ℕ} (σ s : Perm (Fin m)) : Dq (s⁻¹ * σ * s) = Dq σ := by
  unfold Dq
  simp only [orb_conj, card_map]
  exact Equiv.sum_comp s (fun y => wt #(orb σ y))

/-! ### Block exchanges and moves -/

private theorem blockSwap_apply_val {m a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c < m) (i :
    Fin m) :
    (blockSwap a b c hab hbc hc i).1 = shiftPos a b c i.1 := rfl

private theorem blockSwap_inv_apply_val {m a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c < m)
    (j : Fin m) :
    ((blockSwap a b c hab hbc hc)⁻¹ j).1 = shiftPosInv a b c j.1 := rfl

/-- The successor permutation after the transposition with cuts `a < b < c`. -/
private def mv {m : ℕ} (σ : Perm (Fin m)) (a b c : Fin m) : Perm (Fin m) :=
  if h : a < b ∧ b < c then
    (blockSwap a b c h.1 h.2 c.2)⁻¹ * (σ * (swap b c * swap a b)) * blockSwap a b c h.1 h.2 c.2
  else σ

private theorem mv_of_lt {m : ℕ} (σ : Perm (Fin m)) {a b c : Fin m} (hab : a < b) (hbc : b < c) :
    mv σ a b c = (blockSwap a b c hab hbc c.2)⁻¹ * (σ * (swap b c * swap a b)) * blockSwap a b c
      hab hbc c.2 := by
  simp [mv, hab, hbc]

/-! ### Restriction to an invariant set of positions -/

private theorem orb_map_of_semiconj {m k : ℕ} {τ : Perm (Fin m)} {ρ : Perm (Fin k)} (h : Fin k ↪
    Fin m)
    (hh : ∀ i, τ (h i) = h (ρ i)) (i : Fin k) : orb τ (h i) = (orb ρ i).map h := by
  have hp : ∀ n : ℕ, (τ ^ n) (h i) = h ((ρ ^ n) i) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply, ih, hh, pow_succ', Perm.mul_apply]
  ext y
  rw [mem_map, mem_orb]
  constructor
  · rintro ⟨n, rfl⟩; exact ⟨(ρ ^ n) i, mem_orb.2 ⟨n, rfl⟩, (hp n).symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨n, rfl⟩ := mem_orb.1 hz
    exact ⟨n, hp n⟩

private theorem Dq_split {m k : ℕ} {τ : Perm (Fin m)} {ρ : Perm (Fin k)} (h : Fin k ↪ Fin m)
    (hh : ∀ i, τ (h i) = h (ρ i)) :
    Dq τ = Dq ρ + ∑ x ∈ univ \ univ.map h, wt #(orb τ x) := by
  unfold Dq
  rw [← sum_sdiff (subset_univ (univ.map h)), add_comm, sum_map]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [orb_map_of_semiconj h hh, card_map]

/-- Apply a list of moves. -/
private def applyMoves {m : ℕ} (g : Perm (Fin m)) : List (Fin m × Fin m × Fin m) → Perm (Fin m)
  | [] => g
  | x :: l => applyMoves (mv g x.1 x.2.1 x.2.2) l

/-- Every move of the list has its cuts in increasing order. -/
private def ValidMoves {m : ℕ} (l : List (Fin m × Fin m × Fin m)) : Prop :=
  ∀ x ∈ l, x.1 < x.2.1 ∧ x.2.1 < x.2.2

section Restrict

variable {m k : ℕ}

/-- The positions of a configuration after a move on three of its positions. -/
private def emb' (e : Fin k ↪o Fin m) {a b c : Fin k} (hab : a < b) (hbc : b < c) (i : Fin k) :
    Fin m :=
  (blockSwap (e a) (e b) (e c) (e.lt_iff_lt.2 hab) (e.lt_iff_lt.2 hbc) (e c).2)⁻¹
    (e (blockSwap a b c hab hbc c.2 i))

private theorem emb'_val (e : Fin k ↪o Fin m) {a b c : Fin k} (hab : a < b) (hbc : b < c) (i :
    Fin k) :
    (emb' e hab hbc i).1 =
      if i.1 < a.1 then (e i).1
      else if i.1 < a.1 + (c.1 - b.1) then (e (blockSwap a b c hab hbc c.2 i)).1 + (e a).1 - (e b).1
      else if i.1 < c.1 then (e (blockSwap a b c hab hbc c.2 i)).1 + ((e c).1 - (e b).1)
      else (e i).1 := by
  have h1 : ∀ x y : Fin k, x.1 < y.1 ↔ (e x).1 < (e y).1 := fun x y => by
    rw [← Fin.lt_def, ← Fin.lt_def, e.lt_iff_lt]
  have hab' := Fin.lt_def.1 hab
  have hbc' := Fin.lt_def.1 hbc
  unfold emb'
  rw [blockSwap_inv_apply_val]
  generalize hu : blockSwap a b c hab hbc c.2 i = u
  have hu' : u.1 = shiftPos a b c i.1 := by rw [← hu]; rfl
  unfold shiftPos at hu'
  have := h1 u a; have := h1 a u; have := h1 u b; have := h1 b u; have := h1 u c; have := h1 c u
  have := h1 i a; have := h1 a i; have := h1 i c; have := h1 c i
  have hi : (e i).1 = (e u).1 ∨ u ≠ i := by
    by_cases h : u = i
    · left; rw [h]
    · right; exact h
  have hne : u ≠ i → u.1 ≠ i.1 := fun h h' => h (Fin.ext h')
  have heq : u.1 = i.1 → (e u).1 = (e i).1 := fun h => by rw [Fin.ext h]
  unfold shiftPosInv
  split_ifs at hu' ⊢ <;> omega

private theorem emb'_strictMono (e : Fin k ↪o Fin m) {a b c : Fin k} (hab : a < b) (hbc : b < c) :
    StrictMono (emb' e hab hbc) := by
  intro i j hij
  have h1 : ∀ x y : Fin k, x.1 < y.1 ↔ (e x).1 < (e y).1 := fun x y => by
    rw [← Fin.lt_def, ← Fin.lt_def, e.lt_iff_lt]
  have hab' := Fin.lt_def.1 hab
  have hbc' := Fin.lt_def.1 hbc
  have hij' := Fin.lt_def.1 hij
  rw [Fin.lt_def, emb'_val, emb'_val]
  generalize hu : blockSwap a b c hab hbc c.2 i = u
  generalize hv : blockSwap a b c hab hbc c.2 j = v
  have hu' : u.1 = shiftPos a b c i.1 := by rw [← hu]; rfl
  have hv' : v.1 = shiftPos a b c j.1 := by rw [← hv]; rfl
  unfold shiftPos at hu' hv'
  have := h1 u v; have := h1 u a; have := h1 a u; have := h1 u b; have := h1 b u
  have := h1 u c; have := h1 c u; have := h1 v a; have := h1 a v; have := h1 v b; have := h1 b v
  have := h1 v c; have := h1 c v; have := h1 i j; have := h1 i a; have := h1 j a; have := h1 c j
  have := h1 u j; have := h1 i v; have := h1 b j; have := h1 i b; have := h1 a j; have := h1 i c
  have h2 : ∀ x y : Fin k, x.1 ≤ y.1 ↔ (e x).1 ≤ (e y).1 := fun x y => by
    rw [← Fin.le_def, ← Fin.le_def, e.le_iff_le]
  have := h2 c j; have := h2 a i; have := h2 b v; have := h2 b u; have := h2 a u; have := h2 a v
  have := h2 c u; have := h2 c v; have := h2 j c; have := h2 u c
  have := h1 a b; have := h1 b c
  split_ifs at hu' hv' ⊢ <;> omega

private theorem mv_emb' (σ : Perm (Fin m)) (g : Perm (Fin k)) (e : Fin k ↪o Fin m)
    (hσ : ∀ i, σ (e i) = e (g i)) {a b c : Fin k} (hab : a < b) (hbc : b < c) (i : Fin k) :
    mv σ (e a) (e b) (e c) (emb' e hab hbc i) = emb' e hab hbc (mv g a b c i) := by
  rw [mv_of_lt σ (e.lt_iff_lt.2 hab) (e.lt_iff_lt.2 hbc), mv_of_lt g hab hbc]
  simp only [Perm.mul_apply, emb', pa]
  rw [e.injective.swap_apply, e.injective.swap_apply, hσ]

private theorem not_mem_range_apply (σ : Perm (Fin m)) (g : Perm (Fin k)) (e : Fin k ↪o Fin m)
    (hσ : ∀ i, σ (e i) = e (g i)) {y : Fin m} (hy : y ∉ Set.range e) : σ y ∉ Set.range e := by
  rintro ⟨i, hi⟩
  apply hy
  refine ⟨g⁻¹ i, ?_⟩
  have := hσ (g⁻¹ i)
  rw [pa, hi] at this
  exact σ.injective this

private theorem mv_blk_inv_of_not_mem (σ : Perm (Fin m)) (e : Fin k ↪o Fin m) {a b c : Fin k}
    (hab : a < b) (hbc : b < c) {y : Fin m} (hy : y ∉ Set.range e) :
    mv σ (e a) (e b) (e c)
        ((blockSwap (e a) (e b) (e c) (e.lt_iff_lt.2 hab) (e.lt_iff_lt.2 hbc) (e c).2)⁻¹ y) =
      (blockSwap (e a) (e b) (e c) (e.lt_iff_lt.2 hab) (e.lt_iff_lt.2 hbc) (e c).2)⁻¹ (σ y) := by
  rw [mv_of_lt σ (e.lt_iff_lt.2 hab) (e.lt_iff_lt.2 hbc)]
  simp only [Perm.mul_apply, pa]
  have ha : y ≠ e a := fun h => hy ⟨a, h.symm⟩
  have hb : y ≠ e b := fun h => hy ⟨b, h.symm⟩
  have hc : y ≠ e c := fun h => hy ⟨c, h.symm⟩
  rw [swap_apply_of_ne_of_ne ha hb, swap_apply_of_ne_of_ne hb hc]

/-- The embedding of a configuration after a move. -/
private def embE' (e : Fin k ↪o Fin m) {a b c : Fin k} (hab : a < b) (hbc : b < c) : Fin k ↪o Fin
    m :=
  OrderEmbedding.ofStrictMono (emb' e hab hbc) (emb'_strictMono e hab hbc)

private theorem embE'_apply (e : Fin k ↪o Fin m) {a b c : Fin k} (hab : a < b) (hbc : b < c) (i :
    Fin k) :
    embE' e hab hbc i = emb' e hab hbc i := rfl

private theorem Dq_mv_sub (σ : Perm (Fin m)) (g : Perm (Fin k)) (e : Fin k ↪o Fin m)
    (hσ : ∀ i, σ (e i) = e (g i)) {a b c : Fin k} (hab : a < b) (hbc : b < c) :
    Dq (mv σ (e a) (e b) (e c)) - Dq σ = Dq (mv g a b c) - Dq g := by
  set B := blockSwap (e a) (e b) (e c) (e.lt_iff_lt.2 hab) (e.lt_iff_lt.2 hbc) (e c).2 with hB
  have h1 := Dq_split (τ := σ) (ρ := g) e.toEmbedding hσ
  have h2 := Dq_split (τ := mv σ (e a) (e b) (e c)) (ρ := mv g a b c)
    (embE' e hab hbc).toEmbedding (fun i => mv_emb' σ g e hσ hab hbc i)
  -- the complements correspond under B⁻¹
  have hcomp : univ \ univ.map (embE' e hab hbc).toEmbedding =
      (univ \ univ.map e.toEmbedding).map B.symm.toEmbedding := by
    ext x
    simp only [mem_sdiff, mem_univ, true_and, mem_map, RelEmbedding.coe_toEmbedding,
      Equiv.coe_toEmbedding, not_exists]
    constructor
    · intro hx
      refine ⟨B x, fun i hi => ?_, by simp [B]⟩
      apply hx ((blockSwap a b c hab hbc c.2)⁻¹ i)
      rw [embE'_apply, emb']
      simp only [pa]
      rw [hi, ← hB]; simp
    · rintro ⟨y, hy, rfl⟩ i hi
      rw [embE'_apply, emb'] at hi
      apply hy (blockSwap a b c hab hbc c.2 i)
      rw [← hB] at hi
      have := congrArg B hi
      simpa using this
  have hpow : ∀ y, y ∉ Set.range e → ∀ n : ℕ,
      (mv σ (e a) (e b) (e c) ^ n) (B⁻¹ y) = B⁻¹ ((σ ^ n) y) := by
    intro y hy n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hn : (σ ^ n) y ∉ Set.range e := by
        clear ih
        induction n with
        | zero => simpa using hy
        | succ n ihn => rw [pow_succ', Perm.mul_apply]; exact not_mem_range_apply σ g e hσ ihn
      rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
      exact mv_blk_inv_of_not_mem σ e hab hbc hn
  have horb : ∀ y, y ∉ Set.range e →
      #(orb (mv σ (e a) (e b) (e c)) (B⁻¹ y)) = #(orb σ y) := by
    intro y hy
    have : orb (mv σ (e a) (e b) (e c)) (B⁻¹ y) = (orb σ y).map B.symm.toEmbedding := by
      ext z
      rw [mem_map, mem_orb]
      constructor
      · rintro ⟨n, rfl⟩
        exact ⟨(σ ^ n) y, mem_orb.2 ⟨n, rfl⟩, by rw [hpow y hy n]; rfl⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨n, rfl⟩ := mem_orb.1 hw
        exact ⟨n, hpow y hy n⟩
    rw [this, card_map]
  have hsum : ∑ x ∈ univ \ univ.map (embE' e hab hbc).toEmbedding,
      wt #(orb (mv σ (e a) (e b) (e c)) x) =
      ∑ y ∈ univ \ univ.map e.toEmbedding, wt #(orb σ y) := by
    rw [hcomp, sum_map]
    refine sum_congr rfl fun y hy => ?_
    have hy' : y ∉ Set.range e := by
      simp only [mem_sdiff, mem_univ, true_and, mem_map, RelEmbedding.coe_toEmbedding,
        not_exists] at hy
      rintro ⟨i, rfl⟩; exact hy i rfl
    simp only [Equiv.coe_toEmbedding]
    rw [show B.symm y = B⁻¹ y from rfl, horb y hy']
  rw [h1, h2, hsum]; ring

private theorem orb_card_mv_blk_inv (σ : Perm (Fin m)) (g : Perm (Fin k)) (e : Fin k ↪o Fin m)
    (hσ : ∀ i, σ (e i) = e (g i)) {a b c : Fin k} (hab : a < b) (hbc : b < c) {y : Fin m}
    (hy : y ∉ Set.range e) :
    #(orb (mv σ (e a) (e b) (e c))
      ((blockSwap (e a) (e b) (e c) (e.lt_iff_lt.2 hab) (e.lt_iff_lt.2 hbc) (e c).2)⁻¹ y)) =
      #(orb σ y) := by
  set B := blockSwap (e a) (e b) (e c) (e.lt_iff_lt.2 hab) (e.lt_iff_lt.2 hbc) (e c).2 with hB
  have hpow : ∀ n : ℕ, (mv σ (e a) (e b) (e c) ^ n) (B⁻¹ y) = B⁻¹ ((σ ^ n) y) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hn : (σ ^ n) y ∉ Set.range e := by
        clear ih
        induction n with
        | zero => simpa using hy
        | succ n ihn => rw [pow_succ', Perm.mul_apply]; exact not_mem_range_apply σ g e hσ ihn
      rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
      exact mv_blk_inv_of_not_mem σ e hab hbc hn
  have : orb (mv σ (e a) (e b) (e c)) (B⁻¹ y) = (orb σ y).map B.symm.toEmbedding := by
    ext z
    rw [mem_map, mem_orb]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨(σ ^ n) y, mem_orb.2 ⟨n, rfl⟩, by rw [hpow n]; rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨n, rfl⟩ := mem_orb.1 hw
      exact ⟨n, hpow n⟩
  rw [this, card_map]

private theorem blk_inv_not_mem_range (e : Fin k ↪o Fin m) {a b c : Fin k} (hab : a < b) (hbc :
    b < c)
    {y : Fin m} (hy : y ∉ Set.range e) :
    (blockSwap (e a) (e b) (e c) (e.lt_iff_lt.2 hab) (e.lt_iff_lt.2 hbc) (e c).2)⁻¹ y ∉
      Set.range (embE' e hab hbc) := by
  rintro ⟨i, hi⟩
  apply hy
  refine ⟨blockSwap a b c hab hbc c.2 i, ?_⟩
  rw [embE'_apply, emb'] at hi
  have := congrArg (blockSwap (e a) (e b) (e c) (e.lt_iff_lt.2 hab) (e.lt_iff_lt.2 hbc) (e c).2) hi
  simpa [pa] using this

private theorem emb'_ne_zero (e : Fin k ↪o Fin m) {a b c : Fin k} (hab : a < b) (hbc : b < c)
    (h0 : ∀ i, (e i).1 ≠ 0) (i : Fin k) : (emb' e hab hbc i).1 ≠ 0 := by
  unfold emb'
  rw [blockSwap_inv_apply_val]
  have := h0 (blockSwap a b c hab hbc c.2 i)
  have := h0 a
  unfold shiftPosInv; split_ifs <;> omega

/-- Moves of a configuration lift to moves of a permutation containing it. -/
private theorem lift_moves : ∀ (l : List (Fin k × Fin k × Fin k)) (σ : Perm (Fin m))
    (g : Perm (Fin k)) (e : Fin k ↪o Fin m), (∀ i, σ (e i) = e (g i)) → ValidMoves l →
    (∀ i, (e i).1 ≠ 0) →
    ∃ L : List (Fin m × Fin m × Fin m), L.length = l.length ∧ ValidMoves L ∧
      (∀ x ∈ L, x.1.1 ≠ 0) ∧ Dq (applyMoves σ L) - Dq σ = Dq (applyMoves g l) - Dq g ∧
      (∀ y ∉ Set.range e, Even #(orb σ y) → ∃ z, Even #(orb (applyMoves σ L) z))
  | [], σ, g, e, _, _, _ => ⟨[], rfl, by simp [ValidMoves], by simp, by simp [applyMoves],
      fun y _ hy => ⟨y, by simpa [applyMoves] using hy⟩⟩
  | (a, b, c) :: l, σ, g, e, hσ, hv, h0 => by
    have hab : a < b := (hv (a, b, c) List.mem_cons_self).1
    have hbc : b < c := (hv (a, b, c) List.mem_cons_self).2
    obtain ⟨L, hlen, hvL, h0L, hD, hev⟩ := lift_moves l (mv σ (e a) (e b) (e c)) (mv g a b c)
      (embE' e hab hbc) (fun i => mv_emb' σ g e hσ hab hbc i)
      (fun x hx => hv x (List.mem_cons_of_mem _ hx)) (fun i => emb'_ne_zero e hab hbc h0 i)
    refine ⟨(e a, e b, e c) :: L, by simp [hlen], ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨e.lt_iff_lt.2 hab, e.lt_iff_lt.2 hbc⟩
      · exact hvL x hx
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h0 a
      · exact h0L x hx
    · simp only [applyMoves]
      have := Dq_mv_sub σ g e hσ hab hbc
      linarith
    · intro y hy hey
      simp only [applyMoves]
      exact hev _ (blk_inv_not_mem_range e hab hbc hy)
        (by rw [orb_card_mv_blk_inv σ g e hσ hab hbc hy]; exact hey)

end Restrict

/-- `p` lies strictly inside the cyclic arc that runs upward from `x` to `y`. -/
private def inArc {k : ℕ} (p x y : Fin k) : Prop := if x < y then x < p ∧ p < y else x < p ∨ p < y

private instance {k : ℕ} (p x y : Fin k) : Decidable (inArc p x y) := by
  unfold inArc; infer_instance

end Diameter
section FramedDiameter

open Equiv Finset

variable {n : ℕ} {q : List ℕ}

private theorem Framed.cyc_after (h : Framed n q) {a b c : ℕ} (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hc : c ≤ n + 1) :
    (h.after ha hab hbc hc).cyc =
      mv h.cyc ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ := by
  rw [h.cyc_transposition (h.after ha hab hbc hc) ha hab hbc hc,
    mv_of_lt h.cyc (Fin.mk_lt_mk.2 hab) (Fin.mk_lt_mk.2 hbc)]

private theorem finRotate_pow_val (t : ℕ) (z : Fin (n + 2)) :
    ((finRotate (n + 2) ^ t) z).1 = (z.1 + t) % (n + 2) := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt z.2]
  | succ t ih =>
    rw [pow_succ', Perm.mul_apply, finRotate_val, ih, ← Nat.add_assoc,
      Nat.add_mod (z.1 + t) 1, Nat.mod_eq_of_lt (show 1 < n + 2 by omega)]
    generalize hw : (z.1 + t) % (n + 2) = w
    have h2 : w < n + 2 := hw ▸ Nat.mod_lt _ (by omega)
    split_ifs with h
    · rw [h, show n + 1 + 1 = n + 2 by omega, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega)]

private theorem Framed.toPerm_eq_one_of_cyc (h : Framed n q) (h1 : h.cyc = 1) : h.toPerm = 1 := by
  have hc : h.toPerm⁻¹ * finRotate (n + 2) * h.toPerm = finRotate (n + 2) := by
    have e : h.toPerm⁻¹ * finRotate (n + 2) * h.toPerm =
        h.cyc * finRotate (n + 2) := by unfold Framed.cyc; group
    rw [e, h1, one_mul]
  have hcomm : ∀ x, h.toPerm (finRotate (n + 2) x) = finRotate (n + 2) (h.toPerm x) := by
    intro x
    have := congrArg (fun σ : Perm (Fin (n + 2)) => h.toPerm (σ x)) hc
    simp only [Perm.mul_apply, pa] at this
    exact this.symm
  have h0 : h.toPerm 0 = 0 := Fin.ext (by rw [h.toPerm_apply_val]; exact h.getElem_zero)
  have hp : ∀ t : ℕ, h.toPerm ((finRotate (n + 2) ^ t) 0) = (finRotate (n + 2) ^ t) 0 := by
    intro t
    induction t with
    | zero => simpa using h0
    | succ t ih => rw [pow_succ', Perm.mul_apply, hcomm, ih]
  ext x
  have hx : (finRotate (n + 2) ^ x.1) 0 = x :=
    Fin.ext (by rw [finRotate_pow_val]; simp [Nat.mod_eq_of_lt x.2])
  have := hp x.1
  rw [hx] at this
  rw [this]; rfl

private theorem Framed.eq_range_of_cyc (h : Framed n q) (h1 : h.cyc = 1) :
    q = List.range (n + 2) := by
  have hp := h.toPerm_eq_one_of_cyc h1
  apply List.ext_getElem
  · rw [h.length_eq, List.length_range]
  · intro i hi1 hi2
    rw [List.getElem_range]
    have := congrArg (fun σ : Perm (Fin (n + 2)) => (σ ⟨i, by rw [h.length_eq] at hi1; exact
      hi1⟩).1) hp
    simp only [h.toPerm_apply_val] at this
    simpa using this

/-- Cyclic offset of `p` from `x` among the positions `0, …, n + 1`. -/
private def off (x p : Fin (n + 2)) : ℕ := if x.1 ≤ p.1 then p.1 - x.1 else n + 2 - x.1 + p.1

private theorem inArc_iff_off {x y p : Fin (n + 2)} (hxy : x ≠ y) :
    inArc p x y ↔ 0 < off x p ∧ off x p < off x y := by
  have hxy' : x.1 ≠ y.1 := fun h => hxy (Fin.ext h)
  unfold inArc off
  have := x.2; have := y.2; have := p.2
  simp only [Fin.lt_def]
  split_ifs <;> omega

private theorem Framed.cyc_finRotate (h : Framed n q) (p : Fin (n + 2)) :
    h.cyc (finRotate (n + 2) p) = h.toPerm⁻¹ (finRotate (n + 2) (h.toPerm p)) := by
  simp [Framed.cyc, Perm.mul_apply]

/-- **A gap of an alternating cycle is crossed.** If `cyc y = x` for distinct positions, the open
cyclic arc from `x` to `y` is not closed under `cyc`. -/
private theorem Framed.exists_cross (h : Framed n q) {x y : Fin (n + 2)} (hxy : x ≠ y)
    (hy : h.cyc y = x) : ∃ j, inArc j x y ∧ ¬ inArc (h.cyc j) x y := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  have hxy' : x.1 ≠ y.1 := fun h => hxy (Fin.ext h)
  have hL1 : 0 < off x y := by
    simp only [off]; have := x.2; have := y.2; split_ifs <;> omega
  have hL2 : off x y < n + 2 := by simp only [off]; have := x.2; have := y.2; split_ifs <;> omega
  -- the values `v t = π x + t`
  have hv : ∀ t : ℕ, h.toPerm⁻¹ (finRotate (n + 2) (h.toPerm (h.toPerm⁻¹
      ((finRotate (n + 2) ^ t) (h.toPerm x))))) =
      h.toPerm⁻¹ ((finRotate (n + 2) ^ (t + 1)) (h.toPerm x)) := by
    intro t; rw [pa, pow_succ', Perm.mul_apply]
  have hdist : ∀ t s : ℕ, t < n + 2 → s < n + 2 →
      (finRotate (n + 2) ^ t) (h.toPerm x) = (finRotate (n + 2) ^ s) (h.toPerm x) → t = s := by
    intro t s ht hs hts
    have := congrArg Fin.val hts
    rw [finRotate_pow_val, finRotate_pow_val] at this
    have h1 : (h.toPerm x).1 + t ≡ (h.toPerm x).1 + s [MOD n + 2] := this
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' _ h1) ht hs
  -- the last position of the arc is never reached
  have hlast : ∀ t, t + 1 ≤ off x y →
      off x (h.toPerm⁻¹ ((finRotate (n + 2) ^ t) (h.toPerm x))) ≠ off x y - 1 := by
    intro t ht he
    have hr : finRotate (n + 2) (h.toPerm⁻¹ ((finRotate (n + 2) ^ t) (h.toPerm x))) = y := by
      apply Fin.ext
      rw [finRotate_val]
      have := x.2; have := y.2
      have := (h.toPerm⁻¹ ((finRotate (n + 2) ^ t) (h.toPerm x))).2
      simp only [off] at he
      split_ifs at he ⊢ <;> omega
    have h2 : h.cyc y = h.toPerm⁻¹ ((finRotate (n + 2) ^ (t + 1)) (h.toPerm x)) := by
      rw [← hr, h.cyc_finRotate, hv t]
    rw [hy] at h2
    have h3 : (finRotate (n + 2) ^ (t + 1)) (h.toPerm x) = (finRotate (n + 2) ^ 0) (h.toPerm x)
      := by
      have := congrArg h.toPerm h2
      rw [pa] at this
      rw [← this]; rfl
    have := hdist (t + 1) 0 (by omega) (by omega) h3
    omega
  have hin : ∀ t, t < off x y →
      off x (h.toPerm⁻¹ ((finRotate (n + 2) ^ t) (h.toPerm x))) < off x y - 1 := by
    intro t ht
    induction t with
    | zero =>
      have h0 : h.toPerm⁻¹ ((finRotate (n + 2) ^ 0) (h.toPerm x)) = x := by simp [ip]
      have hl := hlast 0 (by omega)
      rw [h0] at hl ⊢
      have : off x x = 0 := by simp [off]
      omega
    | succ t ih =>
      have ih' := ih (by omega)
      have harc : inArc (finRotate (n + 2) (h.toPerm⁻¹ ((finRotate (n + 2) ^ t) (h.toPerm x)))) x
        y := by
        rw [inArc_iff_off hxy]
        have := x.2; have := y.2
        have := (h.toPerm⁻¹ ((finRotate (n + 2) ^ t) (h.toPerm x))).2
        simp only [off] at ih' ⊢
        rw [finRotate_val]
        split_ifs at ih' ⊢ <;> omega
      have h2 := hcon _ harc
      rw [h.cyc_finRotate, hv t, inArc_iff_off hxy] at h2
      have := hlast (t + 1) (by omega)
      omega
  -- pigeonhole
  have hinj : Set.InjOn (fun t => h.toPerm⁻¹ ((finRotate (n + 2) ^ t) (h.toPerm x)))
      (range (off x y) : Finset ℕ) := by
    intro t ht s hs hts
    simp only [coe_range, Set.mem_Iio] at ht hs
    exact hdist t s (by omega) (by omega) (h.toPerm⁻¹.injective hts)
  have hmaps : ∀ t ∈ range (off x y), h.toPerm⁻¹ ((finRotate (n + 2) ^ t) (h.toPerm x)) ∈
      univ.filter (fun p => off x p < off x y - 1) := by
    intro t ht; simp only [mem_filter, mem_univ, true_and]; exact hin t (mem_range.1 ht)
  have hc1 := card_le_card_of_injOn _ hmaps hinj
  have hc2 : #(univ.filter (fun p : Fin (n + 2) => off x p < off x y - 1)) ≤ off x y - 1 := by
    have hmaps2 : ∀ p ∈ univ.filter (fun p : Fin (n + 2) => off x p < off x y - 1),
        off x p ∈ range (off x y - 1) := by
      intro p hp; simp only [mem_filter, mem_univ, true_and] at hp; exact mem_range.2 hp
    have hinj2 : Set.InjOn (off x)
        (univ.filter (fun p : Fin (n + 2) => off x p < off x y - 1) : Set (Fin (n + 2))) := by
      intro p _ p' _ hpp
      apply Fin.ext
      have := x.2; have := p.2; have := p'.2
      simp only [off] at hpp
      split_ifs at hpp <;> omega
    simpa using card_le_card_of_injOn _ hmaps2 hinj2
  simp only [card_range] at hc1
  omega

/-! ### Even cycles come in pairs -/

private theorem support_cycleOf_eq_orb {m : ℕ} (σ : Perm (Fin m)) {a : Fin m} (ha : a ∈ σ.support) :
    (σ.cycleOf a).support = orb σ a := by
  ext y; rw [Perm.mem_support_cycleOf_iff, mem_orb_iff_sameCycle]; simp [ha]

private theorem exists_other_even {m : ℕ} (σ : Perm (Fin m)) (hs : Perm.sign σ = 1) {x : Fin m}
    (hx : Even #(orb σ x)) : ∃ y, y ∉ orb σ x ∧ Even #(orb σ y) := by
  by_contra hcon
  simp only [not_exists, not_and, Nat.not_even_iff_odd] at hcon
  have hσx : σ x ≠ x := by
    intro h
    have : orb σ x = {x} := by
      ext y; rw [mem_orb, mem_singleton]
      simp [Perm.pow_apply_eq_self_of_apply_eq_self h, eq_comm]
    rw [this, card_singleton] at hx; exact absurd hx (by decide)
  have hxs : x ∈ σ.support := Perm.mem_support.2 hσx
  have hmem := Perm.cycleOf_mem_cycleFactorsFinset_iff.2 hxs
  have hrest : ∀ c ∈ σ.cycleFactorsFinset.erase (σ.cycleOf x), Odd #c.support := by
    intro c hc
    obtain ⟨hne, hc'⟩ := Finset.mem_erase.1 hc
    obtain ⟨a, ha⟩ := (Perm.mem_cycleFactorsFinset_iff.1 hc').1.nonempty_support
    have has : a ∈ σ.support := Perm.mem_cycleFactorsFinset_support_le hc' ha
    have hca := Perm.cycle_is_cycleOf ha hc'
    have ha' : a ∉ orb σ x := by
      intro hax
      apply hne
      rw [hca]
      exact (mem_orb_iff_sameCycle.1 hax).cycleOf_eq.symm
    rw [hca, support_cycleOf_eq_orb σ has]
    exact hcon a ha'
  have hsign := Perm.sign_of_cycleType' σ
  rw [Perm.cycleType_def, Multiset.map_map] at hsign
  have : (Multiset.map ((fun n => -(-1 : ℤˣ) ^ n) ∘ Finset.card ∘ Perm.support)
      σ.cycleFactorsFinset.val).prod =
      ∏ c ∈ σ.cycleFactorsFinset, -(-1 : ℤˣ) ^ #c.support := rfl
  rw [this, ← Finset.mul_prod_erase _ _ hmem, support_cycleOf_eq_orb σ hxs, hx.neg_one_pow,
    Finset.prod_eq_one (fun c hc => by rw [(hrest c hc).neg_one_pow, neg_neg])] at hsign
  rw [hs] at hsign
  exact absurd hsign (by decide)

private theorem Framed.sign_cyc (h : Framed n q) : Perm.sign h.cyc = 1 := by
  simp only [Framed.cyc, map_mul, map_inv]
  rw [mul_right_comm _ (Perm.sign (finRotate (n + 2))), inv_mul_cancel, one_mul, mul_inv_cancel]

end FramedDiameter

open MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions

/-! ### Projecting a sorting sequence after deletion -/

private theorem filter_split (l : List ℕ) (keep : ℕ → Bool) (i : ℕ) :
    l.filter keep = (l.take i).filter keep ++ (l.drop i).filter keep := by
  rw [← List.filter_append, List.take_append_drop]

private theorem filter_take (l : List ℕ) (keep : ℕ → Bool) (i : ℕ) :
    (l.take i).filter keep = (l.filter keep).take ((l.take i).filter keep).length := by
  rw [filter_split l keep i, List.take_left]

private theorem filter_drop (l : List ℕ) (keep : ℕ → Bool) (i : ℕ) :
    (l.drop i).filter keep = (l.filter keep).drop ((l.take i).filter keep).length := by
  rw [filter_split l keep i, List.drop_left]

private theorem filter_middle (l : List ℕ) (keep : ℕ → Bool) {i j : ℕ} (hij : i ≤ j) :
    ((l.drop i).take (j - i)).filter keep =
      ((l.filter keep).drop ((l.take i).filter keep).length).take
        (((l.take j).filter keep).length - ((l.take i).filter keep).length) := by
  have h₁ : l.take j = l.take i ++ (l.drop i).take (j - i) := by
    rw [← List.take_add]; congr 1; omega
  have h₂ : (l.take j).filter keep =
      (l.take i).filter keep ++ ((l.drop i).take (j - i)).filter keep := by
    rw [h₁, List.filter_append]
  have h₃ : (l.filter keep).take ((l.take j).filter keep).length =
      (l.filter keep).take ((l.take i).filter keep).length ++
        ((l.drop i).take (j - i)).filter keep := by
    rw [← filter_take, ← filter_take, h₂]
  have h₄ := congrArg (List.drop ((l.take i).filter keep).length) h₃
  rw [List.drop_take] at h₄
  have hle : ((l.take i).filter keep).length ≤ (l.filter keep).length := by
    rw [filter_split l keep i, List.length_append]; omega
  rw [h₄, List.drop_append, List.length_take, Nat.min_eq_left hle, Nat.sub_self,
    List.drop_zero, List.drop_take, Nat.sub_self, List.take_zero, List.nil_append]

private theorem filter_transposition (l : List ℕ) (keep : ℕ → Bool) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (transposition l a b c).filter keep =
      transposition (l.filter keep) ((l.take a).filter keep).length
        ((l.take b).filter keep).length ((l.take c).filter keep).length := by
  have hle : ((l.take a).filter keep).length ≤ (l.filter keep).length := by
    rw [filter_split l keep a, List.length_append]; omega
  unfold transposition
  rw [List.filter_append, List.filter_append, List.filter_append, filter_take l keep a,
    filter_middle l keep hbc, filter_middle l keep hab, filter_drop l keep c]
  simp only [List.length_take, Nat.min_eq_left hle]

private theorem map_transposition (l : List ℕ) (f : ℕ → ℕ) (a b c : ℕ) :
    (transposition l a b c).map f = transposition (l.map f) a b c := by
  simp [transposition, List.map_take, List.map_drop]

private theorem transposition_eq_self_left (l : List ℕ) {a c : ℕ} (hac : a ≤ c) :
    transposition l a a c = l := by
  simp only [transposition, Nat.sub_self, List.take_zero, List.append_nil, ← List.take_add]
  rw [show a + (c - a) = c by omega, List.take_append_drop]

private theorem transposition_eq_self_right (l : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    transposition l a b b = l := by
  simp only [transposition, Nat.sub_self, List.take_zero, List.append_nil, ← List.take_add]
  rw [show a + (b - a) = b by omega, List.take_append_drop]

private theorem filtered_prefix_mono (l : List ℕ) (keep : ℕ → Bool) :
    Monotone fun i => ((l.take i).filter keep).length := by
  intro i j hij
  change ((l.take i).filter keep).length ≤ ((l.take j).filter keep).length
  have h : l.take j = l.take i ++ (l.drop i).take (j - i) := by
    rw [← List.take_add, show i + (j - i) = j by omega]
  rw [h, List.filter_append, List.length_append]
  omega

private theorem filtered_prefix_bounds {n : ℕ} {l : List ℕ} (h : Framed n l)
    (keep : ℕ → Bool) (h₀ : keep 0 = true) (hₙ : keep (n + 1) = true)
    {a c : ℕ} (ha : 0 < a) (hc : c ≤ n + 1) :
    0 < ((l.take a).filter keep).length ∧ ((l.take c).filter keep).length < (l.filter
      keep).length := by
  constructor
  · have hm : 0 ∈ l.take a := by
      have hi : 0 < (l.take a).length := by simp [h.length_eq]; omega
      have he := List.getElem_mem (l := l.take a) (n := 0) hi
      rwa [List.getElem_take, h.getElem_zero] at he
    exact List.length_pos_of_mem (List.mem_filter.2 ⟨hm, h₀⟩)
  · have hm : n + 1 ∈ l.drop c := by
      have hi : n + 1 - c < (l.drop c).length := by simp [h.length_eq]; omega
      have he := List.getElem_mem (l := l.drop c) (n := n + 1 - c) hi
      simpa only [List.getElem_drop, show c + (n + 1 - c) = n + 1 by omega, h.getElem_last] using he
    have hp := List.length_pos_of_mem (List.mem_filter.2 ⟨hm, hₙ⟩)
    rw [filter_split l keep c, List.length_append]
    omega

private def project (keep : ℕ → Bool) (f : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  (l.filter keep).map f

private def LegalMoves (l : List ℕ) (moves : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ o ∈ moves, 0 < o.1 ∧ o.1 < o.2.1 ∧ o.2.1 < o.2.2 ∧ o.2.2 < l.length

private def runMoves (l : List ℕ) (moves : List (ℕ × ℕ × ℕ)) : List ℕ :=
  moves.foldl (fun q o => transposition q o.1 o.2.1 o.2.2) l

/-- Erasing entries and relabelling projects each legal transposition to either a legal
transposition or the identity, provided neither frame entry is erased. -/
private theorem project_moves (keep : ℕ → Bool) (f : ℕ → ℕ) {n : ℕ}
    (h₀ : keep 0 = true) (hₙ : keep (n + 1) = true) (moves : List (ℕ × ℕ × ℕ))
    {l : List ℕ} (h : Framed n l) (hv : LegalMoves l moves) :
    ∃ moves', moves'.length ≤ moves.length ∧ LegalMoves (project keep f l) moves' ∧
      runMoves (project keep f l) moves' = project keep f (runMoves l moves) := by
  induction moves generalizing l with
  | nil => exact ⟨[], Nat.le_refl _, by simp [LegalMoves], rfl⟩
  | cons o moves ih =>
    obtain ⟨a, b, c⟩ := o
    obtain ⟨ha, hab, hbc, hc⟩ := hv _ List.mem_cons_self
    have hc' : c ≤ n + 1 := by change c < l.length at hc; rw [h.length_eq] at hc; omega
    let l' := transposition l a b c
    have h' : Framed n l' := h.after ha hab hbc hc'
    have hv' : LegalMoves l' moves := by
      intro t ht
      rw [h'.length_eq, ← h.length_eq]
      exact hv t (List.mem_cons_of_mem _ ht)
    obtain ⟨moves', hlen, hv', hrun⟩ := ih h' hv'
    let A := ((l.take a).filter keep).length
    let B := ((l.take b).filter keep).length
    let C := ((l.take c).filter keep).length
    have hAB : A ≤ B := filtered_prefix_mono l keep hab.le
    have hBC : B ≤ C := filtered_prefix_mono l keep hbc.le
    have ⟨hA, hC⟩ := filtered_prefix_bounds h keep h₀ hₙ ha hc'
    have hstep : project keep f l' = transposition (project keep f l) A B C := by
      simp only [l', project, filter_transposition l keep hab.le hbc.le, map_transposition, A, B, C]
    have hgoal : project keep f (runMoves l ((a, b, c) :: moves)) =
        runMoves (project keep f l') moves' := hrun.symm
    by_cases hab' : A = B
    · rw [← hab', transposition_eq_self_left _ (hab' ▸ hBC)] at hstep
      rw [hstep] at hv' hgoal
      exact ⟨moves', by simp; omega, hv', hgoal.symm⟩
    by_cases hbc' : B = C
    · rw [← hbc', transposition_eq_self_right _ hAB] at hstep
      rw [hstep] at hv' hgoal
      exact ⟨moves', by simp; omega, hv', hgoal.symm⟩
    have hlen' : (project keep f l').length = (project keep f l).length := by
      simp only [project, List.length_map]
      exact (List.Perm.filter keep (h'.perm.trans h.perm.symm)).length_eq
    refine ⟨(A, B, C) :: moves', by simpa using hlen, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨hA, lt_of_le_of_ne hAB hab', lt_of_le_of_ne hBC hbc', by
          simpa [project, C] using hC⟩
      · rw [← hlen']
        exact hv' t ht
    · change runMoves (transposition (project keep f l) A B C) moves' = _
      rw [← hstep, hgoal]

open Equiv

/-! ### Inserting a letter to split a long cycle -/

private def permWord {k : ℕ} (f : Perm (Fin k)) : List ℕ :=
  List.ofFn fun i => (f i).val

private theorem permWord_length {k : ℕ} (f : Perm (Fin k)) : (permWord f).length = k := by
  simp [permWord]

private theorem permWord_getElem {k : ℕ} (f : Perm (Fin k)) (i : ℕ)
    (hi : i < (permWord f).length) :
    (permWord f)[i] = (f ⟨i, by rwa [permWord_length] at hi⟩).val := by
  exact List.getElem_ofFn hi

private theorem permWord_perm_range {k : ℕ} (f : Perm (Fin k)) :
    (permWord f).Perm (List.range k) := by
  unfold permWord
  apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn_ofInjective (Fin.val_injective.comp
    f.injective))
    List.nodup_range).2
  intro i
  rw [List.mem_ofFn', List.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    exact (f j).isLt
  · intro hi
    obtain ⟨j, hj⟩ := f.surjective ⟨i, hi⟩
    exact ⟨j, congrArg Fin.val hj⟩

private theorem framed_permWord {n : ℕ} (f : Perm (Fin (n + 2)))
    (h₀ : f 0 = 0) (h₁ : f (Fin.last (n + 1)) = Fin.last (n + 1)) : Framed n (permWord f) := by
  refine ⟨permWord_length f, permWord_perm_range f, ?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ (by simp [permWord_length]), permWord_getElem]
    exact congrArg Fin.val h₀
  · rw [List.getD_eq_getElem _ _ (by simp [permWord_length]), permWord_getElem]
    exact congrArg Fin.val h₁

private theorem toPerm_permWord {n : ℕ} {f : Perm (Fin (n + 2))}
    (h : Framed n (permWord f)) : h.toPerm = f := by
  refine Equiv.ext fun i => Fin.ext ?_
  rw [h.toPerm_apply_val, permWord_getElem]

private theorem permWord_toPerm {n : ℕ} {p : List ℕ} (h : Framed n p) :
    permWord h.toPerm = p := by
  apply List.ext_getElem
  · rw [permWord_length, h.length_eq]
  · intro i hi hi'
    rw [permWord_getElem, h.toPerm_apply_val]

/-- Insert a new entry at position `a`, with rank `b` in the sorted word. -/
private def insertPerm {k : ℕ} (f : Perm (Fin k)) (a b : Fin (k + 1)) : Perm (Fin (k + 1)) :=
  (finSuccEquiv' a).trans (f.optionCongr.trans (finSuccEquiv' b).symm)

@[simp] private theorem insertPerm_at {k : ℕ} (f : Perm (Fin k)) (a b : Fin (k + 1)) :
    insertPerm f a b a = b := by simp [insertPerm]

@[simp] private theorem insertPerm_succAbove {k : ℕ} (f : Perm (Fin k)) (a b : Fin (k + 1))
    (i : Fin k) : insertPerm f a b (a.succAbove i) = b.succAbove (f i) := by
  simp [insertPerm]

private theorem insertPerm_framed {n : ℕ} {p : List ℕ} (h : Framed n p) {a b : Fin (n + 2)}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    Framed (n + 1) (permWord (insertPerm h.toPerm a.castSucc b.castSucc)) := by
  have ha₀ : a.castSucc ≠ 0 := fun e => ha (Fin.ext (congrArg (Fin.val : Fin (n + 3) → ℕ) e))
  have hb₀ : b.castSucc ≠ 0 := fun e => hb (Fin.ext (congrArg (Fin.val : Fin (n + 3) → ℕ) e))
  have h₀ : h.toPerm 0 = 0 := Fin.ext (by rw [h.toPerm_apply_val]; exact h.getElem_zero)
  have h₁ : h.toPerm (Fin.last (n + 1)) = Fin.last (n + 1) :=
    Fin.ext (by rw [h.toPerm_apply_val]; exact h.getElem_last)
  refine framed_permWord _ ?_ ?_
  · rw [← Fin.succAbove_ne_zero_zero ha₀, insertPerm_succAbove, h₀,
      Fin.succAbove_ne_zero_zero ha₀, Fin.succAbove_ne_zero_zero hb₀]
  · have ha₁ : a.castSucc ≠ Fin.last (n + 2) := (Fin.castSucc_lt_last _).ne
    have hb₁ : b.castSucc ≠ Fin.last (n + 2) := (Fin.castSucc_lt_last _).ne
    calc
      insertPerm h.toPerm a.castSucc b.castSucc (Fin.last (n + 2)) =
          insertPerm h.toPerm a.castSucc b.castSucc (a.castSucc.succAbove (Fin.last (n + 1))) :=
        congrArg _ (Fin.succAbove_ne_last_last ha₁).symm
      _ = Fin.last (n + 2) := by rw [insertPerm_succAbove, h₁, Fin.succAbove_ne_last_last hb₁]

private theorem finRotate_insert_at {n : ℕ} (a : Fin (n + 2)) :
    finRotate (n + 3) a.castSucc = a.castSucc.succAbove a := by
  apply Fin.ext
  rw [finRotate_val (n := n + 1)]
  have h : a.val ≠ n + 1 + 1 := Nat.ne_of_lt a.isLt
  simp [h, Fin.succAbove_of_le_castSucc]

private theorem finRotate_insert_succAbove {n : ℕ} (a i : Fin (n + 2)) :
    finRotate (n + 3) (a.castSucc.succAbove i) =
      if finRotate (n + 2) i = a then a.castSucc else a.castSucc.succAbove (finRotate (n + 2) i)
        := by
  apply Fin.ext
  rw [finRotate_val (n := n + 1)]
  simp only [Fin.succAbove, Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
    apply_ite Fin.val, finRotate_val]
  have := a.isLt
  have := i.isLt
  split_ifs <;> omega

/-- Insertion subdivides exactly the incoming edge at the specified vertex of the rotation. -/
private theorem rotate_conj_insert {n : ℕ} (a : Fin (n + 2)) :
    (finSuccEquiv' a.castSucc).symm.trans ((finRotate (n + 3)).trans (finSuccEquiv' a.castSucc)) =
      swap none (some a) * (finRotate (n + 2)).optionCongr := by
  refine Equiv.ext fun i => ?_
  cases i with
  | none => simp [Perm.mul_apply]
  | some i =>
    simp only [Equiv.trans_apply, finSuccEquiv'_symm_some, finRotate_insert_succAbove,
      Perm.mul_apply,
      optionCongr_apply, Option.map_some]
    by_cases hi : finRotate (n + 2) i = a
    · simp [hi]
    · rw [ite_eq_right hi, finSuccEquiv'_succAbove, swap_apply_of_ne_of_ne (by simp)]
      exact fun e => hi (Option.some.inj e)

private theorem cyc_insert {n : ℕ} {p : List ℕ} {h : Framed n p} {a w : Fin (n + 2)}
    (ha : a ≠ 0) (hb : h.toPerm (h.cyc w) ≠ 0) :
    let e := finSuccEquiv' a.castSucc
    let H := insertPerm_framed h ha hb
    e.symm.trans (H.cyc.trans e) =
      h.cyc.optionCongr * swap none (some w) * swap none (some a) := by
  dsimp only
  rw [Framed.cyc, toPerm_permWord]
  let f := h.toPerm
  let r := finRotate (n + 2)
  let b := f (h.cyc w)
  let e := finSuccEquiv' a.castSucc
  let d := finSuccEquiv' b.castSucc
  have he := rotate_conj_insert a
  have hd := rotate_conj_insert b
  have hg (g₁ g₂ : Perm (Fin (n + 2))) : (g₁ * g₂).optionCongr =
      (g₁.optionCongr : Perm (Option (Fin (n + 2)))) * g₂.optionCongr := by
    exact optionCongr_trans g₂ g₁
  have hcyc : h.cyc.optionCongr =
      (f.optionCongr : Perm (Option (Fin (n + 2))))⁻¹ * r.optionCongr * f.optionCongr *
        (r.optionCongr : Perm (Option (Fin (n + 2))))⁻¹ := by
    simp only [Framed.cyc, hg, Perm.inv_def, optionCongr_symm, f, r]
  have hl : e.symm.trans
      (((insertPerm f a.castSucc b.castSucc)⁻¹ * finRotate (n + 3) *
        insertPerm f a.castSucc b.castSucc * (finRotate (n + 3))⁻¹).trans e) =
      (f.optionCongr : Perm (Option (Fin (n + 2))))⁻¹ *
        (d.symm.trans ((finRotate (n + 3)).trans d)) * f.optionCongr *
        (e.symm.trans ((finRotate (n + 3)).trans e))⁻¹ := by
    ext x : 1
    simp [e, d, insertPerm, Perm.mul_apply]
  change _ = h.cyc.optionCongr * _ * _
  rw [hl, hd, he]
  have hswap : (f.optionCongr : Perm (Option (Fin (n + 2))))⁻¹ * swap none (some b) *
    f.optionCongr =
      swap none (some (h.cyc w)) := by
    change ((f.optionCongr.trans (swap none (some b))).trans f.optionCongr.symm) = _
    rw [Equiv.trans_swap_trans_symm]
    simp [← optionCongr_symm, b]
  have hswap' : swap none (some (h.cyc w)) * h.cyc.optionCongr =
      h.cyc.optionCongr * swap none (some w) := by
    have : h.cyc.optionCongr * swap none (some w) * (h.cyc.optionCongr : Perm _)⁻¹ =
        swap none (some (h.cyc w)) := by
      change (h.cyc.optionCongr.symm.trans (swap none (some w))).trans h.cyc.optionCongr = _
      rw [Equiv.symm_trans_swap_trans]
      rfl
    rw [← this]
    group
  calc
    _ = ((f.optionCongr : Perm (Option (Fin (n + 2))))⁻¹ * swap none (some b) *
        f.optionCongr) * h.cyc.optionCongr * swap none (some a) := by
      rw [hcyc]; dsimp only [r]; rw [mul_inv_rev, swap_inv]; group
    _ = _ := by rw [hswap, hswap']

section SplitCycle

variable {α : Type*} [DecidableEq α]

private def splitCycle (σ : Perm α) (v : α) : Perm (Option α) :=
  σ.optionCongr * swap none (some (σ (σ v))) * swap none (some v)

private theorem splitCycle_at_none (σ : Perm α) (v : α) (h : σ (σ v) ≠ v) :
    splitCycle σ v none = some (σ v) := by
  simp [splitCycle, Perm.mul_apply, swap_apply_def, h.symm]

private theorem splitCycle_at_left (σ : Perm α) (v : α) :
    splitCycle σ v (some v) = some (σ (σ (σ v))) := by
  simp [splitCycle, Perm.mul_apply]

private theorem splitCycle_at_right (σ : Perm α) (v : α) (h : σ (σ v) ≠ v) :
    splitCycle σ v (some (σ (σ v))) = none := by
  simp [splitCycle, Perm.mul_apply, swap_apply_def, h]

private theorem splitCycle_at_other (σ : Perm α) (v x : α) (h₁ : x ≠ v) (h₂ : x ≠ σ (σ v)) :
    splitCycle σ v (some x) = some (σ x) := by
  simp [splitCycle, Perm.mul_apply, swap_apply_def, h₁, h₂]

variable [Fintype α]

private theorem orb_eq_set_of_closed {τ : Perm α} {x : α} {s : Finset α} (hx : x ∈ s)
    (hclosed : ∀ z ∈ s, τ z ∈ s) (hreach : ∀ z ∈ s, τ.SameCycle x z) : orb τ x = s := by
  ext z
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := mem_orb.1 h
    clear h
    induction k with
    | zero => simpa using hx
    | succ k ih => rw [pow_succ', Perm.mul_apply]; exact hclosed _ ih
  · exact fun hz => mem_orb_iff_sameCycle.2 (hreach _ hz)

private theorem orbit_splitCycle (σ : Perm α) (v : α) (huv : σ v ≠ v)
    (hwv : σ (σ v) ≠ v) :
    let u := σ v
    let w := σ u
    let τ := splitCycle σ v
    let C := orb σ v
    let R := (C.erase u).erase w
    let B : Finset (Option α) := {none, some u, some w}
    orb τ none = B ∧ (∀ x ∈ R, orb τ (some x) = R.map ⟨some, Option.some_injective α⟩) ∧
      ∀ x ∉ C, orb τ (some x) = (orb σ x).map ⟨some, Option.some_injective α⟩ := by
  dsimp only
  set u := σ v with hu
  set w := σ u with hw
  set τ := splitCycle σ v
  set C := orb σ v
  set R := (C.erase u).erase w
  let e : α ↪ Option α := ⟨some, Option.some_injective α⟩
  have he (x : α) : e x = some x := rfl
  have huw : u ≠ w := fun h => huv (σ.injective h.symm)
  have hvC : v ∈ C := mem_orb_self σ v
  have hσC (x : α) : σ x ∈ C ↔ x ∈ C := by
    simp only [C, mem_orb_iff_sameCycle]
    exact Perm.sameCycle_apply_right
  have huC : u ∈ C := (hσC v).2 hvC
  have hwC : w ∈ C := (hσC u).2 huC
  have hnone : τ none = some u := splitCycle_at_none σ v hwv
  have hleft : τ (some v) = some (σ w) := splitCycle_at_left σ v
  have hright : τ (some w) = none := splitCycle_at_right σ v hwv
  have hother (x : α) (hx : x ≠ v) (hx' : x ≠ w) : τ (some x) = some (σ x) :=
    splitCycle_at_other σ v x hx hx'
  have hmid : τ (some u) = some w := hother u huv huw
  have hB : orb τ none = {none, some u, some w} := by
    apply orb_eq_set_of_closed (by simp)
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl <;> simp [hnone, hmid, hright]
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Perm.SameCycle.refl _ _
      · exact mem_orb_iff_sameCycle.1 (mem_orb.2 ⟨1, by simpa using hnone⟩)
      · exact mem_orb_iff_sameCycle.1 (mem_orb.2 ⟨2, by rw [pow_two, Perm.mul_apply, hnone, hmid]⟩)
  have hvR : v ∈ R := by simp [R, hvC, hwv.symm, huv.symm]
  have hRchar (x : α) : x ∈ R ↔ x ≠ w ∧ x ≠ u ∧ x ∈ C := by
    simp [R]
  have hRv : orb τ (some v) = R.map e := by
    apply orb_eq_set_of_closed (s := R.map e) (Finset.mem_map.2 ⟨v, hvR, rfl⟩)
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hz
      rcases (hRchar x).1 hx with ⟨hxw, hxu, hxC⟩
      rw [he]
      by_cases hxv : x = v
      · subst x
        rw [hleft]
        refine Finset.mem_map.2 ⟨σ w, (hRchar _).2 ⟨?_, ?_, (hσC w).2 hwC⟩, rfl⟩
        · exact fun h => huw (σ.injective h).symm
        · exact fun h => hwv (σ.injective h)
      · rw [hother x hxv hxw]
        refine Finset.mem_map.2 ⟨σ x, (hRchar _).2 ⟨?_, ?_, (hσC x).2 hxC⟩, rfl⟩
        · exact fun h => hxu (σ.injective h)
        · exact fun h => hxv (σ.injective h)
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hz
      obtain ⟨hxw, hxu, hxC⟩ := (hRchar x).1 hx
      obtain ⟨k, hk⟩ := mem_orb.1 hxC
      have reach (t : ℕ) : (σ ^ t) v = u ∨ (σ ^ t) v = w ∨
          τ.SameCycle (some v) (some ((σ ^ t) v)) := by
        induction t with
        | zero => exact Or.inr (Or.inr (Perm.SameCycle.refl _ _))
        | succ t ih =>
          rw [pow_succ', Perm.mul_apply]
          rcases ih with h | h | h
          · exact Or.inr (Or.inl (congrArg σ h))
          · rw [h, ← hleft]
            exact Or.inr (Or.inr ((Perm.SameCycle.refl _ _).apply_right))
          · by_cases h₁ : (σ ^ t) v = v
            · exact Or.inl (congrArg σ h₁)
            · by_cases h₂ : (σ ^ t) v = w
              · rw [h₂, ← hleft]
                exact Or.inr (Or.inr ((Perm.SameCycle.refl _ _).apply_right))
              · rw [← hother _ h₁ h₂]
                exact Or.inr (Or.inr (h.trans ((Perm.SameCycle.refl _ _).apply_right)))
      have h := reach k
      rw [hk] at h
      exact h.resolve_left hxu |>.resolve_left hxw
  refine ⟨hB, ?_, ?_⟩
  · intro x hx
    rw [← hRv]
    exact orb_eq_of_mem (hRv ▸ Finset.mem_map.2 ⟨x, hx, rfl⟩)
  · intro x hx
    have hdis (y : α) (hy : y ∈ orb σ x) : y ∉ C := by
      intro hy'
      have heq : orb σ x = C := (orb_eq_of_mem hy).symm.trans (orb_eq_of_mem hy')
      exact hx (heq ▸ mem_orb_self σ x)
    change orb τ (some x) = (orb σ x).map e
    apply orb_eq_set_of_closed (s := (orb σ x).map e) (Finset.mem_map.2 ⟨x, mem_orb_self σ x, rfl⟩)
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hz
      rw [he, hother y (fun h => hdis y hy (h.symm ▸ hvC)) (fun h => hdis y hy (h.symm ▸ hwC))]
      exact Finset.mem_map.2 ⟨σ y, mem_orb_iff_sameCycle.2
        ((mem_orb_iff_sameCycle.1 hy).trans ((Perm.SameCycle.refl _ _).apply_right)), rfl⟩
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hz
      obtain ⟨k, rfl⟩ := mem_orb.1 hy
      apply mem_orb_iff_sameCycle.1
      refine mem_orb.2 ⟨k, ?_⟩
      have same (t : ℕ) : (τ ^ t) (some x) = some ((σ ^ t) x) := by
        induction t with
        | zero => rfl
        | succ t ih =>
          rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
          have ht : (σ ^ t) x ∈ orb σ x := mem_orb.2 ⟨t, rfl⟩
          exact hother _ (fun h => hdis _ ht (h.symm ▸ hvC)) (fun h => hdis _ ht (h.symm ▸ hwC))
      exact same k

end SplitCycle

/-! ### Finite move certificates -/

private def tauN (a b c x : ℕ) : ℕ :=
  if x = a then c else if x = b then a else if x = c then b else x

private def mvL (k : ℕ) (l : List ℕ) (a b c : ℕ) : List ℕ :=
  (List.range k).map fun i => shiftPosInv a b c (l.getD (tauN a b c (shiftPos a b c i)) 0)

private def orbSizeL (k : ℕ) (l : List ℕ) (x : ℕ) : ℕ :=
  ((List.range k).map fun t => (fun y => l.getD y 0)^[t] x).dedup.length

private def DqL (k : ℕ) (l : List ℕ) : ℚ := ((List.range k).map fun x => wt (orbSizeL k l x)).sum

private def inArcB (p x y : ℕ) : Bool :=
  if x < y then decide (x < p) && decide (p < y) else decide (x < p) || decide (p < y)

private def outArcB (p x y : ℕ) : Bool := !inArcB p x y && p != x && p != y

private def crossesB (Z : List ℕ) (x y : ℕ) : Bool := Z.any (inArcB · x y) && Z.any (outArcB · x y)

private def gapIdx3 (p x1 x2 x3 : ℕ) : ℕ :=
  if inArcB p x1 x2 then 0 else if inArcB p x2 x3 then 1 else 2

private def thirdGapCrossed (A : List ℕ) (x1 x2 x3 : ℕ) (Z : List ℕ) : Bool :=
  (if A.all (fun a => !inArcB a x1 x2) then crossesB Z x1 x2 else true) &&
  (if A.all (fun a => !inArcB a x2 x3) then crossesB Z x2 x3 else true) &&
  (if A.all (fun a => !inArcB a x3 x1) then crossesB Z x3 x1 else true)

private theorem or_not_decide {P : Prop} [Decidable P] {b : Bool} (h : (!decide P || b) = true)
    (hp : P) : b = true := by
  simpa [hp] using h

private theorem or_not_bool {c b : Bool} (h : (!c || b) = true) (hc : c = true) : b = true := by
  simpa [hc] using h

/-- The successor of `i` in a configuration given by its cycles (each listed in cycle order). -/
private def nxt (cs : List (List ℕ)) (i : ℕ) : ℕ :=
  match cs.find? (fun c => decide (i ∈ c)) with
  | some c => c.getD ((c.idxOf i + 1) % c.length) 0
  | none => i

/-- A configuration on `0, …, k - 1` given by its cycles. -/
private def cfgL (k : ℕ) (cs : List (List ℕ)) : List ℕ := (List.range k).map (nxt cs)

private def toTriples : List ℕ → List (ℕ × ℕ × ℕ)
  | a :: b :: c :: ms => (a, b, c) :: toTriples ms
  | _ => []

private def applyT (k : ℕ) (l : List ℕ) : List (ℕ × ℕ × ℕ) → List ℕ
  | [] => l
  | t :: ts => applyT k (mvL k l t.1 t.2.1 t.2.2) ts

private def validT (k : ℕ) (ts : List (ℕ × ℕ × ℕ)) : Bool :=
  ts.all fun t => decide (t.1 < t.2.1) && decide (t.2.1 < t.2.2) && decide (t.2.2 < k)

private def chkL (k : ℕ) (cs : List (List ℕ)) (ms : List ℕ) (r : ℚ) (nm : ℕ) : Bool :=
  ((toTriples ms).length == nm) && validT k (toTriples ms) &&
    decide (DqL k (applyT k (cfgL k cs) (toTriples ms)) = DqL k (cfgL k cs) - r)

private def famChk (tbl : List (List (List ℕ) × List ℕ)) (k : ℕ) (cs : List (List ℕ)) (r : ℚ)
    (nm : ℕ) : Bool :=
  match tbl.find? (fun p => p.1 == cs) with
  | some p => chkL k cs p.2 r nm
  | none => false

private def listOf {k : ℕ} (σ : Perm (Fin k)) : List ℕ :=
  (List.range k).map fun i => if h : i < k then (σ ⟨i, h⟩).1 else 0

/-- Three decreasing 3-cycles, as a list. -/
private theorem listOf_getD {k : ℕ} (σ : Perm (Fin k)) {i : ℕ} (hi : i < k) :
    (listOf σ).getD i 0 = (σ ⟨i, hi⟩).1 := by
  simp [listOf, hi]

private theorem listOf_length {k : ℕ} (σ : Perm (Fin k)) : (listOf σ).length = k := by
  simp [listOf]

private theorem iterate_listOf {k : ℕ} (σ : Perm (Fin k)) (t : ℕ) (x : Fin k) :
    (fun y => (listOf σ).getD y 0)^[t] x.1 = ((σ ^ t) x).1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', Perm.mul_apply, listOf_getD σ ((σ ^ t) x).2]

private theorem sum_list_range {β : Type*} [AddCommMonoid β] (k : ℕ) (f : ℕ → β) :
    ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
  rw [Finset.sum_range]
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
    Fin.sum_univ_castSucc]; simp

private theorem orbSizeL_eq {k : ℕ} (σ : Perm (Fin k)) (x : Fin k) :
    orbSizeL k (listOf σ) x.1 = #(orb σ x) := by
  unfold orbSizeL orb
  rw [List.map_congr_left (fun t _ => iterate_listOf σ t x), ← List.card_toFinset,
    ← card_map (Fin.valEmbedding)]
  congr 1
  ext v
  simp only [List.mem_toFinset, List.mem_map, List.mem_range, mem_map, mem_image, mem_univ,
    true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨_, ⟨⟨t, by simpa using ht⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t.1, by simpa using t.2, rfl⟩

private theorem DqL_eq {k : ℕ} (σ : Perm (Fin k)) : DqL k (listOf σ) = Dq σ := by
  unfold DqL Dq
  rw [sum_list_range, Finset.sum_range]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [orbSizeL_eq]

private theorem swap_swap_val' {k : ℕ} {a b c : Fin k} (hab : a < b) (hbc : b < c) (z : Fin k) :
    (swap b c (swap a b z)).1 = tauN a.1 b.1 c.1 z.1 := by
  have hab' := Fin.lt_def.1 hab
  have hbc' := Fin.lt_def.1 hbc
  simp only [swap_apply_def, tauN, Fin.ext_iff]
  split_ifs <;> omega

private theorem listOf_mv {k : ℕ} (σ : Perm (Fin k)) {a b c : Fin k} (hab : a < b) (hbc : b < c) :
    listOf (mv σ a b c) = mvL k (listOf σ) a.1 b.1 c.1 := by
  unfold mvL
  conv_lhs => unfold listOf
  refine List.map_congr_left fun i hi => ?_
  have hi' : i < k := List.mem_range.1 hi
  rw [dite_eq_left hi', mv_of_lt σ hab hbc]
  simp only [Perm.mul_apply]
  rw [blockSwap_inv_apply_val]
  have e1 : tauN a.1 b.1 c.1 (shiftPos a.1 b.1 c.1 i) =
      (swap b c (swap a b (blockSwap a b c hab hbc c.2 ⟨i, hi'⟩))).1 := by
    rw [swap_swap_val' hab hbc, blockSwap_apply_val]
  rw [e1, listOf_getD σ (Fin.is_lt _)]

private theorem listOf_eq_cfgL {k : ℕ} (g : Perm (Fin k)) (cs : List (List ℕ))
    (hcov : ∀ i < k, ∃ c ∈ cs, i ∈ c)
    (hg : ∀ c ∈ cs, ∀ (j : ℕ) (hj : j < c.length) (hk : c[j] < k),
      (g ⟨c[j], hk⟩).1 = c.getD ((j + 1) % c.length) 0) :
    listOf g = cfgL k cs := by
  unfold listOf cfgL
  refine List.map_congr_left fun i hi => ?_
  have hi' : i < k := List.mem_range.1 hi
  rw [dite_eq_left hi']
  unfold nxt
  obtain ⟨c0, hc0, hic0⟩ := hcov i hi'
  have hsome : (cs.find? (fun c => decide (i ∈ c))).isSome := by
    rw [List.find?_isSome]; exact ⟨c0, hc0, by simpa using hic0⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hsome
  rw [hc]
  have hcm : c ∈ cs := List.mem_of_find?_eq_some hc
  have hic : i ∈ c := by simpa using List.find?_some hc
  have hj : c.idxOf i < c.length := List.idxOf_lt_length_iff.2 hic
  have hci : c[c.idxOf i] = i := List.getElem_idxOf hj
  have := hg c hcm (c.idxOf i) hj (by rw [hci]; exact hi')
  simp only [hci] at this
  exact this

private theorem exists_moves_of_validT {k : ℕ} : ∀ (ts : List (ℕ × ℕ × ℕ)) (g : Perm (Fin k)),
    validT k ts = true → ∃ l : List (Fin k × Fin k × Fin k), l.length = ts.length ∧
      ValidMoves l ∧ listOf (applyMoves g l) = applyT k (listOf g) ts
  | [], g, _ => ⟨[], rfl, by simp [ValidMoves], rfl⟩
  | (a, b, c) :: ts, g, hv => by
    simp only [validT, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨hab, hbc⟩, hck⟩, hv'⟩ := hv
    have hv'' : validT k ts = true := by simpa [validT] using hv'
    have hab' : (⟨a, by omega⟩ : Fin k) < ⟨b, by omega⟩ := Fin.mk_lt_mk.2 hab
    have hbc' : (⟨b, by omega⟩ : Fin k) < ⟨c, hck⟩ := Fin.mk_lt_mk.2 hbc
    obtain ⟨l, hl, hvl, hlist⟩ := exists_moves_of_validT ts (mv g ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c,
      hck⟩) hv''
    refine ⟨(⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, hck⟩) :: l, by simp [hl], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨hab', hbc'⟩
      · exact hvl x hx
    · simp only [applyMoves, applyT]
      rw [hlist, listOf_mv g hab' hbc']

/-- Moves of a configuration from a successful table check. -/
private theorem exists_moves_of_famChk {k : ℕ} (g : Perm (Fin k)) {tbl : List (List (List ℕ) ×
    List ℕ)}
    {cs : List (List ℕ)} (hcfg : listOf g = cfgL k cs) {r : ℚ} {nm : ℕ}
    (hchk : famChk tbl k cs r nm = true) :
    ∃ l : List (Fin k × Fin k × Fin k), l.length = nm ∧ ValidMoves l ∧
      Dq (applyMoves g l) = Dq g - r := by
  unfold famChk at hchk
  split at hchk
  · rename_i p _
    unfold chkL at hchk
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    obtain ⟨⟨hlen, hval⟩, hD⟩ := hchk
    obtain ⟨l, hl, hvl, hlist⟩ := exists_moves_of_validT _ g hval
    refine ⟨l, by rw [hl, hlen], hvl, ?_⟩
    rw [← DqL_eq, ← DqL_eq, hlist, hcfg, hD]
  · exact absurd hchk (by simp)

private def tableForwardTriple : List (List (List ℕ) × List ℕ) := [
  ([[0, 1, 2]], [0, 1, 2])]

private def tableTwoReverseTriples : List (List (List ℕ) × List ℕ) := [
  ([[4, 2, 0], [5, 3, 1]], [0, 2, 4, 1, 3, 5, 0, 2, 4]),
  ([[5, 3, 1], [4, 2, 0]], [0, 2, 4, 1, 3, 5, 0, 2, 4])]

private def tableThreeReverseTriples : List (List (List ℕ) × List ℕ) := [
  ([[4, 2, 0], [5, 3, 1], [8, 7, 6]], [0, 2, 4, 1, 3, 5, 0, 2, 4]),
  ([[4, 2, 0], [6, 3, 1], [8, 7, 5]], [0, 2, 4, 1, 3, 6, 0, 2, 5]),
  ([[4, 2, 0], [7, 3, 1], [8, 6, 5]], [0, 2, 4, 1, 3, 7, 0, 2, 6]),
  ([[4, 2, 0], [8, 3, 1], [7, 6, 5]], [0, 2, 4, 1, 3, 8, 0, 2, 7]),
  ([[4, 2, 0], [6, 5, 1], [8, 7, 3]], [1, 3, 5, 0, 2, 4, 3, 6, 7]),
  ([[4, 2, 0], [7, 5, 1], [8, 6, 3]], [1, 5, 7, 2, 5, 8, 0, 3, 7]),
  ([[4, 2, 0], [8, 5, 1], [7, 6, 3]], [0, 3, 7, 0, 1, 3, 1, 5, 8]),
  ([[4, 2, 0], [7, 6, 1], [8, 5, 3]], [0, 1, 2, 0, 4, 6, 1, 5, 8]),
  ([[4, 2, 0], [8, 6, 1], [7, 5, 3]], [0, 1, 2, 0, 4, 6, 1, 5, 7]),
  ([[4, 2, 0], [8, 7, 1], [6, 5, 3]], [1, 3, 6, 0, 2, 5, 1, 4, 8]),
  ([[5, 2, 0], [6, 3, 1], [8, 7, 4]], [0, 2, 5, 1, 4, 6, 0, 2, 5]),
  ([[5, 2, 0], [7, 3, 1], [8, 6, 4]], [0, 2, 5, 1, 4, 7, 0, 2, 6]),
  ([[5, 2, 0], [8, 3, 1], [7, 6, 4]], [0, 2, 5, 1, 4, 8, 0, 2, 7]),
  ([[5, 2, 0], [6, 4, 1], [8, 7, 3]], [0, 2, 5, 2, 4, 6, 0, 3, 5]),
  ([[5, 2, 0], [7, 4, 1], [8, 6, 3]], [0, 2, 5, 2, 4, 7, 0, 3, 6]),
  ([[5, 2, 0], [8, 4, 1], [7, 6, 3]], [0, 2, 5, 2, 4, 8, 0, 3, 7]),
  ([[5, 2, 0], [7, 6, 1], [8, 4, 3]], [1, 3, 6, 0, 3, 5, 4, 6, 8]),
  ([[5, 2, 0], [8, 6, 1], [7, 4, 3]], [0, 3, 7, 0, 2, 6, 1, 3, 8]),
  ([[5, 2, 0], [8, 7, 1], [6, 4, 3]], [1, 3, 6, 0, 3, 5, 1, 4, 7]),
  ([[6, 2, 0], [4, 3, 1], [8, 7, 5]], [1, 4, 7, 0, 3, 5, 1, 4, 6]),
  ([[6, 2, 0], [5, 3, 1], [8, 7, 4]], [0, 4, 8, 0, 2, 6, 3, 5, 7]),
  ([[6, 2, 0], [7, 3, 1], [8, 5, 4]], [0, 2, 6, 1, 5, 7, 0, 2, 6]),
  ([[6, 2, 0], [8, 3, 1], [7, 5, 4]], [0, 2, 6, 1, 5, 8, 0, 2, 7]),
  ([[6, 2, 0], [5, 4, 1], [8, 7, 3]], [1, 3, 4, 1, 5, 7, 0, 2, 5]),
  ([[6, 2, 0], [7, 4, 1], [8, 5, 3]], [0, 2, 6, 2, 5, 7, 0, 3, 6]),
  ([[6, 2, 0], [8, 4, 1], [7, 5, 3]], [0, 2, 6, 2, 5, 8, 0, 3, 7]),
  ([[6, 2, 0], [7, 5, 1], [8, 4, 3]], [0, 2, 6, 3, 5, 7, 0, 4, 6]),
  ([[6, 2, 0], [8, 5, 1], [7, 4, 3]], [0, 2, 6, 3, 5, 8, 0, 4, 7]),
  ([[7, 2, 0], [4, 3, 1], [8, 6, 5]], [1, 4, 8, 0, 4, 6, 1, 5, 7]),
  ([[7, 2, 0], [5, 3, 1], [8, 6, 4]], [0, 1, 2, 2, 5, 7, 3, 6, 8]),
  ([[7, 2, 0], [6, 3, 1], [8, 5, 4]], [0, 4, 8, 0, 3, 6, 2, 5, 7]),
  ([[7, 2, 0], [8, 3, 1], [6, 5, 4]], [0, 2, 7, 1, 6, 8, 0, 2, 7]),
  ([[7, 2, 0], [5, 4, 1], [8, 6, 3]], [0, 1, 2, 2, 5, 7, 3, 5, 8]),
  ([[7, 2, 0], [6, 4, 1], [8, 5, 3]], [1, 4, 6, 2, 5, 8, 0, 4, 7]),
  ([[7, 2, 0], [8, 4, 1], [6, 5, 3]], [0, 2, 7, 2, 6, 8, 0, 3, 7]),
  ([[7, 2, 0], [6, 5, 1], [8, 4, 3]], [1, 3, 5, 2, 5, 8, 0, 4, 7]),
  ([[7, 2, 0], [8, 5, 1], [6, 4, 3]], [0, 2, 7, 3, 6, 8, 0, 4, 7]),
  ([[7, 2, 0], [8, 6, 1], [5, 4, 3]], [0, 2, 7, 4, 6, 8, 0, 5, 7]),
  ([[5, 3, 0], [6, 2, 1], [8, 7, 4]], [1, 4, 8, 0, 2, 7, 1, 2, 6]),
  ([[5, 3, 0], [7, 2, 1], [8, 6, 4]], [0, 2, 3, 0, 5, 7, 1, 6, 8]),
  ([[5, 3, 0], [8, 2, 1], [7, 6, 4]], [1, 4, 7, 0, 2, 6, 1, 5, 8]),
  ([[5, 3, 0], [6, 4, 1], [8, 7, 2]], [0, 2, 8, 0, 3, 5, 1, 4, 7]),
  ([[5, 3, 0], [7, 4, 1], [8, 6, 2]], [0, 3, 5, 1, 3, 7, 0, 3, 6]),
  ([[5, 3, 0], [8, 4, 1], [7, 6, 2]], [0, 2, 7, 0, 3, 4, 3, 6, 8]),
  ([[5, 3, 0], [7, 6, 1], [8, 4, 2]], [0, 3, 5, 1, 4, 8, 0, 2, 6]),
  ([[5, 3, 0], [8, 6, 1], [7, 4, 2]], [0, 3, 5, 1, 4, 7, 0, 2, 5]),
  ([[5, 3, 0], [8, 7, 1], [6, 4, 2]], [0, 3, 5, 1, 4, 6, 0, 2, 4]),
  ([[6, 3, 0], [4, 2, 1], [8, 7, 5]], [1, 4, 7, 0, 3, 6, 1, 5, 8]),
  ([[6, 3, 0], [5, 2, 1], [8, 7, 4]], [1, 4, 8, 0, 3, 7, 1, 5, 6]),
  ([[6, 3, 0], [7, 2, 1], [8, 5, 4]], [1, 4, 8, 0, 3, 7, 1, 3, 5]),
  ([[6, 3, 0], [8, 2, 1], [7, 5, 4]], [1, 4, 7, 0, 3, 6, 2, 4, 8]),
  ([[6, 3, 0], [5, 4, 1], [8, 7, 2]], [1, 2, 4, 1, 5, 7, 0, 2, 4]),
  ([[6, 3, 0], [7, 4, 1], [8, 5, 2]], [0, 3, 6, 1, 4, 7, 0, 3, 6]),
  ([[6, 3, 0], [8, 4, 1], [7, 5, 2]], [0, 3, 6, 1, 4, 8, 0, 3, 7]),
  ([[6, 3, 0], [7, 5, 1], [8, 4, 2]], [0, 3, 6, 1, 5, 8, 0, 2, 6]),
  ([[6, 3, 0], [8, 5, 1], [7, 4, 2]], [0, 3, 6, 1, 5, 7, 0, 2, 5]),
  ([[6, 3, 0], [8, 7, 1], [5, 4, 2]], [1, 4, 7, 0, 3, 6, 2, 5, 7]),
  ([[7, 3, 0], [4, 2, 1], [8, 6, 5]], [1, 4, 8, 0, 4, 7, 2, 5, 8]),
  ([[7, 3, 0], [5, 2, 1], [8, 6, 4]], [0, 1, 3, 3, 5, 7, 4, 6, 8]),
  ([[7, 3, 0], [6, 2, 1], [8, 5, 4]], [1, 4, 8, 0, 4, 7, 2, 4, 6]),
  ([[7, 3, 0], [5, 4, 1], [8, 6, 2]], [0, 3, 7, 3, 6, 8, 0, 4, 6]),
  ([[7, 3, 0], [6, 4, 1], [8, 5, 2]], [0, 3, 7, 2, 6, 8, 0, 3, 6]),
  ([[7, 3, 0], [8, 4, 1], [6, 5, 2]], [0, 2, 6, 2, 5, 8, 0, 4, 6]),
  ([[7, 3, 0], [6, 5, 1], [8, 4, 2]], [0, 3, 7, 1, 6, 8, 0, 2, 6]),
  ([[7, 3, 0], [8, 5, 1], [6, 4, 2]], [0, 3, 7, 2, 5, 8, 0, 4, 7]),
  ([[7, 3, 0], [8, 6, 1], [5, 4, 2]], [0, 3, 7, 3, 5, 8, 0, 5, 7]),
  ([[6, 4, 0], [5, 2, 1], [8, 7, 3]], [1, 3, 8, 1, 3, 5, 0, 2, 4]),
  ([[6, 4, 0], [7, 2, 1], [8, 5, 3]], [0, 1, 4, 1, 4, 7, 2, 5, 8]),
  ([[6, 4, 0], [8, 2, 1], [7, 5, 3]], [0, 4, 6, 1, 5, 7, 0, 2, 4]),
  ([[6, 4, 0], [5, 3, 1], [8, 7, 2]], [0, 2, 4, 0, 6, 7, 2, 4, 6]),
  ([[6, 4, 0], [7, 3, 1], [8, 5, 2]], [0, 4, 6, 1, 4, 8, 0, 3, 6]),
  ([[6, 4, 0], [8, 3, 1], [7, 5, 2]], [0, 4, 6, 1, 4, 7, 0, 3, 5]),
  ([[6, 4, 0], [7, 5, 1], [8, 3, 2]], [0, 4, 6, 1, 3, 7, 0, 4, 6]),
  ([[6, 4, 0], [8, 5, 1], [7, 3, 2]], [0, 2, 4, 1, 4, 7, 2, 6, 8]),
  ([[6, 4, 0], [8, 7, 1], [5, 3, 2]], [1, 5, 7, 0, 2, 6, 2, 5, 8]),
  ([[7, 4, 0], [5, 2, 1], [8, 6, 3]], [0, 4, 7, 2, 6, 8, 0, 3, 5]),
  ([[7, 4, 0], [6, 2, 1], [8, 5, 3]], [0, 1, 4, 1, 4, 6, 2, 4, 8]),
  ([[7, 4, 0], [8, 2, 1], [6, 5, 3]], [2, 5, 8, 0, 4, 7, 2, 4, 8]),
  ([[7, 4, 0], [5, 3, 1], [8, 6, 2]], [0, 4, 7, 2, 5, 8, 0, 4, 6]),
  ([[7, 4, 0], [6, 3, 1], [8, 5, 2]], [0, 4, 7, 1, 5, 8, 0, 3, 6]),
  ([[7, 4, 0], [8, 3, 1], [6, 5, 2]], [0, 2, 4, 1, 3, 8, 2, 4, 5]),
  ([[7, 4, 0], [6, 5, 1], [8, 3, 2]], [1, 2, 5, 2, 5, 8, 0, 4, 6]),
  ([[7, 4, 0], [8, 5, 1], [6, 3, 2]], [0, 2, 4, 1, 4, 6, 2, 5, 8]),
  ([[7, 4, 0], [8, 6, 1], [5, 3, 2]], [0, 4, 7, 2, 4, 8, 0, 5, 7]),
  ([[7, 5, 0], [3, 2, 1], [8, 6, 4]], [0, 5, 7, 1, 6, 8, 0, 2, 4]),
  ([[7, 5, 0], [4, 2, 1], [8, 6, 3]], [0, 5, 7, 1, 5, 8, 0, 3, 5]),
  ([[7, 5, 0], [6, 2, 1], [8, 4, 3]], [1, 3, 8, 1, 4, 7, 0, 2, 6]),
  ([[7, 5, 0], [8, 2, 1], [6, 4, 3]], [2, 6, 8, 0, 3, 7, 3, 5, 8]),
  ([[7, 5, 0], [4, 3, 1], [8, 6, 2]], [0, 5, 7, 1, 4, 8, 0, 4, 6]),
  ([[7, 5, 0], [6, 3, 1], [8, 4, 2]], [1, 3, 6, 2, 5, 8, 0, 4, 6]),
  ([[7, 5, 0], [8, 3, 1], [6, 4, 2]], [0, 1, 5, 2, 5, 8, 1, 3, 6]),
  ([[7, 5, 0], [6, 4, 1], [8, 3, 2]], [0, 2, 5, 1, 5, 8, 2, 5, 7]),
  ([[7, 5, 0], [8, 4, 1], [6, 3, 2]], [0, 2, 5, 1, 5, 6, 3, 5, 8]),
  ([[7, 5, 0], [8, 6, 1], [4, 3, 2]], [0, 5, 7, 1, 3, 8, 0, 5, 7]),
  ([[5, 3, 1], [4, 2, 0], [8, 7, 6]], [0, 2, 4, 1, 3, 5, 0, 2, 4]),
  ([[5, 3, 1], [6, 2, 0], [8, 7, 4]], [0, 4, 8, 0, 2, 6, 3, 5, 7]),
  ([[5, 3, 1], [7, 2, 0], [8, 6, 4]], [0, 1, 2, 2, 5, 7, 3, 6, 8]),
  ([[5, 3, 1], [8, 2, 0], [7, 6, 4]], [2, 4, 7, 1, 3, 6, 0, 2, 5]),
  ([[5, 3, 1], [6, 4, 0], [8, 7, 2]], [0, 2, 4, 0, 6, 7, 2, 4, 6]),
  ([[5, 3, 1], [7, 4, 0], [8, 6, 2]], [0, 4, 7, 2, 5, 8, 0, 4, 6]),
  ([[5, 3, 1], [8, 4, 0], [7, 6, 2]], [0, 2, 4, 1, 3, 5, 2, 7, 8]),
  ([[5, 3, 1], [7, 6, 0], [8, 4, 2]], [0, 3, 6, 1, 5, 8, 0, 3, 5]),
  ([[5, 3, 1], [8, 6, 0], [7, 4, 2]], [0, 3, 6, 1, 5, 7, 2, 6, 8]),
  ([[5, 3, 1], [8, 7, 0], [6, 4, 2]], [1, 3, 5, 2, 4, 6, 1, 3, 5]),
  ([[6, 3, 1], [4, 2, 0], [8, 7, 5]], [0, 2, 4, 1, 3, 6, 0, 2, 5]),
  ([[6, 3, 1], [5, 2, 0], [8, 7, 4]], [0, 2, 5, 1, 4, 6, 0, 2, 5]),
  ([[6, 3, 1], [7, 2, 0], [8, 5, 4]], [0, 4, 8, 0, 3, 6, 2, 5, 7]),
  ([[6, 3, 1], [8, 2, 0], [7, 5, 4]], [2, 4, 7, 1, 4, 6, 2, 5, 8]),
  ([[6, 3, 1], [5, 4, 0], [8, 7, 2]], [0, 2, 4, 0, 5, 7, 1, 3, 5]),
  ([[6, 3, 1], [7, 4, 0], [8, 5, 2]], [0, 4, 7, 1, 5, 8, 0, 3, 6]),
  ([[6, 3, 1], [8, 4, 0], [7, 5, 2]], [0, 1, 4, 4, 6, 8, 1, 5, 7]),
  ([[6, 3, 1], [7, 5, 0], [8, 4, 2]], [1, 3, 6, 2, 5, 8, 0, 4, 6]),
  ([[6, 3, 1], [8, 5, 0], [7, 4, 2]], [0, 2, 5, 1, 4, 6, 2, 7, 8]),
  ([[7, 3, 1], [4, 2, 0], [8, 6, 5]], [0, 2, 4, 1, 3, 7, 0, 2, 6]),
  ([[7, 3, 1], [5, 2, 0], [8, 6, 4]], [0, 2, 5, 1, 4, 7, 0, 2, 6]),
  ([[7, 3, 1], [6, 2, 0], [8, 5, 4]], [0, 2, 6, 1, 5, 7, 0, 2, 6]),
  ([[7, 3, 1], [5, 4, 0], [8, 6, 2]], [0, 2, 4, 0, 5, 6, 2, 4, 7]),
  ([[7, 3, 1], [6, 4, 0], [8, 5, 2]], [0, 4, 6, 1, 4, 8, 0, 3, 6]),
  ([[7, 3, 1], [8, 4, 0], [6, 5, 2]], [0, 2, 4, 1, 3, 7, 2, 4, 8]),
  ([[7, 3, 1], [6, 5, 0], [8, 4, 2]], [0, 2, 5, 1, 4, 7, 0, 3, 5]),
  ([[7, 3, 1], [8, 5, 0], [6, 4, 2]], [0, 1, 5, 2, 5, 7, 1, 3, 5]),
  ([[7, 3, 1], [8, 6, 0], [5, 4, 2]], [0, 2, 5, 1, 4, 7, 3, 6, 8]),
  ([[8, 3, 1], [4, 2, 0], [7, 6, 5]], [0, 2, 4, 1, 3, 8, 0, 2, 7]),
  ([[8, 3, 1], [5, 2, 0], [7, 6, 4]], [0, 2, 5, 1, 4, 8, 0, 2, 7]),
  ([[8, 3, 1], [6, 2, 0], [7, 5, 4]], [0, 2, 6, 1, 5, 8, 0, 2, 7]),
  ([[8, 3, 1], [7, 2, 0], [6, 5, 4]], [0, 2, 7, 1, 6, 8, 0, 2, 7]),
  ([[8, 3, 1], [5, 4, 0], [7, 6, 2]], [0, 2, 4, 0, 5, 6, 2, 4, 8]),
  ([[8, 3, 1], [6, 4, 0], [7, 5, 2]], [0, 4, 6, 1, 4, 7, 0, 3, 5]),
  ([[8, 3, 1], [7, 4, 0], [6, 5, 2]], [0, 2, 4, 1, 3, 8, 2, 4, 5]),
  ([[8, 3, 1], [6, 5, 0], [7, 4, 2]], [0, 1, 5, 2, 5, 8, 1, 4, 6]),
  ([[8, 3, 1], [7, 5, 0], [6, 4, 2]], [0, 1, 5, 2, 5, 8, 1, 3, 6]),
  ([[8, 3, 1], [7, 6, 0], [5, 4, 2]], [0, 2, 5, 1, 4, 8, 0, 4, 6]),
  ([[6, 4, 1], [3, 2, 0], [8, 7, 5]], [0, 3, 5, 1, 3, 6, 2, 5, 8]),
  ([[6, 4, 1], [5, 2, 0], [8, 7, 3]], [0, 2, 5, 2, 4, 6, 0, 3, 5]),
  ([[6, 4, 1], [7, 2, 0], [8, 5, 3]], [1, 4, 6, 2, 5, 8, 0, 4, 7]),
  ([[6, 4, 1], [8, 2, 0], [7, 5, 3]], [1, 4, 6, 2, 5, 7, 1, 3, 5]),
  ([[6, 4, 1], [5, 3, 0], [8, 7, 2]], [0, 2, 8, 0, 3, 5, 1, 4, 7]),
  ([[6, 4, 1], [7, 3, 0], [8, 5, 2]], [0, 3, 7, 2, 6, 8, 0, 3, 6]),
  ([[6, 4, 1], [8, 3, 0], [7, 5, 2]], [0, 1, 3, 3, 6, 8, 1, 4, 7]),
  ([[6, 4, 1], [7, 5, 0], [8, 3, 2]], [0, 2, 5, 1, 5, 8, 2, 5, 7]),
  ([[6, 4, 1], [8, 5, 0], [7, 3, 2]], [0, 2, 5, 1, 5, 7, 2, 4, 6]),
  ([[7, 4, 1], [3, 2, 0], [8, 6, 5]], [0, 3, 5, 1, 3, 7, 2, 6, 8]),
  ([[7, 4, 1], [5, 2, 0], [8, 6, 3]], [0, 2, 5, 2, 4, 7, 0, 3, 6]),
  ([[7, 4, 1], [6, 2, 0], [8, 5, 3]], [0, 2, 6, 2, 5, 7, 0, 3, 6]),
  ([[7, 4, 1], [8, 2, 0], [6, 5, 3]], [0, 3, 6, 1, 4, 7, 2, 6, 8]),
  ([[7, 4, 1], [5, 3, 0], [8, 6, 2]], [0, 3, 5, 1, 3, 7, 0, 3, 6]),
  ([[7, 4, 1], [6, 3, 0], [8, 5, 2]], [0, 3, 6, 1, 4, 7, 0, 3, 6]),
  ([[7, 4, 1], [8, 3, 0], [6, 5, 2]], [0, 2, 3, 3, 6, 8, 2, 4, 6]),
  ([[7, 4, 1], [6, 5, 0], [8, 3, 2]], [0, 2, 5, 1, 5, 8, 3, 5, 7]),
  ([[7, 4, 1], [8, 5, 0], [6, 3, 2]], [0, 2, 5, 1, 5, 6, 3, 5, 7]),
  ([[7, 4, 1], [8, 6, 0], [5, 3, 2]], [0, 2, 5, 2, 4, 7, 1, 4, 6]),
  ([[8, 4, 1], [5, 2, 0], [7, 6, 3]], [0, 2, 5, 2, 4, 8, 0, 3, 7]),
  ([[8, 4, 1], [6, 2, 0], [7, 5, 3]], [0, 2, 6, 2, 5, 8, 0, 3, 7]),
  ([[8, 4, 1], [7, 2, 0], [6, 5, 3]], [0, 2, 7, 2, 6, 8, 0, 3, 7]),
  ([[8, 4, 1], [5, 3, 0], [7, 6, 2]], [0, 2, 7, 0, 3, 4, 3, 6, 8]),
  ([[8, 4, 1], [6, 3, 0], [7, 5, 2]], [0, 3, 6, 1, 4, 8, 0, 3, 7]),
  ([[8, 4, 1], [7, 3, 0], [6, 5, 2]], [0, 2, 6, 2, 5, 8, 0, 4, 6]),
  ([[8, 4, 1], [6, 5, 0], [7, 3, 2]], [0, 2, 5, 1, 5, 7, 4, 6, 8]),
  ([[8, 4, 1], [7, 5, 0], [6, 3, 2]], [0, 2, 5, 1, 5, 6, 3, 5, 8]),
  ([[8, 4, 1], [7, 6, 0], [5, 3, 2]], [0, 2, 5, 2, 4, 8, 1, 4, 7]),
  ([[7, 5, 1], [3, 2, 0], [8, 6, 4]], [0, 3, 6, 2, 4, 7, 1, 3, 6]),
  ([[7, 5, 1], [4, 2, 0], [8, 6, 3]], [1, 5, 7, 2, 5, 8, 0, 3, 7]),
  ([[7, 5, 1], [6, 2, 0], [8, 4, 3]], [0, 2, 6, 3, 5, 7, 0, 4, 6]),
  ([[7, 5, 1], [8, 2, 0], [6, 4, 3]], [0, 3, 6, 2, 4, 7, 1, 3, 6]),
  ([[7, 5, 1], [4, 3, 0], [8, 6, 2]], [0, 2, 3, 0, 4, 6, 1, 4, 7]),
  ([[7, 5, 1], [6, 3, 0], [8, 4, 2]], [0, 3, 6, 1, 5, 8, 0, 2, 6]),
  ([[7, 5, 1], [8, 3, 0], [6, 4, 2]], [0, 2, 3, 3, 6, 8, 2, 4, 7]),
  ([[7, 5, 1], [6, 4, 0], [8, 3, 2]], [0, 4, 6, 1, 3, 7, 0, 4, 6]),
  ([[7, 5, 1], [8, 4, 0], [6, 3, 2]], [0, 2, 4, 1, 4, 6, 2, 5, 7]),
  ([[8, 5, 1], [3, 2, 0], [7, 6, 4]], [0, 3, 6, 2, 4, 8, 1, 3, 7]),
  ([[8, 5, 1], [4, 2, 0], [7, 6, 3]], [0, 3, 7, 0, 1, 3, 1, 5, 8]),
  ([[8, 5, 1], [6, 2, 0], [7, 4, 3]], [0, 2, 6, 3, 5, 8, 0, 4, 7]),
  ([[8, 5, 1], [7, 2, 0], [6, 4, 3]], [0, 2, 7, 3, 6, 8, 0, 4, 7]),
  ([[8, 5, 1], [4, 3, 0], [7, 6, 2]], [0, 2, 3, 0, 4, 6, 1, 4, 8]),
  ([[8, 5, 1], [6, 3, 0], [7, 4, 2]], [0, 3, 6, 1, 5, 7, 0, 2, 5]),
  ([[8, 5, 1], [7, 3, 0], [6, 4, 2]], [0, 3, 7, 2, 5, 8, 0, 4, 7]),
  ([[8, 5, 1], [6, 4, 0], [7, 3, 2]], [0, 2, 4, 1, 4, 7, 2, 6, 8]),
  ([[8, 5, 1], [7, 4, 0], [6, 3, 2]], [0, 2, 4, 1, 4, 6, 2, 5, 8]),
  ([[8, 6, 1], [3, 2, 0], [7, 5, 4]], [0, 3, 7, 3, 5, 8, 2, 4, 7]),
  ([[8, 6, 1], [4, 2, 0], [7, 5, 3]], [0, 1, 2, 0, 4, 6, 1, 5, 7]),
  ([[8, 6, 1], [5, 2, 0], [7, 4, 3]], [0, 3, 7, 0, 2, 6, 1, 3, 8]),
  ([[8, 6, 1], [7, 2, 0], [5, 4, 3]], [0, 2, 7, 4, 6, 8, 0, 5, 7]),
  ([[8, 6, 1], [4, 3, 0], [7, 5, 2]], [0, 1, 3, 0, 4, 6, 1, 3, 7]),
  ([[8, 6, 1], [5, 3, 0], [7, 4, 2]], [0, 3, 5, 1, 4, 7, 0, 2, 5]),
  ([[8, 6, 1], [7, 3, 0], [5, 4, 2]], [0, 3, 7, 3, 5, 8, 0, 5, 7]),
  ([[8, 6, 1], [5, 4, 0], [7, 3, 2]], [0, 2, 4, 1, 4, 7, 3, 6, 8]),
  ([[8, 6, 1], [7, 4, 0], [5, 3, 2]], [0, 4, 7, 2, 4, 8, 0, 5, 7]),
  ([[8, 6, 1], [7, 5, 0], [4, 3, 2]], [0, 5, 7, 1, 3, 8, 0, 5, 7]),
  ([[6, 4, 2], [3, 1, 0], [8, 7, 5]], [0, 3, 5, 1, 4, 6, 2, 5, 7]),
  ([[6, 4, 2], [5, 1, 0], [8, 7, 3]], [0, 3, 8, 0, 2, 4, 1, 3, 7]),
  ([[6, 4, 2], [7, 1, 0], [8, 5, 3]], [1, 4, 7, 2, 6, 8, 0, 3, 7]),
  ([[6, 4, 2], [8, 1, 0], [7, 5, 3]], [2, 4, 6, 3, 5, 7, 2, 4, 6]),
  ([[6, 4, 2], [5, 3, 0], [8, 7, 1]], [0, 3, 5, 1, 4, 6, 0, 2, 4]),
  ([[6, 4, 2], [7, 3, 0], [8, 5, 1]], [0, 3, 7, 2, 5, 8, 0, 4, 7]),
  ([[6, 4, 2], [8, 3, 0], [7, 5, 1]], [0, 2, 3, 3, 6, 8, 2, 4, 7]),
  ([[6, 4, 2], [7, 5, 0], [8, 3, 1]], [0, 1, 5, 2, 5, 8, 1, 3, 6]),
  ([[6, 4, 2], [8, 5, 0], [7, 3, 1]], [0, 1, 5, 2, 5, 7, 1, 3, 5]),
  ([[6, 4, 2], [8, 7, 0], [5, 3, 1]], [1, 3, 5, 2, 4, 6, 1, 3, 5]),
  ([[7, 4, 2], [3, 1, 0], [8, 6, 5]], [0, 3, 5, 1, 4, 7, 3, 5, 8]),
  ([[7, 4, 2], [5, 1, 0], [8, 6, 3]], [0, 2, 7, 0, 3, 6, 1, 4, 8]),
  ([[7, 4, 2], [6, 1, 0], [8, 5, 3]], [0, 3, 8, 0, 3, 6, 1, 4, 7]),
  ([[7, 4, 2], [5, 3, 0], [8, 6, 1]], [0, 3, 5, 1, 4, 7, 0, 2, 5]),
  ([[7, 4, 2], [6, 3, 0], [8, 5, 1]], [0, 3, 6, 1, 5, 7, 0, 2, 5]),
  ([[7, 4, 2], [8, 3, 0], [6, 5, 1]], [0, 1, 3, 3, 6, 8, 1, 4, 6]),
  ([[7, 4, 2], [6, 5, 0], [8, 3, 1]], [0, 1, 5, 2, 5, 8, 1, 4, 6]),
  ([[7, 4, 2], [8, 5, 0], [6, 3, 1]], [0, 2, 5, 1, 4, 6, 2, 7, 8]),
  ([[7, 4, 2], [8, 6, 0], [5, 3, 1]], [0, 3, 6, 1, 5, 7, 2, 6, 8]),
  ([[8, 4, 2], [5, 1, 0], [7, 6, 3]], [0, 3, 7, 0, 2, 3, 2, 6, 8]),
  ([[8, 4, 2], [6, 1, 0], [7, 5, 3]], [0, 3, 7, 0, 3, 5, 3, 6, 8]),
  ([[8, 4, 2], [7, 1, 0], [6, 5, 3]], [0, 3, 6, 1, 5, 8, 0, 3, 5]),
  ([[8, 4, 2], [5, 3, 0], [7, 6, 1]], [0, 3, 5, 1, 4, 8, 0, 2, 6]),
  ([[8, 4, 2], [6, 3, 0], [7, 5, 1]], [0, 3, 6, 1, 5, 8, 0, 2, 6]),
  ([[8, 4, 2], [7, 3, 0], [6, 5, 1]], [0, 3, 7, 1, 6, 8, 0, 2, 6]),
  ([[8, 4, 2], [6, 5, 0], [7, 3, 1]], [0, 2, 5, 1, 4, 7, 0, 3, 5]),
  ([[8, 4, 2], [7, 5, 0], [6, 3, 1]], [1, 3, 6, 2, 5, 8, 0, 4, 6]),
  ([[8, 4, 2], [7, 6, 0], [5, 3, 1]], [0, 3, 6, 1, 5, 8, 0, 3, 5]),
  ([[7, 5, 2], [3, 1, 0], [8, 6, 4]], [0, 3, 6, 2, 5, 7, 3, 6, 8]),
  ([[7, 5, 2], [4, 1, 0], [8, 6, 3]], [0, 2, 7, 0, 2, 6, 2, 5, 8]),
  ([[7, 5, 2], [6, 1, 0], [8, 4, 3]], [0, 3, 8, 0, 3, 6, 1, 5, 7]),
  ([[7, 5, 2], [4, 3, 0], [8, 6, 1]], [0, 1, 3, 0, 4, 6, 1, 3, 7]),
  ([[7, 5, 2], [6, 3, 0], [8, 4, 1]], [0, 3, 6, 1, 4, 8, 0, 3, 7]),
  ([[7, 5, 2], [8, 3, 0], [6, 4, 1]], [0, 1, 3, 3, 6, 8, 1, 4, 7]),
  ([[7, 5, 2], [6, 4, 0], [8, 3, 1]], [0, 4, 6, 1, 4, 7, 0, 3, 5]),
  ([[7, 5, 2], [8, 4, 0], [6, 3, 1]], [0, 1, 4, 4, 6, 8, 1, 5, 7]),
  ([[7, 5, 2], [8, 6, 0], [4, 3, 1]], [0, 3, 6, 2, 5, 7, 1, 3, 6]),
  ([[8, 5, 2], [3, 1, 0], [7, 6, 4]], [0, 3, 6, 2, 5, 8, 1, 4, 6]),
  ([[8, 5, 2], [4, 1, 0], [7, 6, 3]], [0, 3, 7, 0, 1, 3, 1, 6, 8]),
  ([[8, 5, 2], [6, 1, 0], [7, 4, 3]], [0, 3, 7, 0, 3, 5, 4, 6, 8]),
  ([[8, 5, 2], [7, 1, 0], [6, 4, 3]], [0, 3, 6, 2, 5, 8, 0, 4, 7]),
  ([[8, 5, 2], [4, 3, 0], [7, 6, 1]], [0, 1, 3, 0, 4, 6, 1, 3, 8]),
  ([[8, 5, 2], [6, 3, 0], [7, 4, 1]], [0, 3, 6, 1, 4, 7, 0, 3, 6]),
  ([[8, 5, 2], [7, 3, 0], [6, 4, 1]], [0, 3, 7, 2, 6, 8, 0, 3, 6]),
  ([[8, 5, 2], [6, 4, 0], [7, 3, 1]], [0, 4, 6, 1, 4, 8, 0, 3, 6]),
  ([[8, 5, 2], [7, 4, 0], [6, 3, 1]], [0, 4, 7, 1, 5, 8, 0, 3, 6]),
  ([[8, 5, 2], [7, 6, 0], [4, 3, 1]], [0, 3, 6, 2, 5, 8, 1, 3, 7]),
  ([[8, 6, 2], [3, 1, 0], [7, 5, 4]], [0, 3, 7, 3, 6, 8, 1, 4, 7]),
  ([[8, 6, 2], [4, 1, 0], [7, 5, 3]], [0, 2, 8, 0, 2, 4, 1, 3, 5]),
  ([[8, 6, 2], [5, 1, 0], [7, 4, 3]], [0, 3, 7, 0, 2, 5, 1, 6, 8]),
  ([[8, 6, 2], [4, 3, 0], [7, 5, 1]], [0, 2, 3, 0, 4, 6, 1, 4, 7]),
  ([[8, 6, 2], [5, 3, 0], [7, 4, 1]], [0, 3, 5, 1, 3, 7, 0, 3, 6]),
  ([[8, 6, 2], [7, 3, 0], [5, 4, 1]], [0, 3, 7, 3, 6, 8, 0, 4, 6]),
  ([[8, 6, 2], [5, 4, 0], [7, 3, 1]], [0, 2, 4, 0, 5, 6, 2, 4, 7]),
  ([[8, 6, 2], [7, 4, 0], [5, 3, 1]], [0, 4, 7, 2, 5, 8, 0, 4, 6]),
  ([[8, 6, 2], [7, 5, 0], [4, 3, 1]], [0, 5, 7, 1, 4, 8, 0, 4, 6]),
  ([[7, 5, 3], [2, 1, 0], [8, 6, 4]], [3, 5, 7, 4, 6, 8, 3, 5, 7]),
  ([[7, 5, 3], [4, 1, 0], [8, 6, 2]], [0, 2, 8, 0, 2, 4, 1, 3, 5]),
  ([[7, 5, 3], [6, 1, 0], [8, 4, 2]], [0, 3, 7, 0, 3, 5, 3, 6, 8]),
  ([[7, 5, 3], [8, 1, 0], [6, 4, 2]], [2, 4, 6, 3, 5, 7, 2, 4, 6]),
  ([[7, 5, 3], [4, 2, 0], [8, 6, 1]], [0, 1, 2, 0, 4, 6, 1, 5, 7]),
  ([[7, 5, 3], [6, 2, 0], [8, 4, 1]], [0, 2, 6, 2, 5, 8, 0, 3, 7]),
  ([[7, 5, 3], [8, 2, 0], [6, 4, 1]], [1, 4, 6, 2, 5, 7, 1, 3, 5]),
  ([[7, 5, 3], [6, 4, 0], [8, 2, 1]], [0, 4, 6, 1, 5, 7, 0, 2, 4]),
  ([[7, 5, 3], [8, 4, 0], [6, 2, 1]], [0, 1, 4, 1, 4, 6, 2, 4, 7]),
  ([[7, 5, 3], [8, 6, 0], [4, 2, 1]], [0, 4, 6, 1, 5, 7, 2, 6, 8]),
  ([[8, 5, 3], [4, 1, 0], [7, 6, 2]], [0, 2, 7, 0, 2, 4, 1, 3, 8]),
  ([[8, 5, 3], [6, 1, 0], [7, 4, 2]], [0, 3, 8, 0, 3, 6, 1, 4, 7]),
  ([[8, 5, 3], [7, 1, 0], [6, 4, 2]], [1, 4, 7, 2, 6, 8, 0, 3, 7]),
  ([[8, 5, 3], [4, 2, 0], [7, 6, 1]], [0, 1, 2, 0, 4, 6, 1, 5, 8]),
  ([[8, 5, 3], [6, 2, 0], [7, 4, 1]], [0, 2, 6, 2, 5, 7, 0, 3, 6]),
  ([[8, 5, 3], [7, 2, 0], [6, 4, 1]], [1, 4, 6, 2, 5, 8, 0, 4, 7]),
  ([[8, 5, 3], [6, 4, 0], [7, 2, 1]], [0, 1, 4, 1, 4, 7, 2, 5, 8]),
  ([[8, 5, 3], [7, 4, 0], [6, 2, 1]], [0, 1, 4, 1, 4, 6, 2, 4, 8]),
  ([[8, 5, 3], [7, 6, 0], [4, 2, 1]], [0, 4, 6, 1, 5, 8, 0, 3, 6]),
  ([[8, 6, 3], [4, 1, 0], [7, 5, 2]], [0, 2, 7, 0, 2, 6, 2, 5, 8]),
  ([[8, 6, 3], [5, 1, 0], [7, 4, 2]], [0, 2, 7, 0, 3, 6, 1, 4, 8]),
  ([[8, 6, 3], [7, 1, 0], [5, 4, 2]], [1, 4, 7, 3, 6, 8, 0, 4, 7]),
  ([[8, 6, 3], [4, 2, 0], [7, 5, 1]], [1, 5, 7, 2, 5, 8, 0, 3, 7]),
  ([[8, 6, 3], [5, 2, 0], [7, 4, 1]], [0, 2, 5, 2, 4, 7, 0, 3, 6]),
  ([[8, 6, 3], [7, 2, 0], [5, 4, 1]], [0, 1, 2, 2, 5, 7, 3, 5, 8]),
  ([[8, 6, 3], [5, 4, 0], [7, 2, 1]], [0, 1, 4, 1, 4, 7, 3, 5, 8]),
  ([[8, 6, 3], [7, 4, 0], [5, 2, 1]], [0, 4, 7, 2, 6, 8, 0, 3, 5]),
  ([[8, 6, 3], [7, 5, 0], [4, 2, 1]], [0, 5, 7, 1, 5, 8, 0, 3, 5]),
  ([[8, 6, 4], [2, 1, 0], [7, 5, 3]], [3, 5, 7, 4, 6, 8, 3, 5, 7]),
  ([[8, 6, 4], [3, 1, 0], [7, 5, 2]], [0, 3, 6, 2, 5, 7, 3, 6, 8]),
  ([[8, 6, 4], [5, 1, 0], [7, 3, 2]], [0, 2, 7, 0, 3, 6, 1, 5, 8]),
  ([[8, 6, 4], [7, 1, 0], [5, 3, 2]], [1, 5, 7, 2, 6, 8, 0, 3, 7]),
  ([[8, 6, 4], [3, 2, 0], [7, 5, 1]], [0, 3, 6, 2, 4, 7, 1, 3, 6]),
  ([[8, 6, 4], [5, 2, 0], [7, 3, 1]], [0, 2, 5, 1, 4, 7, 0, 2, 6]),
  ([[8, 6, 4], [7, 2, 0], [5, 3, 1]], [0, 1, 2, 2, 5, 7, 3, 6, 8]),
  ([[8, 6, 4], [5, 3, 0], [7, 2, 1]], [0, 2, 3, 0, 5, 7, 1, 6, 8]),
  ([[8, 6, 4], [7, 3, 0], [5, 2, 1]], [0, 1, 3, 3, 5, 7, 4, 6, 8]),
  ([[8, 6, 4], [7, 5, 0], [3, 2, 1]], [0, 5, 7, 1, 6, 8, 0, 2, 4])]

private def tableCrossedPairs : List (List (List ℕ) × List ℕ) := [
  ([[0, 2], [1, 3]], [0, 1, 2, 0, 2, 3]),
  ([[1, 3], [0, 2]], [0, 1, 2, 0, 2, 3])]

private def tablePairAndTwoReverseTriples : List (List (List ℕ) × List ℕ) := [
  ([[0, 2], [5, 3, 1], [7, 6, 4]], [0, 2, 4, 1, 3, 5, 2, 4, 6]),
  ([[0, 2], [6, 3, 1], [7, 5, 4]], [0, 2, 4, 1, 3, 6, 2, 5, 7]),
  ([[0, 2], [6, 4, 1], [7, 5, 3]], [0, 2, 5, 2, 4, 6, 1, 3, 5]),
  ([[0, 2], [7, 4, 1], [6, 5, 3]], [0, 2, 5, 2, 4, 7, 1, 3, 6]),
  ([[0, 2], [7, 5, 1], [6, 4, 3]], [0, 2, 6, 3, 5, 7, 1, 4, 6]),
  ([[0, 3], [6, 4, 1], [7, 5, 2]], [0, 1, 3, 0, 3, 6, 2, 4, 7]),
  ([[0, 3], [7, 4, 1], [6, 5, 2]], [0, 2, 3, 0, 3, 5, 1, 4, 7]),
  ([[0, 3], [7, 5, 1], [6, 4, 2]], [0, 1, 3, 0, 3, 5, 1, 3, 6]),
  ([[0, 3], [6, 4, 2], [7, 5, 1]], [0, 1, 3, 0, 3, 5, 1, 3, 6]),
  ([[0, 3], [7, 4, 2], [6, 5, 1]], [0, 1, 3, 0, 3, 5, 1, 3, 7]),
  ([[0, 3], [7, 5, 2], [6, 4, 1]], [0, 1, 3, 0, 3, 6, 2, 4, 7]),
  ([[0, 4], [5, 3, 1], [7, 6, 2]], [0, 2, 4, 0, 4, 6, 1, 3, 5]),
  ([[0, 4], [6, 3, 1], [7, 5, 2]], [0, 1, 4, 0, 4, 6, 1, 3, 7]),
  ([[0, 4], [7, 3, 1], [6, 5, 2]], [0, 2, 4, 0, 4, 5, 2, 4, 7]),
  ([[0, 4], [7, 5, 1], [6, 3, 2]], [0, 2, 4, 0, 4, 6, 1, 5, 7]),
  ([[0, 4], [7, 5, 2], [6, 3, 1]], [0, 1, 4, 0, 4, 6, 1, 3, 7]),
  ([[0, 4], [7, 5, 3], [6, 2, 1]], [0, 1, 4, 0, 4, 6, 1, 4, 7]),
  ([[0, 5], [6, 3, 1], [7, 4, 2]], [0, 2, 4, 1, 3, 6, 0, 3, 5]),
  ([[0, 5], [7, 3, 1], [6, 4, 2]], [0, 1, 5, 2, 5, 7, 1, 3, 5]),
  ([[0, 5], [6, 4, 1], [7, 3, 2]], [0, 2, 5, 0, 5, 7, 1, 4, 6]),
  ([[0, 5], [7, 4, 1], [6, 3, 2]], [0, 2, 5, 0, 5, 6, 3, 5, 7]),
  ([[0, 5], [6, 4, 2], [7, 3, 1]], [0, 1, 5, 2, 5, 7, 1, 3, 5]),
  ([[0, 5], [7, 4, 2], [6, 3, 1]], [0, 2, 4, 1, 3, 6, 0, 3, 5]),
  ([[0, 6], [7, 3, 1], [5, 4, 2]], [0, 2, 4, 1, 3, 7, 0, 4, 6]),
  ([[0, 6], [7, 4, 1], [5, 3, 2]], [0, 2, 5, 2, 4, 7, 0, 4, 6]),
  ([[0, 6], [7, 4, 2], [5, 3, 1]], [0, 3, 5, 1, 4, 7, 0, 3, 5]),
  ([[0, 6], [7, 5, 2], [4, 3, 1]], [0, 3, 6, 2, 5, 7, 0, 3, 6]),
  ([[0, 6], [7, 5, 3], [4, 2, 1]], [0, 4, 6, 1, 5, 7, 0, 2, 5]),
  ([[1, 3], [5, 2, 0], [7, 6, 4]], [1, 3, 6, 0, 3, 5, 1, 4, 6]),
  ([[1, 3], [6, 2, 0], [7, 5, 4]], [1, 3, 7, 0, 4, 6, 1, 4, 7]),
  ([[1, 3], [6, 4, 2], [7, 5, 0]], [0, 3, 5, 1, 4, 6, 0, 2, 5]),
  ([[1, 3], [7, 4, 2], [6, 5, 0]], [0, 3, 5, 1, 4, 7, 0, 2, 6]),
  ([[1, 3], [7, 5, 2], [6, 4, 0]], [0, 3, 6, 2, 5, 7, 0, 3, 6]),
  ([[1, 4], [5, 2, 0], [7, 6, 3]], [1, 3, 4, 1, 4, 6, 0, 2, 5]),
  ([[1, 4], [6, 2, 0], [7, 5, 3]], [0, 1, 2, 2, 4, 6, 3, 5, 7]),
  ([[1, 4], [5, 3, 0], [7, 6, 2]], [1, 2, 4, 1, 4, 6, 0, 2, 4]),
  ([[1, 4], [6, 3, 0], [7, 5, 2]], [0, 3, 6, 2, 5, 7, 0, 3, 5]),
  ([[1, 4], [7, 5, 2], [6, 3, 0]], [0, 3, 6, 2, 5, 7, 0, 3, 5]),
  ([[1, 4], [7, 5, 3], [6, 2, 0]], [0, 1, 2, 2, 4, 6, 3, 5, 7]),
  ([[1, 5], [4, 2, 0], [7, 6, 3]], [1, 3, 5, 0, 2, 4, 3, 5, 6]),
  ([[1, 5], [6, 2, 0], [7, 4, 3]], [1, 3, 5, 1, 5, 7, 0, 2, 6]),
  ([[1, 5], [6, 3, 0], [7, 4, 2]], [0, 1, 3, 0, 3, 5, 1, 3, 7]),
  ([[1, 5], [6, 4, 0], [7, 3, 2]], [1, 2, 5, 1, 5, 7, 0, 2, 5]),
  ([[1, 5], [6, 4, 2], [7, 3, 0]], [0, 1, 3, 0, 3, 5, 1, 3, 6]),
  ([[1, 5], [7, 4, 2], [6, 3, 0]], [0, 1, 3, 0, 3, 5, 1, 3, 7]),
  ([[1, 6], [4, 2, 0], [7, 5, 3]], [0, 1, 2, 0, 4, 6, 1, 5, 7]),
  ([[1, 6], [5, 2, 0], [7, 4, 3]], [1, 3, 6, 0, 3, 5, 3, 6, 7]),
  ([[1, 6], [5, 3, 0], [7, 4, 2]], [0, 1, 3, 0, 3, 6, 1, 4, 7]),
  ([[1, 6], [7, 4, 2], [5, 3, 0]], [0, 1, 3, 0, 3, 6, 1, 4, 7]),
  ([[1, 6], [7, 5, 2], [4, 3, 0]], [0, 1, 3, 0, 3, 6, 2, 4, 7]),
  ([[1, 6], [7, 5, 3], [4, 2, 0]], [0, 1, 2, 0, 4, 6, 1, 5, 7]),
  ([[1, 7], [4, 2, 0], [6, 5, 3]], [1, 3, 5, 0, 2, 4, 1, 3, 7]),
  ([[1, 7], [5, 2, 0], [6, 4, 3]], [1, 3, 6, 0, 3, 5, 1, 3, 7]),
  ([[1, 7], [5, 3, 0], [6, 4, 2]], [0, 3, 5, 1, 4, 6, 0, 2, 4]),
  ([[1, 7], [6, 3, 0], [5, 4, 2]], [1, 4, 7, 0, 3, 6, 2, 4, 7]),
  ([[1, 7], [6, 4, 0], [5, 3, 2]], [1, 5, 7, 0, 2, 6, 2, 5, 7]),
  ([[2, 4], [5, 3, 0], [7, 6, 1]], [1, 4, 6, 0, 2, 5, 2, 4, 6]),
  ([[2, 4], [6, 3, 0], [7, 5, 1]], [0, 3, 6, 2, 4, 7, 0, 4, 6]),
  ([[2, 4], [6, 3, 1], [7, 5, 0]], [0, 2, 4, 1, 3, 6, 0, 3, 5]),
  ([[2, 4], [7, 3, 1], [6, 5, 0]], [0, 2, 4, 1, 3, 7, 0, 3, 6]),
  ([[2, 4], [7, 5, 3], [6, 1, 0]], [0, 4, 6, 1, 5, 7, 0, 2, 6]),
  ([[2, 5], [6, 3, 0], [7, 4, 1]], [0, 2, 3, 0, 3, 5, 1, 4, 7]),
  ([[2, 5], [6, 4, 0], [7, 3, 1]], [0, 2, 4, 0, 4, 5, 2, 4, 7]),
  ([[2, 5], [6, 3, 1], [7, 4, 0]], [0, 2, 4, 0, 4, 5, 2, 4, 6]),
  ([[2, 5], [7, 3, 1], [6, 4, 0]], [0, 2, 4, 0, 4, 5, 2, 4, 7]),
  ([[2, 5], [6, 4, 1], [7, 3, 0]], [0, 2, 3, 0, 3, 5, 1, 4, 6]),
  ([[2, 5], [7, 4, 1], [6, 3, 0]], [0, 2, 3, 0, 3, 5, 1, 4, 7]),
  ([[2, 6], [5, 3, 0], [7, 4, 1]], [0, 2, 3, 0, 3, 6, 1, 5, 7]),
  ([[2, 6], [5, 3, 1], [7, 4, 0]], [0, 2, 4, 0, 4, 6, 1, 3, 5]),
  ([[2, 6], [7, 3, 1], [5, 4, 0]], [0, 2, 4, 0, 4, 6, 3, 5, 7]),
  ([[2, 6], [7, 4, 1], [5, 3, 0]], [0, 2, 3, 0, 3, 6, 1, 5, 7]),
  ([[2, 6], [7, 5, 1], [4, 3, 0]], [0, 2, 3, 0, 3, 6, 2, 5, 7]),
  ([[2, 6], [7, 5, 3], [4, 1, 0]], [0, 2, 4, 0, 4, 6, 1, 3, 7]),
  ([[2, 7], [5, 3, 0], [6, 4, 1]], [0, 2, 5, 0, 5, 7, 1, 4, 6]),
  ([[2, 7], [6, 3, 0], [5, 4, 1]], [1, 2, 4, 1, 4, 7, 0, 3, 5]),
  ([[2, 7], [6, 4, 0], [5, 3, 1]], [0, 2, 4, 0, 4, 7, 1, 4, 6]),
  ([[2, 7], [5, 3, 1], [6, 4, 0]], [0, 2, 4, 0, 4, 7, 1, 4, 6]),
  ([[2, 7], [6, 3, 1], [5, 4, 0]], [0, 2, 4, 0, 4, 7, 2, 4, 6]),
  ([[2, 7], [6, 4, 1], [5, 3, 0]], [0, 2, 5, 0, 5, 7, 1, 4, 6]),
  ([[3, 5], [4, 2, 0], [7, 6, 1]], [1, 3, 5, 0, 2, 4, 1, 3, 6]),
  ([[3, 5], [6, 4, 0], [7, 2, 1]], [1, 5, 7, 0, 2, 6, 3, 5, 7]),
  ([[3, 5], [6, 4, 1], [7, 2, 0]], [0, 2, 5, 2, 4, 6, 1, 3, 5]),
  ([[3, 5], [7, 4, 1], [6, 2, 0]], [0, 2, 5, 2, 4, 7, 1, 3, 6]),
  ([[3, 5], [7, 4, 2], [6, 1, 0]], [0, 3, 5, 1, 4, 7, 0, 3, 5]),
  ([[3, 6], [4, 2, 0], [7, 5, 1]], [0, 2, 6, 3, 5, 7, 1, 4, 6]),
  ([[3, 6], [5, 2, 0], [7, 4, 1]], [0, 2, 5, 2, 4, 7, 0, 3, 6]),
  ([[3, 6], [7, 4, 1], [5, 2, 0]], [0, 2, 5, 2, 4, 7, 0, 3, 6]),
  ([[3, 6], [7, 5, 1], [4, 2, 0]], [0, 2, 6, 3, 5, 7, 1, 4, 6]),
  ([[3, 6], [7, 4, 2], [5, 1, 0]], [0, 3, 5, 0, 5, 6, 2, 5, 7]),
  ([[3, 6], [7, 5, 2], [4, 1, 0]], [0, 3, 4, 0, 4, 6, 1, 5, 7]),
  ([[3, 7], [4, 2, 0], [6, 5, 1]], [1, 3, 5, 0, 2, 4, 3, 5, 7]),
  ([[3, 7], [5, 2, 0], [6, 4, 1]], [0, 2, 5, 2, 4, 6, 0, 3, 5]),
  ([[3, 7], [6, 2, 0], [5, 4, 1]], [1, 3, 4, 1, 4, 7, 0, 3, 6]),
  ([[3, 7], [6, 4, 0], [5, 2, 1]], [1, 3, 5, 1, 5, 7, 0, 2, 4]),
  ([[3, 7], [6, 4, 1], [5, 2, 0]], [0, 2, 5, 2, 4, 6, 0, 3, 5]),
  ([[3, 7], [6, 4, 2], [5, 1, 0]], [0, 3, 5, 0, 5, 7, 1, 3, 6]),
  ([[4, 6], [5, 2, 0], [7, 3, 1]], [0, 2, 5, 1, 4, 7, 0, 2, 6]),
  ([[4, 6], [5, 3, 0], [7, 2, 1]], [1, 4, 6, 0, 2, 5, 1, 4, 7]),
  ([[4, 6], [5, 3, 1], [7, 2, 0]], [0, 2, 4, 1, 3, 5, 2, 4, 6]),
  ([[4, 6], [7, 5, 1], [3, 2, 0]], [0, 2, 6, 3, 5, 7, 2, 4, 6]),
  ([[4, 6], [7, 5, 2], [3, 1, 0]], [0, 3, 6, 2, 5, 7, 1, 3, 5]),
  ([[4, 7], [5, 2, 0], [6, 3, 1]], [0, 2, 4, 1, 3, 6, 2, 5, 7]),
  ([[4, 7], [6, 2, 0], [5, 3, 1]], [0, 2, 4, 1, 3, 5, 2, 4, 7]),
  ([[4, 7], [5, 3, 0], [6, 2, 1]], [1, 4, 6, 0, 2, 5, 4, 6, 7]),
  ([[4, 7], [6, 3, 0], [5, 2, 1]], [1, 4, 5, 1, 5, 7, 0, 2, 6]),
  ([[4, 7], [5, 3, 1], [6, 2, 0]], [0, 2, 4, 1, 3, 5, 2, 4, 7]),
  ([[4, 7], [6, 3, 1], [5, 2, 0]], [0, 2, 4, 1, 3, 6, 2, 5, 7]),
  ([[5, 7], [6, 2, 0], [4, 3, 1]], [1, 3, 7, 0, 4, 6, 1, 5, 7]),
  ([[5, 7], [6, 3, 0], [4, 2, 1]], [1, 4, 7, 0, 3, 6, 1, 5, 7]),
  ([[5, 7], [6, 3, 1], [4, 2, 0]], [0, 2, 4, 1, 3, 6, 0, 2, 5]),
  ([[5, 7], [6, 4, 1], [3, 2, 0]], [0, 2, 5, 2, 4, 6, 3, 5, 7]),
  ([[5, 7], [6, 4, 2], [3, 1, 0]], [0, 3, 5, 1, 4, 6, 2, 4, 7])]

private def tableTwoPairsAndReverseTriple : List (List (List ℕ) × List ℕ) := [
  ([[0, 2], [3, 5], [6, 4, 1]], [0, 2, 5, 2, 4, 6]),
  ([[0, 2], [4, 6], [5, 3, 1]], [0, 2, 4, 1, 3, 5]),
  ([[0, 5], [1, 3], [6, 4, 2]], [0, 3, 5, 1, 4, 6]),
  ([[0, 5], [2, 4], [6, 3, 1]], [0, 2, 4, 1, 3, 6]),
  ([[1, 3], [0, 5], [6, 4, 2]], [0, 3, 5, 1, 4, 6]),
  ([[1, 3], [4, 6], [5, 2, 0]], [1, 3, 6, 0, 3, 5]),
  ([[1, 6], [2, 4], [5, 3, 0]], [1, 4, 6, 0, 2, 5]),
  ([[1, 6], [3, 5], [4, 2, 0]], [1, 3, 5, 0, 2, 4]),
  ([[2, 4], [0, 5], [6, 3, 1]], [0, 2, 4, 1, 3, 6]),
  ([[2, 4], [1, 6], [5, 3, 0]], [1, 4, 6, 0, 2, 5]),
  ([[3, 5], [0, 2], [6, 4, 1]], [0, 2, 5, 2, 4, 6]),
  ([[3, 5], [1, 6], [4, 2, 0]], [1, 3, 5, 0, 2, 4]),
  ([[4, 6], [0, 2], [5, 3, 1]], [0, 2, 4, 1, 3, 5]),
  ([[4, 6], [1, 3], [5, 2, 0]], [1, 3, 6, 0, 3, 5])]

private def tableTwoPairsAndForwardTriple : List (List (List ℕ) × List ℕ) := [
  ([[0, 1, 2], [3, 4], [5, 6]], [0, 1, 2, 3, 4, 5]),
  ([[0, 1, 2], [3, 5], [4, 6]], [0, 1, 2, 3, 4, 5]),
  ([[0, 1, 2], [3, 6], [4, 5]], [0, 1, 2, 3, 4, 5]),
  ([[0, 1, 3], [2, 4], [5, 6]], [0, 1, 3, 1, 4, 5]),
  ([[0, 1, 3], [2, 5], [4, 6]], [0, 1, 3, 1, 4, 5]),
  ([[0, 1, 3], [2, 6], [4, 5]], [0, 1, 3, 1, 4, 5]),
  ([[0, 1, 4], [2, 3], [5, 6]], [0, 1, 4, 1, 2, 5]),
  ([[0, 1, 4], [2, 5], [3, 6]], [0, 1, 4, 1, 2, 5]),
  ([[0, 1, 4], [2, 6], [3, 5]], [0, 1, 4, 1, 2, 5]),
  ([[0, 1, 5], [2, 3], [4, 6]], [0, 1, 5, 1, 2, 3]),
  ([[0, 1, 5], [2, 4], [3, 6]], [0, 1, 5, 1, 2, 3]),
  ([[0, 1, 5], [2, 6], [3, 4]], [0, 1, 5, 1, 2, 3]),
  ([[0, 1, 6], [2, 3], [4, 5]], [0, 1, 6, 1, 2, 3]),
  ([[0, 1, 6], [2, 4], [3, 5]], [0, 1, 6, 1, 2, 3]),
  ([[0, 1, 6], [2, 5], [3, 4]], [0, 1, 6, 1, 2, 3]),
  ([[0, 2, 3], [1, 4], [5, 6]], [0, 2, 3, 2, 4, 5]),
  ([[0, 2, 3], [1, 5], [4, 6]], [0, 2, 3, 2, 4, 5]),
  ([[0, 2, 3], [1, 6], [4, 5]], [0, 2, 3, 2, 4, 5]),
  ([[0, 2, 4], [1, 3], [5, 6]], [0, 2, 4, 1, 3, 5]),
  ([[0, 2, 4], [1, 5], [3, 6]], [0, 2, 4, 1, 3, 5]),
  ([[0, 2, 4], [1, 6], [3, 5]], [0, 2, 4, 1, 3, 5]),
  ([[0, 2, 5], [1, 3], [4, 6]], [0, 2, 5, 1, 2, 4]),
  ([[0, 2, 5], [1, 4], [3, 6]], [0, 2, 5, 1, 2, 4]),
  ([[0, 2, 5], [1, 6], [3, 4]], [0, 2, 5, 1, 2, 4]),
  ([[0, 2, 6], [1, 3], [4, 5]], [0, 2, 6, 1, 2, 3]),
  ([[0, 2, 6], [1, 4], [3, 5]], [0, 2, 6, 1, 2, 3]),
  ([[0, 2, 6], [1, 5], [3, 4]], [0, 2, 6, 1, 2, 3]),
  ([[0, 3, 4], [1, 2], [5, 6]], [0, 3, 4, 2, 3, 5]),
  ([[0, 3, 4], [1, 5], [2, 6]], [0, 3, 4, 2, 3, 5]),
  ([[0, 3, 4], [1, 6], [2, 5]], [0, 3, 4, 2, 3, 5]),
  ([[0, 3, 5], [1, 2], [4, 6]], [0, 3, 5, 1, 3, 4]),
  ([[0, 3, 5], [1, 4], [2, 6]], [0, 3, 5, 1, 3, 4]),
  ([[0, 3, 5], [1, 6], [2, 4]], [0, 3, 5, 1, 3, 4]),
  ([[0, 3, 6], [1, 2], [4, 5]], [0, 3, 6, 1, 2, 4]),
  ([[0, 3, 6], [1, 4], [2, 5]], [0, 3, 6, 1, 2, 4]),
  ([[0, 3, 6], [1, 5], [2, 4]], [0, 3, 6, 1, 2, 4]),
  ([[0, 4, 5], [1, 2], [3, 6]], [0, 4, 5, 2, 3, 4]),
  ([[0, 4, 5], [1, 3], [2, 6]], [0, 4, 5, 2, 3, 4]),
  ([[0, 4, 5], [1, 6], [2, 3]], [0, 4, 5, 2, 3, 4]),
  ([[0, 4, 6], [1, 2], [3, 5]], [0, 4, 6, 1, 3, 4]),
  ([[0, 4, 6], [1, 3], [2, 5]], [0, 4, 6, 1, 3, 4]),
  ([[0, 4, 6], [1, 5], [2, 3]], [0, 4, 6, 1, 3, 4]),
  ([[0, 5, 6], [1, 2], [3, 4]], [0, 5, 6, 2, 3, 4]),
  ([[0, 5, 6], [1, 3], [2, 4]], [0, 5, 6, 2, 3, 4]),
  ([[0, 5, 6], [1, 4], [2, 3]], [0, 5, 6, 2, 3, 4]),
  ([[1, 2, 3], [0, 4], [5, 6]], [0, 4, 5, 2, 3, 4]),
  ([[1, 2, 3], [0, 5], [4, 6]], [0, 4, 5, 0, 5, 6]),
  ([[1, 2, 3], [0, 6], [4, 5]], [0, 4, 5, 2, 3, 4]),
  ([[1, 2, 4], [0, 3], [5, 6]], [0, 3, 5, 1, 3, 4]),
  ([[1, 2, 4], [0, 5], [3, 6]], [0, 3, 5, 0, 5, 6]),
  ([[1, 2, 4], [0, 6], [3, 5]], [0, 3, 5, 1, 3, 4]),
  ([[1, 2, 5], [0, 3], [4, 6]], [0, 3, 4, 2, 3, 5]),
  ([[1, 2, 5], [0, 4], [3, 6]], [0, 3, 4, 0, 4, 6]),
  ([[1, 2, 5], [0, 6], [3, 4]], [0, 3, 4, 2, 3, 5]),
  ([[1, 2, 6], [0, 3], [4, 5]], [0, 3, 4, 2, 3, 6]),
  ([[1, 2, 6], [0, 4], [3, 5]], [0, 3, 4, 0, 4, 5]),
  ([[1, 2, 6], [0, 5], [3, 4]], [0, 3, 4, 2, 3, 6]),
  ([[1, 3, 4], [0, 2], [5, 6]], [0, 2, 5, 1, 2, 4]),
  ([[1, 3, 4], [0, 5], [2, 6]], [0, 2, 5, 0, 5, 6]),
  ([[1, 3, 4], [0, 6], [2, 5]], [0, 2, 5, 1, 2, 4]),
  ([[1, 3, 5], [0, 2], [4, 6]], [0, 2, 6, 1, 3, 5]),
  ([[1, 3, 5], [0, 4], [2, 6]], [0, 2, 4, 0, 4, 6]),
  ([[1, 3, 5], [0, 6], [2, 4]], [0, 2, 6, 1, 3, 5]),
  ([[1, 3, 6], [0, 2], [4, 5]], [0, 4, 5, 2, 4, 6]),
  ([[1, 3, 6], [0, 4], [2, 5]], [0, 2, 4, 0, 4, 5]),
  ([[1, 3, 6], [0, 5], [2, 4]], [0, 4, 5, 2, 4, 6]),
  ([[1, 4, 5], [0, 2], [3, 6]], [0, 2, 3, 2, 4, 5]),
  ([[1, 4, 5], [0, 3], [2, 6]], [0, 2, 3, 0, 3, 6]),
  ([[1, 4, 5], [0, 6], [2, 3]], [0, 2, 3, 2, 4, 5]),
  ([[1, 4, 6], [0, 2], [3, 5]], [0, 2, 3, 2, 4, 6]),
  ([[1, 4, 6], [0, 3], [2, 5]], [0, 2, 3, 0, 3, 5]),
  ([[1, 4, 6], [0, 5], [2, 3]], [0, 2, 3, 2, 4, 6]),
  ([[1, 5, 6], [0, 2], [3, 4]], [0, 2, 3, 2, 5, 6]),
  ([[1, 5, 6], [0, 3], [2, 4]], [0, 2, 3, 0, 3, 4]),
  ([[1, 5, 6], [0, 4], [2, 3]], [0, 2, 3, 2, 5, 6]),
  ([[2, 3, 4], [0, 1], [5, 6]], [0, 1, 5, 1, 2, 3]),
  ([[2, 3, 4], [0, 5], [1, 6]], [0, 1, 5, 0, 5, 6]),
  ([[2, 3, 4], [0, 6], [1, 5]], [0, 1, 5, 1, 2, 3]),
  ([[2, 3, 5], [0, 1], [4, 6]], [0, 1, 4, 1, 2, 5]),
  ([[2, 3, 5], [0, 4], [1, 6]], [0, 1, 4, 0, 4, 6]),
  ([[2, 3, 5], [0, 6], [1, 4]], [0, 1, 4, 1, 2, 5]),
  ([[2, 3, 6], [0, 1], [4, 5]], [0, 1, 4, 1, 2, 6]),
  ([[2, 3, 6], [0, 4], [1, 5]], [0, 1, 4, 0, 4, 5]),
  ([[2, 3, 6], [0, 5], [1, 4]], [0, 1, 4, 1, 2, 6]),
  ([[2, 4, 5], [0, 1], [3, 6]], [0, 1, 3, 1, 4, 5]),
  ([[2, 4, 5], [0, 3], [1, 6]], [0, 1, 3, 0, 3, 6]),
  ([[2, 4, 5], [0, 6], [1, 3]], [0, 1, 3, 1, 4, 5]),
  ([[2, 4, 6], [0, 1], [3, 5]], [0, 1, 3, 1, 4, 6]),
  ([[2, 4, 6], [0, 3], [1, 5]], [0, 1, 3, 0, 3, 5]),
  ([[2, 4, 6], [0, 5], [1, 3]], [0, 1, 3, 1, 4, 6]),
  ([[2, 5, 6], [0, 1], [3, 4]], [0, 1, 3, 1, 5, 6]),
  ([[2, 5, 6], [0, 3], [1, 4]], [0, 1, 3, 0, 3, 4]),
  ([[2, 5, 6], [0, 4], [1, 3]], [0, 1, 3, 1, 5, 6]),
  ([[3, 4, 5], [0, 1], [2, 6]], [0, 1, 2, 3, 4, 5]),
  ([[3, 4, 5], [0, 2], [1, 6]], [0, 1, 2, 0, 2, 6]),
  ([[3, 4, 5], [0, 6], [1, 2]], [0, 1, 2, 3, 4, 5]),
  ([[3, 4, 6], [0, 1], [2, 5]], [0, 1, 2, 3, 4, 6]),
  ([[3, 4, 6], [0, 2], [1, 5]], [0, 1, 2, 0, 2, 5]),
  ([[3, 4, 6], [0, 5], [1, 2]], [0, 1, 2, 3, 4, 6]),
  ([[3, 5, 6], [0, 1], [2, 4]], [0, 1, 2, 3, 5, 6]),
  ([[3, 5, 6], [0, 2], [1, 4]], [0, 1, 2, 0, 2, 4]),
  ([[3, 5, 6], [0, 4], [1, 2]], [0, 1, 2, 3, 5, 6]),
  ([[4, 5, 6], [0, 1], [2, 3]], [0, 1, 2, 4, 5, 6]),
  ([[4, 5, 6], [0, 2], [1, 3]], [0, 1, 2, 0, 2, 3]),
  ([[4, 5, 6], [0, 3], [1, 2]], [0, 1, 2, 4, 5, 6])]

set_option maxRecDepth 100000 in
private theorem checkedForwardTriple : famChk tableForwardTriple 3 [[0, 1, 2]] 2 1 = true := by
  decide +kernel

private def checkTwoReverseTriples : Bool :=
  (List.range 6).all fun c1 => !(decide (True)) || (
  (List.range 6).all fun c2 => !(decide (c1 < c2)) || (
  (List.range 6).all fun c3 => !(decide (c2 < c3)) || (
  (List.range 6).all fun d1 => !(decide (d1 ≠ c1 ∧ d1 ≠ c2 ∧ d1 ≠ c3)) || (
  (List.range 6).all fun d2 => !(decide (d1 < d2 ∧ d2 ≠ c1 ∧ d2 ≠ c2 ∧ d2 ≠ c3)) || (
  (List.range 6).all fun d3 => !(decide (d2 < d3 ∧ d3 ≠ c1 ∧ d3 ≠ c2 ∧ d3 ≠ c3)) || (
  !(crossesB [d1, d2, d3] c1 c2 && crossesB [d1, d2, d3] c2 c3 && crossesB [d1, d2, d3] c3 c1) ||
    famChk tableTwoReverseTriples 6 [[c3, c2, c1], [d3, d2, d1]] 4 3))))))

set_option maxRecDepth 100000 in
private theorem checkTwoReverseTriples_eq : checkTwoReverseTriples = true := by decide +kernel

private theorem checkedTwoReverseTriples :
    ∀ c1 < 6, (True) →
      ∀ c2 < 6, (c1 < c2) →
      ∀ c3 < 6, (c2 < c3) →
      ∀ d1 < 6, (d1 ≠ c1 ∧ d1 ≠ c2 ∧ d1 ≠ c3) →
      ∀ d2 < 6, (d1 < d2 ∧ d2 ≠ c1 ∧ d2 ≠ c2 ∧ d2 ≠ c3) →
      ∀ d3 < 6, (d2 < d3 ∧ d3 ≠ c1 ∧ d3 ≠ c2 ∧ d3 ≠ c3) → (crossesB [d1, d2, d3] c1 c2 &&
        crossesB [d1, d2, d3] c2 c3 && crossesB [d1, d2, d3] c3 c1) = true → famChk
        tableTwoReverseTriples 6 [[c3, c2, c1], [d3, d2, d1]] 4 3 = true := by
  have h := checkTwoReverseTriples_eq
  unfold checkTwoReverseTriples at h
  intro c1 hc1k hc1g
  have h := or_not_decide (List.all_eq_true.1 h c1 (List.mem_range.2 hc1k)) hc1g
  intro c2 hc2k hc2g
  have h := or_not_decide (List.all_eq_true.1 h c2 (List.mem_range.2 hc2k)) hc2g
  intro c3 hc3k hc3g
  have h := or_not_decide (List.all_eq_true.1 h c3 (List.mem_range.2 hc3k)) hc3g
  intro d1 hd1k hd1g
  have h := or_not_decide (List.all_eq_true.1 h d1 (List.mem_range.2 hd1k)) hd1g
  intro d2 hd2k hd2g
  have h := or_not_decide (List.all_eq_true.1 h d2 (List.mem_range.2 hd2k)) hd2g
  intro d3 hd3k hd3g
  have h := or_not_decide (List.all_eq_true.1 h d3 (List.mem_range.2 hd3k)) hd3g
  intro hfg
  exact or_not_bool h hfg

private def checkThreeReverseTriples : Bool :=
  (List.range 9).all fun c1 => !(decide (True)) || (
  (List.range 9).all fun c2 => !(decide (c1 < c2)) || (
  (List.range 9).all fun c3 => !(decide (c2 < c3)) || (
  (List.range 9).all fun d1 => !(decide (d1 ≠ c1 ∧ d1 ≠ c2 ∧ d1 ≠ c3)) || (
  (List.range 9).all fun d2 => !(decide (d1 < d2 ∧ d2 ≠ c1 ∧ d2 ≠ c2 ∧ d2 ≠ c3)) || (
  (List.range 9).all fun d3 => !(decide (d2 < d3 ∧ d3 ≠ c1 ∧ d3 ≠ c2 ∧ d3 ≠ c3)) || (
  (List.range 9).all fun e1 => !(decide (d1 < e1 ∧ e1 ≠ c1 ∧ e1 ≠ c2 ∧ e1 ≠ c3 ∧ e1 ≠ d2 ∧ e1 ≠
    d3)) || (
  (List.range 9).all fun e2 => !(decide (e1 < e2 ∧ e2 ≠ c1 ∧ e2 ≠ c2 ∧ e2 ≠ c3 ∧ e2 ≠ d2 ∧ e2 ≠
    d3)) || (
  (List.range 9).all fun e3 => !(decide (e2 < e3 ∧ e3 ≠ c1 ∧ e3 ≠ c2 ∧ e3 ≠ c3 ∧ e3 ≠ d2 ∧ e3 ≠
    d3)) || (
  !((crossesB [d1, d2, d3] c1 c2 || crossesB [e1, e2, e3] c1 c2) && (crossesB [d1, d2, d3] c2 c3
    || crossesB [e1, e2, e3] c2 c3) && (crossesB [d1, d2, d3] c3 c1 || crossesB [e1, e2, e3] c3
    c1)) || famChk tableThreeReverseTriples 9 [[c3, c2, c1], [d3, d2, d1], [e3, e2, e1]] 4
    3)))))))))

set_option maxRecDepth 100000 in
private theorem checkThreeReverseTriples_eq : checkThreeReverseTriples = true := by decide +kernel

private theorem checkedThreeReverseTriples :
    ∀ c1 < 9, (True) →
      ∀ c2 < 9, (c1 < c2) →
      ∀ c3 < 9, (c2 < c3) →
      ∀ d1 < 9, (d1 ≠ c1 ∧ d1 ≠ c2 ∧ d1 ≠ c3) →
      ∀ d2 < 9, (d1 < d2 ∧ d2 ≠ c1 ∧ d2 ≠ c2 ∧ d2 ≠ c3) →
      ∀ d3 < 9, (d2 < d3 ∧ d3 ≠ c1 ∧ d3 ≠ c2 ∧ d3 ≠ c3) →
      ∀ e1 < 9, (d1 < e1 ∧ e1 ≠ c1 ∧ e1 ≠ c2 ∧ e1 ≠ c3 ∧ e1 ≠ d2 ∧ e1 ≠ d3) →
      ∀ e2 < 9, (e1 < e2 ∧ e2 ≠ c1 ∧ e2 ≠ c2 ∧ e2 ≠ c3 ∧ e2 ≠ d2 ∧ e2 ≠ d3) →
      ∀ e3 < 9, (e2 < e3 ∧ e3 ≠ c1 ∧ e3 ≠ c2 ∧ e3 ≠ c3 ∧ e3 ≠ d2 ∧ e3 ≠ d3) → ((crossesB [d1, d2,
        d3] c1 c2 || crossesB [e1, e2, e3] c1 c2) && (crossesB [d1, d2, d3] c2 c3 ||
        crossesB [e1, e2, e3] c2 c3) && (crossesB [d1, d2, d3] c3 c1 || crossesB [e1, e2, e3] c3
        c1)) = true → famChk tableThreeReverseTriples 9 [[c3, c2, c1], [d3, d2, d1], [e3, e2,
        e1]] 4 3 = true := by
  have h := checkThreeReverseTriples_eq
  unfold checkThreeReverseTriples at h
  intro c1 hc1k hc1g
  have h := or_not_decide (List.all_eq_true.1 h c1 (List.mem_range.2 hc1k)) hc1g
  intro c2 hc2k hc2g
  have h := or_not_decide (List.all_eq_true.1 h c2 (List.mem_range.2 hc2k)) hc2g
  intro c3 hc3k hc3g
  have h := or_not_decide (List.all_eq_true.1 h c3 (List.mem_range.2 hc3k)) hc3g
  intro d1 hd1k hd1g
  have h := or_not_decide (List.all_eq_true.1 h d1 (List.mem_range.2 hd1k)) hd1g
  intro d2 hd2k hd2g
  have h := or_not_decide (List.all_eq_true.1 h d2 (List.mem_range.2 hd2k)) hd2g
  intro d3 hd3k hd3g
  have h := or_not_decide (List.all_eq_true.1 h d3 (List.mem_range.2 hd3k)) hd3g
  intro e1 he1k he1g
  have h := or_not_decide (List.all_eq_true.1 h e1 (List.mem_range.2 he1k)) he1g
  intro e2 he2k he2g
  have h := or_not_decide (List.all_eq_true.1 h e2 (List.mem_range.2 he2k)) he2g
  intro e3 he3k he3g
  have h := or_not_decide (List.all_eq_true.1 h e3 (List.mem_range.2 he3k)) he3g
  intro hfg
  exact or_not_bool h hfg

private def checkCrossedPairs : Bool :=
  (List.range 4).all fun a1 => !(decide (True)) || (
  (List.range 4).all fun a2 => !(decide (a1 < a2)) || (
  (List.range 4).all fun b1 => !(decide (b1 ≠ a1 ∧ b1 ≠ a2)) || (
  (List.range 4).all fun b2 => !(decide (b1 < b2 ∧ b2 ≠ a1 ∧ b2 ≠ a2)) || (
  !(crossesB [b1, b2] a1 a2) || famChk tableCrossedPairs 4 [[a1, a2], [b1, b2]] 4 2))))

set_option maxRecDepth 100000 in
private theorem checkCrossedPairs_eq : checkCrossedPairs = true := by decide +kernel

private theorem checkedCrossedPairs :
    ∀ a1 < 4, (True) →
      ∀ a2 < 4, (a1 < a2) →
      ∀ b1 < 4, (b1 ≠ a1 ∧ b1 ≠ a2) →
      ∀ b2 < 4, (b1 < b2 ∧ b2 ≠ a1 ∧ b2 ≠ a2) → (crossesB [b1, b2] a1 a2) = true → famChk
        tableCrossedPairs 4 [[a1, a2], [b1, b2]] 4 2 = true := by
  have h := checkCrossedPairs_eq
  unfold checkCrossedPairs at h
  intro a1 ha1k ha1g
  have h := or_not_decide (List.all_eq_true.1 h a1 (List.mem_range.2 ha1k)) ha1g
  intro a2 ha2k ha2g
  have h := or_not_decide (List.all_eq_true.1 h a2 (List.mem_range.2 ha2k)) ha2g
  intro b1 hb1k hb1g
  have h := or_not_decide (List.all_eq_true.1 h b1 (List.mem_range.2 hb1k)) hb1g
  intro b2 hb2k hb2g
  have h := or_not_decide (List.all_eq_true.1 h b2 (List.mem_range.2 hb2k)) hb2g
  intro hfg
  exact or_not_bool h hfg

private def checkPairAndTwoReverseTriples : Bool :=
  (List.range 8).all fun a1 => !(decide (True)) || (
  (List.range 8).all fun a2 => !(decide (a1 < a2)) || (
  (List.range 8).all fun x1 => !(decide (x1 ≠ a1 ∧ x1 ≠ a2)) || (
  (List.range 8).all fun x2 => !(decide (x1 < x2 ∧ x2 ≠ a1 ∧ x2 ≠ a2)) || (
  (List.range 8).all fun x3 => !(decide (x2 < x3 ∧ x3 ≠ a1 ∧ x3 ≠ a2)) || (
  (List.range 8).all fun z1 => !(decide (z1 ≠ a1 ∧ z1 ≠ a2 ∧ z1 ≠ x1 ∧ z1 ≠ x2 ∧ z1 ≠ x3)) || (
  (List.range 8).all fun z2 => !(decide (z1 < z2 ∧ z2 ≠ a1 ∧ z2 ≠ a2 ∧ z2 ≠ x1 ∧ z2 ≠ x2 ∧ z2 ≠
    x3)) || (
  (List.range 8).all fun z3 => !(decide (z2 < z3 ∧ z3 ≠ a1 ∧ z3 ≠ a2 ∧ z3 ≠ x1 ∧ z3 ≠ x2 ∧ z3 ≠
    x3)) || (
  !(gapIdx3 a1 x1 x2 x3 != gapIdx3 a2 x1 x2 x3 && thirdGapCrossed [a1, a2] x1 x2 x3 [z1, z2, z3])
    || famChk tablePairAndTwoReverseTriples 8 [[a1, a2], [x3, x2, x1], [z3, z2, z1]] 4 3))))))))

set_option maxRecDepth 100000 in
private theorem checkPairAndTwoReverseTriples_eq : checkPairAndTwoReverseTriples = true := by
  decide +kernel

private theorem checkedPairAndTwoReverseTriples :
    ∀ a1 < 8, (True) →
      ∀ a2 < 8, (a1 < a2) →
      ∀ x1 < 8, (x1 ≠ a1 ∧ x1 ≠ a2) →
      ∀ x2 < 8, (x1 < x2 ∧ x2 ≠ a1 ∧ x2 ≠ a2) →
      ∀ x3 < 8, (x2 < x3 ∧ x3 ≠ a1 ∧ x3 ≠ a2) →
      ∀ z1 < 8, (z1 ≠ a1 ∧ z1 ≠ a2 ∧ z1 ≠ x1 ∧ z1 ≠ x2 ∧ z1 ≠ x3) →
      ∀ z2 < 8, (z1 < z2 ∧ z2 ≠ a1 ∧ z2 ≠ a2 ∧ z2 ≠ x1 ∧ z2 ≠ x2 ∧ z2 ≠ x3) →
      ∀ z3 < 8, (z2 < z3 ∧ z3 ≠ a1 ∧ z3 ≠ a2 ∧ z3 ≠ x1 ∧ z3 ≠ x2 ∧ z3 ≠ x3) → (gapIdx3 a1 x1 x2
        x3 != gapIdx3 a2 x1 x2 x3 && thirdGapCrossed [a1, a2] x1 x2 x3 [z1, z2, z3]) = true →
        famChk tablePairAndTwoReverseTriples 8 [[a1, a2], [x3, x2, x1], [z3, z2, z1]] 4 3 = true
        := by
  have h := checkPairAndTwoReverseTriples_eq
  unfold checkPairAndTwoReverseTriples at h
  intro a1 ha1k ha1g
  have h := or_not_decide (List.all_eq_true.1 h a1 (List.mem_range.2 ha1k)) ha1g
  intro a2 ha2k ha2g
  have h := or_not_decide (List.all_eq_true.1 h a2 (List.mem_range.2 ha2k)) ha2g
  intro x1 hx1k hx1g
  have h := or_not_decide (List.all_eq_true.1 h x1 (List.mem_range.2 hx1k)) hx1g
  intro x2 hx2k hx2g
  have h := or_not_decide (List.all_eq_true.1 h x2 (List.mem_range.2 hx2k)) hx2g
  intro x3 hx3k hx3g
  have h := or_not_decide (List.all_eq_true.1 h x3 (List.mem_range.2 hx3k)) hx3g
  intro z1 hz1k hz1g
  have h := or_not_decide (List.all_eq_true.1 h z1 (List.mem_range.2 hz1k)) hz1g
  intro z2 hz2k hz2g
  have h := or_not_decide (List.all_eq_true.1 h z2 (List.mem_range.2 hz2k)) hz2g
  intro z3 hz3k hz3g
  have h := or_not_decide (List.all_eq_true.1 h z3 (List.mem_range.2 hz3k)) hz3g
  intro hfg
  exact or_not_bool h hfg

private def checkTwoPairsAndReverseTriple : Bool :=
  (List.range 7).all fun a1 => !(decide (True)) || (
  (List.range 7).all fun a2 => !(decide (a1 < a2)) || (
  (List.range 7).all fun b1 => !(decide (b1 ≠ a1 ∧ b1 ≠ a2)) || (
  (List.range 7).all fun b2 => !(decide (b1 < b2 ∧ b2 ≠ a1 ∧ b2 ≠ a2)) || (
  (List.range 7).all fun x1 => !(decide (x1 ≠ a1 ∧ x1 ≠ a2 ∧ x1 ≠ b1 ∧ x1 ≠ b2)) || (
  (List.range 7).all fun x2 => !(decide (x1 < x2 ∧ x2 ≠ a1 ∧ x2 ≠ a2 ∧ x2 ≠ b1 ∧ x2 ≠ b2)) || (
  (List.range 7).all fun x3 => !(decide (x2 < x3 ∧ x3 ≠ a1 ∧ x3 ≠ a2 ∧ x3 ≠ b1 ∧ x3 ≠ b2)) || (
  !(!crossesB [b1, b2] a1 a2 && gapIdx3 a1 x1 x2 x3 != gapIdx3 a2 x1 x2 x3 &&
    thirdGapCrossed [a1, a2] x1 x2 x3 [b1, b2]) || famChk tableTwoPairsAndReverseTriple 7 [[a1,
    a2], [b1, b2], [x3, x2, x1]] 4 2)))))))

set_option maxRecDepth 100000 in
private theorem checkTwoPairsAndReverseTriple_eq : checkTwoPairsAndReverseTriple = true := by
  decide +kernel

private theorem checkedTwoPairsAndReverseTriple :
    ∀ a1 < 7, (True) →
      ∀ a2 < 7, (a1 < a2) →
      ∀ b1 < 7, (b1 ≠ a1 ∧ b1 ≠ a2) →
      ∀ b2 < 7, (b1 < b2 ∧ b2 ≠ a1 ∧ b2 ≠ a2) →
      ∀ x1 < 7, (x1 ≠ a1 ∧ x1 ≠ a2 ∧ x1 ≠ b1 ∧ x1 ≠ b2) →
      ∀ x2 < 7, (x1 < x2 ∧ x2 ≠ a1 ∧ x2 ≠ a2 ∧ x2 ≠ b1 ∧ x2 ≠ b2) →
      ∀ x3 < 7, (x2 < x3 ∧ x3 ≠ a1 ∧ x3 ≠ a2 ∧ x3 ≠ b1 ∧ x3 ≠ b2) → (!crossesB [b1, b2] a1 a2 &&
        gapIdx3 a1 x1 x2 x3 != gapIdx3 a2 x1 x2 x3 && thirdGapCrossed [a1, a2] x1 x2 x3 [b1,
        b2]) = true → famChk tableTwoPairsAndReverseTriple 7 [[a1, a2], [b1, b2], [x3, x2, x1]] 4
        2 = true := by
  have h := checkTwoPairsAndReverseTriple_eq
  unfold checkTwoPairsAndReverseTriple at h
  intro a1 ha1k ha1g
  have h := or_not_decide (List.all_eq_true.1 h a1 (List.mem_range.2 ha1k)) ha1g
  intro a2 ha2k ha2g
  have h := or_not_decide (List.all_eq_true.1 h a2 (List.mem_range.2 ha2k)) ha2g
  intro b1 hb1k hb1g
  have h := or_not_decide (List.all_eq_true.1 h b1 (List.mem_range.2 hb1k)) hb1g
  intro b2 hb2k hb2g
  have h := or_not_decide (List.all_eq_true.1 h b2 (List.mem_range.2 hb2k)) hb2g
  intro x1 hx1k hx1g
  have h := or_not_decide (List.all_eq_true.1 h x1 (List.mem_range.2 hx1k)) hx1g
  intro x2 hx2k hx2g
  have h := or_not_decide (List.all_eq_true.1 h x2 (List.mem_range.2 hx2k)) hx2g
  intro x3 hx3k hx3g
  have h := or_not_decide (List.all_eq_true.1 h x3 (List.mem_range.2 hx3k)) hx3g
  intro hfg
  exact or_not_bool h hfg

private def checkTwoPairsAndForwardTriple : Bool :=
  (List.range 7).all fun c1 => !(decide (True)) || (
  (List.range 7).all fun c2 => !(decide (c1 < c2)) || (
  (List.range 7).all fun c3 => !(decide (c2 < c3)) || (
  (List.range 7).all fun a1 => !(decide (a1 ≠ c1 ∧ a1 ≠ c2 ∧ a1 ≠ c3)) || (
  (List.range 7).all fun a2 => !(decide (a1 < a2 ∧ a2 ≠ c1 ∧ a2 ≠ c2 ∧ a2 ≠ c3)) || (
  (List.range 7).all fun b1 => !(decide (a1 < b1 ∧ b1 ≠ c1 ∧ b1 ≠ c2 ∧ b1 ≠ c3 ∧ b1 ≠ a2)) || (
  (List.range 7).all fun b2 => !(decide (b1 < b2 ∧ b2 ≠ c1 ∧ b2 ≠ c2 ∧ b2 ≠ c3 ∧ b2 ≠ a2)) || (
  !(true) || famChk tableTwoPairsAndForwardTriple 7 [[c1, c2, c3], [a1, a2], [b1, b2]] 4 2)))))))

set_option maxRecDepth 100000 in
private theorem checkTwoPairsAndForwardTriple_eq : checkTwoPairsAndForwardTriple = true := by
  decide +kernel

private theorem checkedTwoPairsAndForwardTriple :
    ∀ c1 < 7, (True) →
      ∀ c2 < 7, (c1 < c2) →
      ∀ c3 < 7, (c2 < c3) →
      ∀ a1 < 7, (a1 ≠ c1 ∧ a1 ≠ c2 ∧ a1 ≠ c3) →
      ∀ a2 < 7, (a1 < a2 ∧ a2 ≠ c1 ∧ a2 ≠ c2 ∧ a2 ≠ c3) →
      ∀ b1 < 7, (a1 < b1 ∧ b1 ≠ c1 ∧ b1 ≠ c2 ∧ b1 ≠ c3 ∧ b1 ≠ a2) →
      ∀ b2 < 7, (b1 < b2 ∧ b2 ≠ c1 ∧ b2 ≠ c2 ∧ b2 ≠ c3 ∧ b2 ≠ a2) → (true) = true → famChk
        tableTwoPairsAndForwardTriple 7 [[c1, c2, c3], [a1, a2], [b1, b2]] 4 2 = true := by
  have h := checkTwoPairsAndForwardTriple_eq
  unfold checkTwoPairsAndForwardTriple at h
  intro c1 hc1k hc1g
  have h := or_not_decide (List.all_eq_true.1 h c1 (List.mem_range.2 hc1k)) hc1g
  intro c2 hc2k hc2g
  have h := or_not_decide (List.all_eq_true.1 h c2 (List.mem_range.2 hc2k)) hc2g
  intro c3 hc3k hc3g
  have h := or_not_decide (List.all_eq_true.1 h c3 (List.mem_range.2 hc3k)) hc3g
  intro a1 ha1k ha1g
  have h := or_not_decide (List.all_eq_true.1 h a1 (List.mem_range.2 ha1k)) ha1g
  intro a2 ha2k ha2g
  have h := or_not_decide (List.all_eq_true.1 h a2 (List.mem_range.2 ha2k)) ha2g
  intro b1 hb1k hb1g
  have h := or_not_decide (List.all_eq_true.1 h b1 (List.mem_range.2 hb1k)) hb1g
  intro b2 hb2k hb2g
  have h := or_not_decide (List.all_eq_true.1 h b2 (List.mem_range.2 hb2k)) hb2g
  intro hfg
  exact or_not_bool h hfg

section Simplification

variable {α β γ : Type*} [Fintype α] [DecidableEq α]

private def orbitMass [AddCommMonoid γ] (weight : ℕ → γ) (σ : Perm α) : γ :=
  ∑ x, weight #(orb σ x)

private theorem orb_equiv [Fintype β] [DecidableEq β] (e : α ≃ β) (σ : Perm α) (x : α) :
    orb (e.symm.trans (σ.trans e)) (e x) = (orb σ x).map e.toEmbedding := by
  have hp (k : ℕ) : ((e.symm.trans (σ.trans e)) ^ k) (e x) = e ((σ ^ k) x) := by
    induction k with
    | zero => rfl
    | succ k ih => simp [pow_succ', Perm.mul_apply, ih]
  ext y
  obtain ⟨y, rfl⟩ := e.surjective y
  simp only [mem_orb, Finset.mem_map, Equiv.coe_toEmbedding, hp, Equiv.apply_eq_iff_eq,
    exists_eq_right]

private theorem mass_equiv [Fintype β] [DecidableEq β] [AddCommMonoid γ]
    (weight : ℕ → γ) (e : α ≃ β) (σ : Perm α) :
    orbitMass weight (e.symm.trans (σ.trans e)) = orbitMass weight σ := by
  unfold orbitMass
  refine (Fintype.sum_equiv e.symm _ _ ?_)
  intro x
  obtain ⟨i, rfl⟩ := e.surjective x
  rw [e.symm_apply_apply, orb_equiv, Finset.card_map]

private theorem long_no_small_period (σ : Perm α) {v : α} (h : 3 < #(orb σ v))
    {k : ℕ} (hk : 0 < k) (hk' : k ≤ 3) : (σ ^ k) v ≠ v := by
  intro he
  have hb (t : ℕ) : (σ ^ t) v = (σ ^ (t % k)) v := by
    have hmul (m : ℕ) : (σ ^ (k * m)) v = v := by
      rw [pow_mul]
      exact Perm.pow_apply_eq_self_of_apply_eq_self he m
    conv_lhs => rw [← Nat.mod_add_div t k, pow_add, Perm.mul_apply, hmul]
  let S := (Finset.univ : Finset (Fin k)).image (fun t : Fin k => (σ ^ (t : ℕ)) v)
  have hS : orb σ v ⊆ S := by
    intro y hy
    obtain ⟨t, rfl⟩ := mem_orb.1 hy
    exact Finset.mem_image.2 ⟨⟨t % k, Nat.mod_lt _ hk⟩, Finset.mem_univ _, (hb t).symm⟩
  have hl := Finset.card_le_card hS
  have hu : #S ≤ k := by simpa [S] using Finset.card_image_le (s := (Finset.univ : Finset (Fin k)))
  omega

private theorem mass_splitCycle [AddCommMonoid γ] (weight : ℕ → γ) (σ : Perm α) (v : α)
    (h : 3 < #(orb σ v)) :
    let C := orb σ v
    let d := #C
    orbitMass weight (splitCycle σ v) =
      (∑ x ∈ Finset.univ \ C, weight #(orb σ x)) + (d - 2) • weight (d - 2) + 3 • weight 3 := by
  dsimp only
  set C := orb σ v
  set u := σ v
  set w := σ u
  set τ := splitCycle σ v
  have huv : u ≠ v := by simpa [u] using long_no_small_period σ h (k := 1) (by decide) (by decide)
  have hwv : w ≠ v := by
    simpa [u, w, pow_two, Perm.mul_apply] using long_no_small_period σ h (k := 2) (by decide) (by
      decide)
  have huw : u ≠ w := fun he => huv (σ.injective he.symm)
  have hu : u ∈ C := mem_orb.2 ⟨1, by simp [u]⟩
  have hw : w ∈ C := mem_orb.2 ⟨2, by simp [u, w, pow_two, Perm.mul_apply]⟩
  let R := (C.erase u).erase w
  have hw' : w ∈ C.erase u := Finset.mem_erase.2 ⟨huw.symm, hw⟩
  have hRW : w ∉ R := Finset.notMem_erase _ _
  have hRU : u ∉ insert w R := by simp [R, huw]
  have hC : insert u (insert w R) = C := by simp [R, Finset.insert_erase hw', Finset.insert_erase
    hu]
  have hR : #R = #C - 2 := by rw [Finset.card_erase_of_mem hw', Finset.card_erase_of_mem hu]; omega
  obtain ⟨hB, hrest, hout⟩ := orbit_splitCycle σ v huv hwv
  have hsize : #(orb τ none) = 3 := by
    rw [hB]
    simp [Finset.card_insert_of_notMem, u, w, huw]
  have hsu : #(orb τ (some u)) = 3 := by
    rw [orb_eq_of_mem (by rw [hB]; simp [u]), hsize]
  have hsw : #(orb τ (some w)) = 3 := by
    rw [orb_eq_of_mem (by rw [hB]; simp [u, w]), hsize]
  have hRsum : ∑ x ∈ R, weight #(orb τ (some x)) = (#C - 2) • weight (#C - 2) := by
    rw [← hR]
    refine (Finset.sum_congr rfl fun x hx => ?_).trans (Finset.sum_const _)
    rw [hrest x hx, Finset.card_map]
  have hout' : ∑ x ∈ Finset.univ \ C, weight #(orb τ (some x)) =
      ∑ x ∈ Finset.univ \ C, weight #(orb σ x) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hout x (Finset.mem_sdiff.1 hx).2, Finset.card_map]
  unfold orbitMass
  rw [Fintype.sum_option, hsize, ← Finset.sum_sdiff (Finset.subset_univ C), hout',
    ← hC, Finset.sum_insert hRU, Finset.sum_insert hRW, hsu, hsw]
  rw [hC] at *
  rw [hRsum]
  abel

private theorem mass_before_split [AddCommMonoid γ] (weight : ℕ → γ) (σ : Perm α) (v : α) :
    let C := orb σ v
    orbitMass weight σ = (∑ x ∈ Finset.univ \ C, weight #(orb σ x)) + #C • weight #C := by
  dsimp only
  unfold orbitMass
  rw [← Finset.sum_sdiff (Finset.subset_univ (orb σ v))]
  congr 1
  exact (Finset.sum_congr rfl fun x hx => by rw [orb_eq_of_mem hx]).trans (Finset.sum_const _)

private def longMass (σ : Perm α) : ℕ := orbitMass (fun k => if 3 < k then 1 else 0) σ

private theorem longMass_splitCycle (σ : Perm α) {v : α} (h : 3 < #(orb σ v)) :
    longMass (splitCycle σ v) < longMass σ := by
  unfold longMass
  rw [mass_splitCycle _ _ _ h, mass_before_split _ _ v]
  generalize hd : #(orb σ v) = d at h ⊢
  have h3 : ¬ (3 : ℕ) < 3 := by decide
  simp only [ite_eq_left h, ite_eq_right h3, nsmul_eq_mul, Nat.mul_zero, Nat.mul_one, add_zero]
  by_cases h' : 3 < d - 2 <;> simp [h'] <;> omega

private theorem wt_split_mass (d : ℕ) (h : 3 < d) :
    (d - 2) • wt (d - 2) + 3 • wt 3 = d • wt d := by
  have he : Even (d - 2) ↔ Even d := by simp only [Nat.even_iff]; omega
  have hd : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd' : (0 : ℚ) < ((d - 2 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < d - 2)
  rw [show 3 • wt 3 = (2 : ℚ) by norm_num [wt, show ¬ Even (3 : ℕ) by decide]]
  simp only [wt, he, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega : 2 ≤ d)]
  rw [Nat.cast_sub (by omega : 2 ≤ d)] at hd'
  split_ifs <;> field_simp [ne_of_gt hd, ne_of_gt hd'] <;> ring

private theorem defect_splitCycle (σ : Perm α) {v : α} (h : 3 < #(orb σ v)) :
    Dq (splitCycle σ v) = Dq σ := by
  change orbitMass wt (splitCycle σ v) = orbitMass wt σ
  rw [mass_splitCycle wt σ v h, mass_before_split wt σ v, add_assoc, wt_split_mass _ h]

private def HasEvenCycle (σ : Perm α) : Prop := ∃ v, Even #(orb σ v)

private theorem hasEvenCycle_splitCycle (σ : Perm α) {v : α} (h : 3 < #(orb σ v)) :
    HasEvenCycle σ → HasEvenCycle (splitCycle σ v) := by
  rintro ⟨x, hx⟩
  have hu : σ v ≠ v := by simpa using long_no_small_period σ h (k := 1) (by decide) (by decide)
  have hw : σ (σ v) ≠ v := by
    simpa [pow_two, Perm.mul_apply] using long_no_small_period σ h (k := 2) (by decide) (by decide)
  obtain ⟨-, hrest, hout⟩ := orbit_splitCycle σ v hu hw
  by_cases hm : x ∈ orb σ v
  · have hv : v ∈ (orb σ v |>.erase (σ v)).erase (σ (σ v)) := by
      simp [hu.symm, hw.symm, mem_orb_self]
    refine ⟨some v, ?_⟩
    rw [hrest v hv, Finset.card_map, Finset.card_erase_of_mem, Finset.card_erase_of_mem]
    · rw [orb_eq_of_mem hm] at hx
      simp only [Nat.even_iff] at hx ⊢
      omega
    · exact mem_orb.2 ⟨1, by simp⟩
    · exact Finset.mem_erase.2 ⟨fun e => hu (σ.injective e), mem_orb.2 ⟨2, by simp [pow_two,
      Perm.mul_apply]⟩⟩
  · exact ⟨some x, by rwa [hout x hm, Finset.card_map]⟩

end Simplification

private theorem erase_value_at {l : List ℕ} (h : l.Nodup) {i : ℕ} (hi : i < l.length) :
    l.filter (· != l[i]) = l.eraseIdx i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rcases List.nodup_cons.1 h with ⟨hx, hxs⟩
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.eraseIdx_cons_zero, List.filter_cons,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact List.filter_eq_self.2 (fun y hy => by simpa using ne_of_mem_of_not_mem hy hx)
    | succ i =>
      simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
      have hne : x ≠ xs[i]'(by simpa using hi) := fun he => hx (he ▸ List.getElem_mem _)
      rw [List.filter_cons_of_pos (by simpa using hne), ih hxs (by simpa using hi)]

private def deleteRank (b i : ℕ) : ℕ := if i < b then i else i - 1

private theorem deleteRank_succAbove {k : ℕ} (b : Fin (k + 1)) (i : Fin k) :
    deleteRank b.val (b.succAbove i).val = i.val := by
  simp only [deleteRank, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ,
    apply_ite Fin.val]
  split_ifs <;> omega

private theorem project_insert_word {k : ℕ} (f : Perm (Fin k)) (a b : Fin (k + 1)) :
    project (· != b.val) (deleteRank b.val) (permWord (insertPerm f a b)) = permWord f := by
  let g := insertPerm f a b
  change project (· != b.val) (deleteRank b.val) (permWord g) = permWord f
  have ha : a.val < (permWord g).length := by rw [permWord_length]; exact a.2
  have hb : (permWord g)[a.val] = b.val := by
    rw [permWord_getElem]
    exact congrArg Fin.val (insertPerm_at f a b)
  unfold project
  rw [← hb, erase_value_at ((permWord_perm_range g).nodup_iff.2 List.nodup_range) ha, hb]
  apply List.ext_getElem
  · simp [permWord_length, List.length_eraseIdx, Nat.le_of_lt_succ a.isLt]
  · intro i hi hj
    have hik : i < k := by rwa [permWord_length] at hj
    rw [List.getElem_map, permWord_getElem]
    by_cases ht : i < a.val
    · rw [List.getElem_eraseIdx_of_lt _ ht, permWord_getElem]
      have h : a.succAbove (⟨i, hik⟩ : Fin k) = ⟨i, by omega⟩ :=
        Fin.succAbove_of_castSucc_lt _ _ ht
      change deleteRank b.val (g (⟨i, _⟩ : Fin (k + 1))).val = _
      rw [← h, insertPerm_succAbove, deleteRank_succAbove]
    · rw [List.getElem_eraseIdx_of_ge _ (Nat.le_of_not_gt ht), permWord_getElem]
      have h : a.succAbove (⟨i, hik⟩ : Fin k) = ⟨i + 1, by omega⟩ :=
        Fin.succAbove_of_le_castSucc _ _ (Nat.le_of_not_gt ht)
      change deleteRank b.val (g (⟨i + 1, _⟩ : Fin (k + 1))).val = _
      rw [← h, insertPerm_succAbove, deleteRank_succAbove]

private theorem permWord_one (k : ℕ) : permWord (1 : Perm (Fin k)) = List.range k := by
  apply List.ext_getElem
  · simp [permWord_length]
  · intro i hi hj
    rw [permWord_getElem, Perm.one_apply, List.getElem_range]

private theorem sorts_insert_implies_sorts {n m : ℕ} {p : List ℕ} (h : Framed n p)
    {a b : Fin (n + 2)} (hb : b ≠ 0)
    (ha : a ≠ 0) (hs : SortingByTranspositionsFeasible
      (permWord (insertPerm h.toPerm a.castSucc b.castSucc), m)) :
    SortingByTranspositionsFeasible (p, m) := by
  let H := insertPerm_framed h ha hb
  have hb' : b.val ≠ 0 := fun he => hb (Fin.ext he)
  obtain ⟨moves, hlen, hvalid, hsorted⟩ := hs
  have hv : LegalMoves (permWord (insertPerm h.toPerm a.castSucc b.castSucc)) moves := by
    intro o ho
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hvalid o ho
    have hh := H.length_eq
    exact ⟨h₁, h₂, h₃, by dsimp at h₄ ⊢; omega⟩
  obtain ⟨moves', hlen', hv', hsorted'⟩ := project_moves (· != b.val) (deleteRank b.val)
    (by simpa using Ne.symm hb') (by simpa using Nat.ne_of_gt b.isLt) moves H hv
  have hp : project (· != b.val) (deleteRank b.val)
      (permWord (insertPerm h.toPerm a.castSucc b.castSucc)) = p :=
    (project_insert_word h.toPerm a.castSucc b.castSucc).trans (permWord_toPerm h)
  rw [hp] at hv' hsorted'
  have ht : project (· != b.val) (deleteRank b.val) (List.range (n + 3)) = List.range (n + 2) := by
    rw [← permWord_one (n + 3), ← permWord_one (n + 2)]
    have hid : insertPerm (1 : Perm (Fin (n + 2))) b.castSucc b.castSucc = 1 := by
      ext x : 1
      simp [insertPerm]
    conv_lhs => rw [← hid]
    exact project_insert_word 1 b.castSucc b.castSucc
  have htarget : runMoves (permWord (insertPerm h.toPerm a.castSucc b.castSucc)) moves =
    List.range (n + 3) := by simpa only [runMoves, H.length_eq] using hsorted
  rw [htarget, ht] at hsorted'
  refine ⟨moves', hlen'.trans hlen, ?_, by simpa only [runMoves, h.length_eq] using hsorted'⟩
  intro o ho
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hv' o ho
  exact ⟨h₁, h₂, h₃, by dsimp; omega⟩

private def Simple {m : ℕ} (σ : Perm (Fin m)) : Prop := ∀ v, #(orb σ v) ≤ 3

private theorem framed_simplify {n : ℕ} {p : List ℕ} (h : Framed n p) :
    ∃ (n' : ℕ) (p' : List ℕ) (H : Framed n' p'), Simple H.cyc ∧ Dq H.cyc = Dq h.cyc ∧
      (HasEvenCycle h.cyc → HasEvenCycle H.cyc) ∧
      ∀ m, SortingByTranspositionsFeasible (p', m) → SortingByTranspositionsFeasible (p, m) := by
  generalize hcard : longMass h.cyc = d
  induction d using Nat.strong_induction_on generalizing n p with
  | ind d ih =>
    by_cases hs : Simple h.cyc
    · exact ⟨n, p, h, hs, rfl, id, fun _ => id⟩
    unfold Simple at hs
    push Not at hs
    obtain ⟨v, hv⟩ := hs
    let w := h.cyc (h.cyc v)
    let b := h.toPerm (h.cyc w)
    have h₀ : v ≠ 0 := by
      rintro rfl
      have he : orb h.cyc 0 = {0} := by
        ext x
        rw [mem_orb_iff_sameCycle, Finset.mem_singleton]
        exact ⟨fun ht => (ht.eq_of_left h.cyc_apply_zero).symm,
          fun ht => ht ▸ Perm.SameCycle.refl _ _⟩
      simp [he] at hv
    have hcyc : ∀ x, h.cyc x ≠ 0 ↔ x ≠ 0 := by
      intro x
      nth_rw 1 [← h.cyc_apply_zero]
      exact h.cyc.injective.ne_iff
    have h₁ : b ≠ 0 := by
      have hzero : h.toPerm 0 = 0 := Fin.ext (by rw [h.toPerm_apply_val]; exact h.getElem_zero)
      change h.toPerm (h.cyc w) ≠ 0
      nth_rw 1 [← hzero]
      rw [h.toPerm.injective.ne_iff]
      exact (hcyc w).2 ((hcyc (h.cyc v)).2 ((hcyc v).2 h₀))
    let P := permWord (insertPerm h.toPerm v.castSucc b.castSucc)
    let H : Framed (n + 1) P := insertPerm_framed h h₀ h₁
    let e := finSuccEquiv' v.castSucc
    have hsplit : e.symm.trans (H.cyc.trans e) = splitCycle h.cyc v := cyc_insert h₀ h₁
    have hmass : longMass H.cyc < d := by
      have hlt := longMass_splitCycle h.cyc hv
      rw [← hsplit, longMass, mass_equiv, ← longMass, hcard] at hlt
      exact hlt
    have hdefect : Dq H.cyc = Dq h.cyc := by
      change orbitMass wt H.cyc = Dq h.cyc
      rw [← mass_equiv wt e, hsplit]
      exact defect_splitCycle h.cyc hv
    have heven : HasEvenCycle h.cyc → HasEvenCycle H.cyc := by
      intro he
      obtain ⟨x, hx⟩ := hasEvenCycle_splitCycle h.cyc hv he
      rw [← hsplit] at hx
      obtain ⟨i, rfl⟩ := e.surjective x
      rw [orb_equiv, Finset.card_map] at hx
      exact ⟨i, hx⟩
    obtain ⟨n', p', H', hsimple, hd, he, hsort⟩ := ih _ hmass H rfl
    exact ⟨n', p', H', hsimple, hd.trans hdefect, he ∘ heven,
      fun m hm => sorts_insert_implies_sorts h h₁ h₀ (hsort m hm)⟩

/-! ### Lifting finite certificates -/

private def CycleWord {m : ℕ} (σ : Perm (Fin m)) (c : List (Fin m)) : Prop :=
  ∀ (j : ℕ) (hj : j < c.length), σ c[j] = c.getD ((j + 1) % c.length) c[j]

private theorem exists_config_moves {m k nm : ℕ} {σ : Perm (Fin m)}
    {cs : List (List (Fin m))} (hlen : cs.flatten.length = k) (hk : 0 < k)
    (hnd : cs.flatten.Nodup) (h₀ : ∀ x ∈ cs.flatten, x.val ≠ 0) (hcyc : ∀ c ∈ cs, CycleWord σ c)
    {tbl : List (List (List ℕ) × List ℕ)} {r : ℚ}
    (hcheck : ∀ rk : Fin m → Fin k,
      (∀ x ∈ cs.flatten, ∀ y ∈ cs.flatten, rk x < rk y ↔ x < y) →
      (∀ x ∈ cs.flatten, ∀ y ∈ cs.flatten, rk x = rk y ↔ x = y) →
      famChk tbl k (cs.map (fun c => c.map (fun x => (rk x).val))) r nm = true) :
    ∃ moves : List (Fin m × Fin m × Fin m), moves.length = nm ∧ ValidMoves moves ∧
      (∀ t ∈ moves, t.1.val ≠ 0) ∧ Dq (applyMoves σ moves) = Dq σ - r ∧
      ((∃ y ∉ cs.flatten, Even #(orb σ y)) → HasEvenCycle (applyMoves σ moves)) := by
  let S := cs.flatten.toFinset
  have hS : S.card = k := by simpa [S, List.toFinset_card_of_nodup hnd] using hlen
  let iso := S.orderIsoOfFin hS
  let e := S.orderEmbOfFin hS
  let rk (x : Fin m) : Fin k := if hx : x ∈ S then iso.symm ⟨x, hx⟩ else ⟨0, hk⟩
  have hrk (x : Fin m) (hx : x ∈ S) : e (rk x) = x := by
    simp [rk, hx, e, ← Finset.coe_orderIsoOfFin_apply, iso]
  have hlt (x : Fin m) (hx : x ∈ cs.flatten) (y : Fin m) (hy : y ∈ cs.flatten) :
      rk x < rk y ↔ x < y := by
    rw [← e.lt_iff_lt, hrk x (by simpa [S] using hx), hrk y (by simpa [S] using hy)]
  have heq (x : Fin m) (hx : x ∈ cs.flatten) (y : Fin m) (hy : y ∈ cs.flatten) :
      rk x = rk y ↔ x = y := by
    rw [← e.injective.eq_iff, hrk x (by simpa [S] using hx), hrk y (by simpa [S] using hy)]
  have hcl (x : Fin m) (hx : x ∈ S) : σ x ∈ S := by
    obtain ⟨c, hc, hx'⟩ := List.mem_flatten.1 (List.mem_toFinset.1 hx)
    let j := c.idxOf x
    have hj : j < c.length := List.idxOf_lt_length_iff.2 hx'
    have h : c[j] = x := List.getElem_idxOf hj
    have h' := hcyc c hc j hj
    have hl : (j + 1) % c.length < c.length := Nat.mod_lt _ (by omega)
    rw [List.getD_eq_getElem _ _ hl, h] at h'
    rw [h']
    exact List.mem_toFinset.2 (List.mem_flatten.2 ⟨c, hc, List.getElem_mem hl⟩)
  let g : Perm (Fin k) := iso.toEquiv.trans
    ((σ.subtypePermOfFintype hcl).trans iso.toEquiv.symm)
  have hg (i : Fin k) : σ (e i) = e (g i) := by
    change σ (iso i).val = (iso (iso.symm ((σ.subtypePermOfFintype hcl) (iso i)))).val
    rw [iso.apply_symm_apply]
    rfl
  let ws := cs.map (fun c => c.map (fun x => (rk x).val))
  have hword : listOf g = cfgL k ws := by
    apply listOf_eq_cfgL
    · intro i hi
      have hx : e ⟨i, hi⟩ ∈ S := S.orderEmbOfFin_mem _ _
      obtain ⟨c, hc, hxc⟩ := List.mem_flatten.1 (List.mem_toFinset.1 hx)
      refine ⟨c.map (fun x => (rk x).val), List.mem_map.2 ⟨c, hc, rfl⟩,
        List.mem_map.2 ⟨e ⟨i, hi⟩, hxc, ?_⟩⟩
      exact congrArg Fin.val (e.injective (hrk _ hx))
    · intro d hd j hj hdk
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
      have hlen' : (c.map (fun x => (rk x).val)).length = c.length := List.length_map _
      have hj' : j < c.length := hlen' ▸ hj
      have hmod : (j + 1) % c.length < c.length := Nat.mod_lt _ (by omega)
      have hci : c[j] ∈ S := List.mem_toFinset.2 (List.mem_flatten.2 ⟨c, hc, List.getElem_mem hj'⟩)
      have hcm : c[(j + 1) % c.length] ∈ S :=
        List.mem_toFinset.2 (List.mem_flatten.2 ⟨c, hc, List.getElem_mem hmod⟩)
      have he : g (rk c[j]) = rk c[(j + 1) % c.length] := by
        apply e.injective
        rw [← hg, hrk _ hci, hrk _ hcm, hcyc c hc j hj', List.getD_eq_getElem _ _ hmod]
      have hi : (⟨(c.map (fun x => (rk x).val))[j], hdk⟩ : Fin k) = rk c[j] :=
        Fin.ext (List.getElem_map _)
      rw [hi, he]
      have hmod' : (j + 1) % c.length < (c.map fun x => (rk x).val).length := hlen'.symm ▸ hmod
      rw [hlen', List.getD_eq_getElem _ _ hmod', List.getElem_map]
  obtain ⟨small, hsmall, hv, hd⟩ := exists_moves_of_famChk g hword (hcheck rk hlt heq)
  have he₀ (i : Fin k) : (e i).val ≠ 0 := by
    intro h
    have hm := S.orderEmbOfFin_mem hS i
    exact h₀ (e i) (List.mem_toFinset.1 hm) h
  obtain ⟨moves, hl, hv', hz, hm, hkeep⟩ := lift_moves small σ g e hg hv he₀
  refine ⟨moves, hl.trans hsmall, hv', hz, by linarith, ?_⟩
  rintro ⟨y, hy, hy'⟩
  apply hkeep y _ hy'
  rw [Finset.range_orderEmbOfFin]
  exact fun h => hy (List.mem_toFinset.1 h)

section SimpleCycles

variable {m : ℕ} {σ : Perm (Fin m)}

private theorem orb_fixed {a : Fin m} (h : σ a = a) : orb σ a = {a} := by
  ext b
  rw [mem_orb_iff_sameCycle, Finset.mem_singleton]
  exact ⟨fun h' => (h'.eq_of_left h).symm, fun h' => h' ▸ Perm.SameCycle.refl _ _⟩

private theorem orb_pair {a b : Fin m} (ha : σ a = b) (hb : σ b = a) :
    orb σ a = {a, b} := by
  apply orb_eq_set_of_closed (by simp)
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> simp [ha, hb]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Perm.SameCycle.refl _ _
    · simpa [ha] using (Perm.SameCycle.refl σ a).apply_right

private theorem orb_triple {a b c : Fin m} (ha : σ a = b) (hb : σ b = c) (hc : σ c = a) :
    orb σ a = {a, b, c} := by
  apply orb_eq_set_of_closed (by simp)
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> simp [ha, hb, hc]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Perm.SameCycle.refl _ _
    · simpa [ha] using (Perm.SameCycle.refl σ a).apply_right
    · simpa [ha, hb] using ((Perm.SameCycle.refl σ a).apply_right).apply_right

private theorem orbit_of_simple (hs : Simple σ) (a : Fin m) :
    σ a = a ∨ (∃ x y, x < y ∧ σ x = y ∧ σ y = x ∧ orb σ a = {x, y}) ∨
      ∃ x y z, x < y ∧ y < z ∧
        ((σ x = y ∧ σ y = z ∧ σ z = x) ∨ (σ x = z ∧ σ z = y ∧ σ y = x)) ∧
        orb σ a = {x, y, z} := by
  by_cases ha : σ a = a
  · exact Or.inl ha
  right
  let b := σ a
  let c := σ b
  have hab : a ≠ b := fun h => ha h.symm
  by_cases hc : c = a
  · left
    have ho := orb_pair (σ := σ) (a := a) (b := b) rfl hc
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, rfl, hc, ho⟩
    · exact ⟨b, a, h, hc, rfl, by
        rw [ho]
        ext t
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto⟩
  right
  have hac : a ≠ c := fun h => hc h.symm
  have hbc : b ≠ c := fun h => hab (σ.injective h)
  have hd : σ c = a := by
    by_contra hd
    have hdb : σ c ≠ b := fun he => hc (σ.injective he)
    have hdc : σ c ≠ c := fun he => hbc (σ.injective he).symm
    have hcard : ({a, b, c, σ c} : Finset (Fin m)).card = 4 := by
      simp [Finset.card_insert_of_notMem, hab, hac, Ne.symm hd, hbc, Ne.symm hdb, Ne.symm hdc]
    have hsub : ({a, b, c, σ c} : Finset (Fin m)) ⊆ orb σ a := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact mem_orb_self _ _
      · exact mem_orb.2 ⟨1, by simp [b]⟩
      · exact mem_orb.2 ⟨2, by simp [c, b, pow_two, Perm.mul_apply]⟩
      · exact mem_orb.2 ⟨3, by simp [c, b, pow_succ, Perm.mul_apply]⟩
    have h₁ := Finset.card_le_card hsub
    have h₂ := hs a
    omega
  have ho := orb_triple (σ := σ) (a := a) (b := b) (c := c) rfl rfl hd
  have h₁ : σ a = b := rfl
  have h₂ : σ b = c := rfl
  rcases lt_or_gt_of_ne hab with hab' | hab' <;>
    rcases lt_or_gt_of_ne hbc with hbc' | hbc' <;>
    rcases lt_or_gt_of_ne hac with hac' | hac'
  all_goals first | (exfalso; omega) |
    (first
    | exact ⟨a, b, c, hab', hbc', Or.inl ⟨h₁, h₂, hd⟩, ho⟩
    | refine ⟨a, c, b, hac', hbc', Or.inr ⟨h₁, h₂, hd⟩, ?_⟩
    | refine ⟨b, a, c, hab', hac', Or.inr ⟨h₂, hd, h₁⟩, ?_⟩
    | refine ⟨b, c, a, hbc', hac', Or.inl ⟨h₂, hd, h₁⟩, ?_⟩
    | refine ⟨c, a, b, hac', hab', Or.inl ⟨hd, h₁, h₂⟩, ?_⟩
    | refine ⟨c, b, a, hbc', hab', Or.inr ⟨hd, h₁, h₂⟩, ?_⟩)
  all_goals
    rw [ho]
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

private theorem cycleWord_pair {x y : Fin m} (hx : σ x = y) (hy : σ y = x) :
    CycleWord σ [x, y] := by
  intro k hk
  simp only [List.length_cons, List.length_nil] at hk
  interval_cases k <;> simp [hx, hy]

private theorem cycleWord_triple {x y z : Fin m} (hx : σ x = y) (hy : σ y = z)
    (hz : σ z = x) : CycleWord σ [x, y, z] := by
  intro k hk
  simp only [List.length_cons, List.length_nil] at hk
  interval_cases k <;> simp [hx, hy, hz]

private theorem disjoint_orbs {a b : Fin m} (h : b ∉ orb σ a) :
    Disjoint (orb σ a) (orb σ b) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  have he := (orb_eq_of_mem hx).symm.trans (orb_eq_of_mem hx')
  exact h (he.symm ▸ mem_orb_self σ b)

private theorem zero_notMem_orb {a : Fin m} [NeZero m] (h₀ : σ 0 = 0) (ha : σ a ≠ a) :
    0 ∉ orb σ a := by
  intro hm
  have he := (mem_orb_iff_sameCycle.1 hm).eq_of_right h₀
  exact ha (by simpa [he] using h₀)

private def Cross {m : ℕ} (S : Finset (Fin m)) (x y : Fin m) : Prop :=
  (∃ z ∈ S, inArc z x y) ∧ ∃ z ∈ S, ¬ inArc z x y

private theorem Framed.cross_gap {n : ℕ} {q : List ℕ} (h : Framed n q) {x y : Fin (n + 2)}
    (hne : x ≠ y) (hprev : h.cyc y = x)
    (hgap : ∀ z ∈ orb h.cyc x, ¬ inArc z x y) :
    ∃ z, Cross (orb h.cyc z) x y ∧ Disjoint (orb h.cyc z) (orb h.cyc x) := by
  obtain ⟨z, hz, hz'⟩ := h.exists_cross hne hprev
  have hzmem : h.cyc z ∈ orb h.cyc z := mem_orb.2 ⟨1, by simp⟩
  have hC : Cross (orb h.cyc z) x y := ⟨⟨z, mem_orb_self _ _, hz⟩, _, hzmem, hz'⟩
  refine ⟨z, hC, disjoint_orbs ?_⟩
  intro hmem
  exact hgap z (mem_orb_iff_sameCycle.2 (mem_orb_iff_sameCycle.1 hmem).symm) hz

end SimpleCycles

private def MoveGain {m : ℕ} (σ : Perm (Fin m)) (cost : ℕ) (gain : ℚ) : Prop :=
  ∃ moves : List (Fin m × Fin m × Fin m), moves.length = cost ∧ ValidMoves moves ∧
    (∀ t ∈ moves, t.1.val ≠ 0) ∧ Dq (applyMoves σ moves) = Dq σ - gain

private theorem exists_config_moves_to_gain {m cost : ℕ} {σ : Perm (Fin m)} {gain : ℚ}
    {P : Perm (Fin m) → Prop}
    (h : ∃ moves : List (Fin m × Fin m × Fin m), moves.length = cost ∧ ValidMoves moves ∧
      (∀ t ∈ moves, t.1.val ≠ 0) ∧ Dq (applyMoves σ moves) = Dq σ - gain ∧
      P (applyMoves σ moves)) : MoveGain σ cost gain := by
  obtain ⟨moves, hlen, hv, hz, hd, -⟩ := h
  exact ⟨moves, hlen, hv, hz, hd⟩

private theorem ranked_nodup {m k : ℕ} {cs : List (List (Fin m))} (hnd : cs.flatten.Nodup)
    (rk : Fin m → Fin k)
    (heq : ∀ x ∈ cs.flatten, ∀ y ∈ cs.flatten, rk x = rk y ↔ x = y) :
    (cs.flatten.map (fun x => (rk x).val)).Nodup := by
  rw [List.nodup_map_iff_inj_on hnd]
  intro x hx y hy h
  exact (heq x hx y hy).1 (Fin.ext h)

section RankGeometry

variable {m k : ℕ} {S : List (Fin m)} {rk : Fin m → Fin k}

private theorem inArcB_rank
    (hlt : ∀ x ∈ S, ∀ y ∈ S, rk x < rk y ↔ x < y) {p x y : Fin m}
    (hp : p ∈ S) (hx : x ∈ S) (hy : y ∈ S) :
    inArcB (rk p).val (rk x).val (rk y).val = inArcB p.val x.val y.val := by
  unfold inArcB
  simp only [← Fin.lt_def, hlt _ hx _ hy, hlt _ hx _ hp, hlt _ hp _ hy]

private theorem outArcB_rank
    (hlt : ∀ x ∈ S, ∀ y ∈ S, rk x < rk y ↔ x < y)
    (heq : ∀ x ∈ S, ∀ y ∈ S, rk x = rk y ↔ x = y) {p x y : Fin m}
    (hp : p ∈ S) (hx : x ∈ S) (hy : y ∈ S) :
    outArcB (rk p).val (rk x).val (rk y).val = outArcB p.val x.val y.val := by
  unfold outArcB
  rw [inArcB_rank hlt hp hx hy]
  have eqb (u v : Fin m) (hu : u ∈ S) (hv : v ∈ S) :
      ((rk u).val != (rk v).val) = (u.val != v.val) := by
    by_cases h : u = v
    · subst v
      simp
    · have hr : rk u ≠ rk v := fun eh => h ((heq u hu v hv).1 eh)
      have hn : (rk u).val ≠ (rk v).val := fun e => hr (Fin.ext e)
      have hn' : u.val ≠ v.val := fun e => h (Fin.ext e)
      simp [bne, hn, hn']
  rw [eqb p x hp hx, eqb p y hp hy]

private theorem crossesB_rank
    (hlt : ∀ x ∈ S, ∀ y ∈ S, rk x < rk y ↔ x < y)
    (heq : ∀ x ∈ S, ∀ y ∈ S, rk x = rk y ↔ x = y) {X : List (Fin m)} {x y : Fin m}
    (hX : ∀ p ∈ X, p ∈ S) (hx : x ∈ S) (hy : y ∈ S) :
    crossesB (X.map fun p => (rk p).val) (rk x).val (rk y).val =
      crossesB (X.map Fin.val) x.val y.val := by
  unfold crossesB
  simp only [List.any_map]
  congr 1
  · apply Bool.eq_iff_iff.2
    simp only [List.any_eq_true]
    exact exists_congr fun p => and_congr_right fun hp => by simp only [Function.comp_apply,
      inArcB_rank hlt (hX _ hp) hx hy]
  · apply Bool.eq_iff_iff.2
    simp only [List.any_eq_true]
    exact exists_congr fun p => and_congr_right fun hp => by simp only [Function.comp_apply,
      outArcB_rank hlt heq (hX _ hp) hx hy]

private theorem gapIdx3_rank
    (hlt : ∀ x ∈ S, ∀ y ∈ S, rk x < rk y ↔ x < y) {p x y z : Fin m}
    (hp : p ∈ S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    gapIdx3 (rk p).val (rk x).val (rk y).val (rk z).val = gapIdx3 p.val x.val y.val z.val := by
  simp only [gapIdx3, inArcB_rank hlt hp hx hy, inArcB_rank hlt hp hy hz]

private theorem thirdGapCrossed_rank
    (hlt : ∀ x ∈ S, ∀ y ∈ S, rk x < rk y ↔ x < y)
    (heq : ∀ x ∈ S, ∀ y ∈ S, rk x = rk y ↔ x = y) {A Z : List (Fin m)} {x y z : Fin m}
    (hA : ∀ p ∈ A, p ∈ S) (hZ : ∀ p ∈ Z, p ∈ S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    thirdGapCrossed (A.map fun p => (rk p).val) (rk x).val (rk y).val (rk z).val
        (Z.map fun p => (rk p).val) =
      thirdGapCrossed (A.map Fin.val) x.val y.val z.val (Z.map Fin.val) := by
  unfold thirdGapCrossed
  have hAll (u v : Fin m) (hu : u ∈ S) (hv : v ∈ S) :
      (A.map fun p => (rk p).val).all (fun p => !inArcB p (rk u).val (rk v).val) =
        (A.map Fin.val).all (fun p => !inArcB p u.val v.val) := by
    apply Bool.eq_iff_iff.2
    simp only [List.all_map, List.all_eq_true]
    exact forall_congr' fun p => imp_congr_right fun hp => by simp only [Function.comp_apply,
      inArcB_rank hlt (hA _ hp) hu hv]
  rw [hAll _ _ hx hy, hAll _ _ hy hz, hAll _ _ hz hx,
    crossesB_rank hlt heq hZ hx hy, crossesB_rank hlt heq hZ hy hz,
    crossesB_rank hlt heq hZ hz hx]

end RankGeometry

private theorem liftForwardTriple {m : ℕ} {σ : Perm (Fin m)} {c1 c2 c3 : Fin m}
    (ho0 : c1 < c2) (ho1 : c2 < c3)
    (hs0 : σ c1 = c2) (hs1 : σ c2 = c3) (hs2 : σ c3 = c1)
    (hnd : ([[c1, c2, c3]] : List (List (Fin m))).flatten.Nodup)
    (h₀ : ∀ i ∈ ([[c1, c2, c3]] : List (List (Fin m))).flatten, i.val ≠ 0)
    : MoveGain σ 1 2 := by
  refine exists_config_moves_to_gain (P := fun τ => (∃ i ∉ ([[c1, c2, c3]] : List (List (Fin
    m))).flatten, Even #(orb σ i)) → HasEvenCycle τ) ?_
  refine exists_config_moves (k := 3) (tbl := tableForwardTriple) (cs := [[c1, c2, c3]]) rfl (by
    decide) hnd h₀ ?_ ?_
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst c
    exact cycleWord_triple (by assumption) (by assumption) (by assumption)
  · intro rk hlt heq
    have hmc1 : c1 ∈ ([[c1, c2, c3]] : List (List (Fin m))).flatten := by simp
    have hbc1 := (rk c1).isLt
    have hmc2 : c2 ∈ ([[c1, c2, c3]] : List (List (Fin m))).flatten := by simp
    have hbc2 := (rk c2).isLt
    have hmc3 : c3 ∈ ([[c1, c2, c3]] : List (List (Fin m))).flatten := by simp
    have hbc3 := (rk c3).isLt
    have hl0 : (rk c1).val < (rk c2).val := (hlt c1 hmc1 c2 hmc2).2 ho0
    have hl1 : (rk c2).val < (rk c3).val := (hlt c2 hmc2 c3 hmc3).2 ho1
    simp only [List.map_cons, List.map_nil]
    rw [show (rk c1).val = 0 by omega, show (rk c2).val = 1 by omega, show (rk c3).val = 2 by omega]
    exact checkedForwardTriple

private theorem liftTwoReverseTriples {m : ℕ} {σ : Perm (Fin m)} {c1 c2 c3 d1 d2 d3 : Fin m}
    (ho0 : c1 < c2) (ho1 : c2 < c3) (ho2 : d1 < d2) (ho3 : d2 < d3)
    (hs0 : σ c3 = c2) (hs1 : σ c2 = c1) (hs2 : σ c1 = c3) (hs3 : σ d3 = d2) (hs4 : σ d2 = d1)
      (hs5 : σ d1 = d3)
    (hnd : ([[c3, c2, c1], [d3, d2, d1]] : List (List (Fin m))).flatten.Nodup)
    (h₀ : ∀ i ∈ ([[c3, c2, c1], [d3, d2, d1]] : List (List (Fin m))).flatten, i.val ≠ 0)
    (hside : (crossesB [d1.val, d2.val, d3.val] c1.val c2.val && crossesB [d1.val, d2.val,
      d3.val] c2.val c3.val && crossesB [d1.val, d2.val, d3.val] c3.val c1.val) = true)
    : MoveGain σ 3 4 := by
  refine exists_config_moves_to_gain (P := fun τ => (∃ i ∉ ([[c3, c2, c1], [d3, d2, d1]] : List
    (List (Fin m))).flatten, Even #(orb σ i)) → HasEvenCycle τ) ?_
  refine exists_config_moves (k := 6) (tbl := tableTwoReverseTriples) (cs := [[c3, c2, c1], [d3,
    d2, d1]]) rfl (by decide) hnd h₀ ?_ ?_
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact cycleWord_triple (by assumption) (by assumption) (by assumption)
    · exact cycleWord_triple (by assumption) (by assumption) (by assumption)
  · intro rk hlt heq
    have hmc1 : c1 ∈ ([[c3, c2, c1], [d3, d2, d1]] : List (List (Fin m))).flatten := by simp
    have hbc1 := (rk c1).isLt
    have hmc2 : c2 ∈ ([[c3, c2, c1], [d3, d2, d1]] : List (List (Fin m))).flatten := by simp
    have hbc2 := (rk c2).isLt
    have hmc3 : c3 ∈ ([[c3, c2, c1], [d3, d2, d1]] : List (List (Fin m))).flatten := by simp
    have hbc3 := (rk c3).isLt
    have hmd1 : d1 ∈ ([[c3, c2, c1], [d3, d2, d1]] : List (List (Fin m))).flatten := by simp
    have hbd1 := (rk d1).isLt
    have hmd2 : d2 ∈ ([[c3, c2, c1], [d3, d2, d1]] : List (List (Fin m))).flatten := by simp
    have hbd2 := (rk d2).isLt
    have hmd3 : d3 ∈ ([[c3, c2, c1], [d3, d2, d1]] : List (List (Fin m))).flatten := by simp
    have hbd3 := (rk d3).isLt
    have hl0 : (rk c1).val < (rk c2).val := (hlt c1 hmc1 c2 hmc2).2 ho0
    have hl1 : (rk c2).val < (rk c3).val := (hlt c2 hmc2 c3 hmc3).2 ho1
    have hl2 : (rk d1).val < (rk d2).val := (hlt d1 hmd1 d2 hmd2).2 ho2
    have hl3 : (rk d2).val < (rk d3).val := (hlt d2 hmd2 d3 hmd3).2 ho3
    simp only [List.map_cons, List.map_nil]
    have hn := ranked_nodup (cs := [[c3, c2, c1], [d3, d2, d1]]) hnd rk heq
    simp only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at hn
    have ht : (crossesB [(rk d1).val, (rk d2).val, (rk d3).val] (rk c1).val (rk c2).val &&
      crossesB [(rk d1).val, (rk d2).val, (rk d3).val] (rk c2).val (rk c3).val && crossesB [(rk
      d1).val, (rk d2).val, (rk d3).val] (rk c3).val (rk c1).val) = true := by
      have hside0 := crossesB_rank hlt heq (X := [d1, d2, d3]) (x := c1) (y := c2) (by simp) hmc1
        hmc2
      simp only [List.map_cons, List.map_nil] at hside0
      rw [hside0]
      have hside1 := crossesB_rank hlt heq (X := [d1, d2, d3]) (x := c2) (y := c3) (by simp) hmc2
        hmc3
      simp only [List.map_cons, List.map_nil] at hside1
      rw [hside1]
      have hside2 := crossesB_rank hlt heq (X := [d1, d2, d3]) (x := c3) (y := c1) (by simp) hmc3
        hmc1
      simp only [List.map_cons, List.map_nil] at hside2
      rw [hside2]
      exact hside
    apply checkedTwoReverseTriples
    all_goals first | assumption | trivial | grind

private theorem liftThreeReverseTriples {m : ℕ} {σ : Perm (Fin m)} {c1 c2 c3 d1 d2 d3 e1 e2 e3 :
    Fin m}
    (ho0 : c1 < c2) (ho1 : c2 < c3) (ho2 : d1 < d2) (ho3 : d2 < d3) (ho4 : e1 < e2) (ho5 : e2 <
      e3) (ho6 : d1 < e1)
    (hs0 : σ c3 = c2) (hs1 : σ c2 = c1) (hs2 : σ c1 = c3) (hs3 : σ d3 = d2) (hs4 : σ d2 = d1)
      (hs5 : σ d1 = d3) (hs6 : σ e3 = e2) (hs7 : σ e2 = e1) (hs8 : σ e1 = e3)
    (hnd : ([[c3, c2, c1], [d3, d2, d1], [e3, e2, e1]] : List (List (Fin m))).flatten.Nodup)
    (h₀ : ∀ i ∈ ([[c3, c2, c1], [d3, d2, d1], [e3, e2, e1]] : List (List (Fin m))).flatten,
      i.val ≠ 0)
    (hside : ((crossesB [d1.val, d2.val, d3.val] c1.val c2.val || crossesB [e1.val, e2.val,
      e3.val] c1.val c2.val) && (crossesB [d1.val, d2.val, d3.val] c2.val c3.val ||
      crossesB [e1.val, e2.val, e3.val] c2.val c3.val) && (crossesB [d1.val, d2.val, d3.val]
      c3.val c1.val || crossesB [e1.val, e2.val, e3.val] c3.val c1.val)) = true)
    : MoveGain σ 3 4 := by
  refine exists_config_moves_to_gain (P := fun τ => (∃ i ∉ ([[c3, c2, c1], [d3, d2, d1], [e3, e2,
    e1]] : List (List (Fin m))).flatten, Even #(orb σ i)) → HasEvenCycle τ) ?_
  refine exists_config_moves (k := 9) (tbl := tableThreeReverseTriples) (cs := [[c3, c2,
    c1], [d3, d2, d1], [e3, e2, e1]]) rfl (by decide) hnd h₀ ?_ ?_
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact cycleWord_triple (by assumption) (by assumption) (by assumption)
    · exact cycleWord_triple (by assumption) (by assumption) (by assumption)
    · exact cycleWord_triple (by assumption) (by assumption) (by assumption)
  · intro rk hlt heq
    have hmc1 : c1 ∈ ([[c3, c2, c1], [d3, d2, d1], [e3, e2, e1]] : List (List (Fin m))).flatten
      := by
      simp
    have hbc1 := (rk c1).isLt
    have hmc2 : c2 ∈ ([[c3, c2, c1], [d3, d2, d1], [e3, e2, e1]] : List (List (Fin m))).flatten
      := by
      simp
    have hbc2 := (rk c2).isLt
    have hmc3 : c3 ∈ ([[c3, c2, c1], [d3, d2, d1], [e3, e2, e1]] : List (List (Fin m))).flatten
      := by
      simp
    have hbc3 := (rk c3).isLt
    have hmd1 : d1 ∈ ([[c3, c2, c1], [d3, d2, d1], [e3, e2, e1]] : List (List (Fin m))).flatten
      := by
      simp
    have hbd1 := (rk d1).isLt
    have hmd2 : d2 ∈ ([[c3, c2, c1], [d3, d2, d1], [e3, e2, e1]] : List (List (Fin m))).flatten
      := by
      simp
    have hbd2 := (rk d2).isLt
    have hmd3 : d3 ∈ ([[c3, c2, c1], [d3, d2, d1], [e3, e2, e1]] : List (List (Fin m))).flatten
      := by
      simp
    have hbd3 := (rk d3).isLt
    have hme1 : e1 ∈ ([[c3, c2, c1], [d3, d2, d1], [e3, e2, e1]] : List (List (Fin m))).flatten
      := by
      simp
    have hbe1 := (rk e1).isLt
    have hme2 : e2 ∈ ([[c3, c2, c1], [d3, d2, d1], [e3, e2, e1]] : List (List (Fin m))).flatten
      := by
      simp
    have hbe2 := (rk e2).isLt
    have hme3 : e3 ∈ ([[c3, c2, c1], [d3, d2, d1], [e3, e2, e1]] : List (List (Fin m))).flatten
      := by
      simp
    have hbe3 := (rk e3).isLt
    have hl0 : (rk c1).val < (rk c2).val := (hlt c1 hmc1 c2 hmc2).2 ho0
    have hl1 : (rk c2).val < (rk c3).val := (hlt c2 hmc2 c3 hmc3).2 ho1
    have hl2 : (rk d1).val < (rk d2).val := (hlt d1 hmd1 d2 hmd2).2 ho2
    have hl3 : (rk d2).val < (rk d3).val := (hlt d2 hmd2 d3 hmd3).2 ho3
    have hl4 : (rk e1).val < (rk e2).val := (hlt e1 hme1 e2 hme2).2 ho4
    have hl5 : (rk e2).val < (rk e3).val := (hlt e2 hme2 e3 hme3).2 ho5
    have hl6 : (rk d1).val < (rk e1).val := (hlt d1 hmd1 e1 hme1).2 ho6
    simp only [List.map_cons, List.map_nil]
    have hn := ranked_nodup (cs := [[c3, c2, c1], [d3, d2, d1], [e3, e2, e1]]) hnd rk heq
    simp only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at hn
    have ht : ((crossesB [(rk d1).val, (rk d2).val, (rk d3).val] (rk c1).val (rk c2).val ||
      crossesB [(rk e1).val, (rk e2).val, (rk e3).val] (rk c1).val (rk c2).val) && (crossesB [(rk
      d1).val, (rk d2).val, (rk d3).val] (rk c2).val (rk c3).val || crossesB [(rk e1).val, (rk
      e2).val, (rk e3).val] (rk c2).val (rk c3).val) && (crossesB [(rk d1).val, (rk d2).val, (rk
      d3).val] (rk c3).val (rk c1).val || crossesB [(rk e1).val, (rk e2).val, (rk e3).val] (rk
      c3).val (rk c1).val)) = true := by
      have hside0 := crossesB_rank hlt heq (X := [d1, d2, d3]) (x := c1) (y := c2) (by simp) hmc1
        hmc2
      simp only [List.map_cons, List.map_nil] at hside0
      rw [hside0]
      have hside1 := crossesB_rank hlt heq (X := [e1, e2, e3]) (x := c1) (y := c2) (by simp) hmc1
        hmc2
      simp only [List.map_cons, List.map_nil] at hside1
      rw [hside1]
      have hside2 := crossesB_rank hlt heq (X := [d1, d2, d3]) (x := c2) (y := c3) (by simp) hmc2
        hmc3
      simp only [List.map_cons, List.map_nil] at hside2
      rw [hside2]
      have hside3 := crossesB_rank hlt heq (X := [e1, e2, e3]) (x := c2) (y := c3) (by simp) hmc2
        hmc3
      simp only [List.map_cons, List.map_nil] at hside3
      rw [hside3]
      have hside4 := crossesB_rank hlt heq (X := [d1, d2, d3]) (x := c3) (y := c1) (by simp) hmc3
        hmc1
      simp only [List.map_cons, List.map_nil] at hside4
      rw [hside4]
      have hside5 := crossesB_rank hlt heq (X := [e1, e2, e3]) (x := c3) (y := c1) (by simp) hmc3
        hmc1
      simp only [List.map_cons, List.map_nil] at hside5
      rw [hside5]
      exact hside
    apply checkedThreeReverseTriples
    all_goals first | assumption | trivial | grind

private theorem liftCrossedPairs {m : ℕ} {σ : Perm (Fin m)} {a1 a2 b1 b2 : Fin m}
    (ho0 : a1 < a2) (ho1 : b1 < b2)
    (hs0 : σ a1 = a2) (hs1 : σ a2 = a1) (hs2 : σ b1 = b2) (hs3 : σ b2 = b1)
    (hnd : ([[a1, a2], [b1, b2]] : List (List (Fin m))).flatten.Nodup)
    (h₀ : ∀ i ∈ ([[a1, a2], [b1, b2]] : List (List (Fin m))).flatten, i.val ≠ 0)
    (hside : crossesB [b1.val, b2.val] a1.val a2.val = true)
    : MoveGain σ 2 4 := by
  refine exists_config_moves_to_gain (P := fun τ => (∃ i ∉ ([[a1, a2], [b1, b2]] : List (List
    (Fin m))).flatten, Even #(orb σ i)) → HasEvenCycle τ) ?_
  refine exists_config_moves (k := 4) (tbl := tableCrossedPairs) (cs := [[a1, a2], [b1, b2]]) rfl
    (by decide) hnd h₀ ?_ ?_
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact cycleWord_pair (by assumption) (by assumption)
    · exact cycleWord_pair (by assumption) (by assumption)
  · intro rk hlt heq
    have hma1 : a1 ∈ ([[a1, a2], [b1, b2]] : List (List (Fin m))).flatten := by simp
    have hba1 := (rk a1).isLt
    have hma2 : a2 ∈ ([[a1, a2], [b1, b2]] : List (List (Fin m))).flatten := by simp
    have hba2 := (rk a2).isLt
    have hmb1 : b1 ∈ ([[a1, a2], [b1, b2]] : List (List (Fin m))).flatten := by simp
    have hbb1 := (rk b1).isLt
    have hmb2 : b2 ∈ ([[a1, a2], [b1, b2]] : List (List (Fin m))).flatten := by simp
    have hbb2 := (rk b2).isLt
    have hl0 : (rk a1).val < (rk a2).val := (hlt a1 hma1 a2 hma2).2 ho0
    have hl1 : (rk b1).val < (rk b2).val := (hlt b1 hmb1 b2 hmb2).2 ho1
    simp only [List.map_cons, List.map_nil]
    have hn := ranked_nodup (cs := [[a1, a2], [b1, b2]]) hnd rk heq
    simp only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at hn
    have ht : crossesB [(rk b1).val, (rk b2).val] (rk a1).val (rk a2).val = true := by
      have hside0 := crossesB_rank hlt heq (X := [b1, b2]) (x := a1) (y := a2) (by simp) hma1 hma2
      simp only [List.map_cons, List.map_nil] at hside0
      rw [hside0]
      exact hside
    apply checkedCrossedPairs
    all_goals first | assumption | trivial | grind

private theorem liftPairAndTwoReverseTriples {m : ℕ} {σ : Perm (Fin m)} {a1 a2 x1 x2 x3 z1 z2
    z3 : Fin m}
    (ho0 : a1 < a2) (ho1 : x1 < x2) (ho2 : x2 < x3) (ho3 : z1 < z2) (ho4 : z2 < z3)
    (hs0 : σ a1 = a2) (hs1 : σ a2 = a1) (hs2 : σ x3 = x2) (hs3 : σ x2 = x1) (hs4 : σ x1 = x3)
      (hs5 : σ z3 = z2) (hs6 : σ z2 = z1) (hs7 : σ z1 = z3)
    (hnd : ([[a1, a2], [x3, x2, x1], [z3, z2, z1]] : List (List (Fin m))).flatten.Nodup)
    (h₀ : ∀ i ∈ ([[a1, a2], [x3, x2, x1], [z3, z2, z1]] : List (List (Fin m))).flatten, i.val ≠ 0)
    (hside : (gapIdx3 a1.val x1.val x2.val x3.val != gapIdx3 a2.val x1.val x2.val x3.val &&
      thirdGapCrossed [a1.val, a2.val] x1.val x2.val x3.val [z1.val, z2.val, z3.val]) = true)
    : ∃ moves : List (Fin m × Fin m × Fin m), moves.length = 3 ∧ ValidMoves moves ∧
      (∀ t ∈ moves, t.1.val ≠ 0) ∧ Dq (applyMoves σ moves) = Dq σ - 4 ∧
      ((∃ i ∉ ([[a1, a2], [x3, x2, x1], [z3, z2, z1]] : List (List (Fin m))).flatten, Even #(orb
        σ i)) → HasEvenCycle (applyMoves σ moves)) := by
  refine exists_config_moves (k := 8) (tbl := tablePairAndTwoReverseTriples) (cs := [[a1,
    a2], [x3, x2, x1], [z3, z2, z1]]) rfl (by decide) hnd h₀ ?_ ?_
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact cycleWord_pair (by assumption) (by assumption)
    · exact cycleWord_triple (by assumption) (by assumption) (by assumption)
    · exact cycleWord_triple (by assumption) (by assumption) (by assumption)
  · intro rk hlt heq
    have hma1 : a1 ∈ ([[a1, a2], [x3, x2, x1], [z3, z2, z1]] : List (List (Fin m))).flatten := by
      simp
    have hba1 := (rk a1).isLt
    have hma2 : a2 ∈ ([[a1, a2], [x3, x2, x1], [z3, z2, z1]] : List (List (Fin m))).flatten := by
      simp
    have hba2 := (rk a2).isLt
    have hmx1 : x1 ∈ ([[a1, a2], [x3, x2, x1], [z3, z2, z1]] : List (List (Fin m))).flatten := by
      simp
    have hbx1 := (rk x1).isLt
    have hmx2 : x2 ∈ ([[a1, a2], [x3, x2, x1], [z3, z2, z1]] : List (List (Fin m))).flatten := by
      simp
    have hbx2 := (rk x2).isLt
    have hmx3 : x3 ∈ ([[a1, a2], [x3, x2, x1], [z3, z2, z1]] : List (List (Fin m))).flatten := by
      simp
    have hbx3 := (rk x3).isLt
    have hmz1 : z1 ∈ ([[a1, a2], [x3, x2, x1], [z3, z2, z1]] : List (List (Fin m))).flatten := by
      simp
    have hbz1 := (rk z1).isLt
    have hmz2 : z2 ∈ ([[a1, a2], [x3, x2, x1], [z3, z2, z1]] : List (List (Fin m))).flatten := by
      simp
    have hbz2 := (rk z2).isLt
    have hmz3 : z3 ∈ ([[a1, a2], [x3, x2, x1], [z3, z2, z1]] : List (List (Fin m))).flatten := by
      simp
    have hbz3 := (rk z3).isLt
    have hl0 : (rk a1).val < (rk a2).val := (hlt a1 hma1 a2 hma2).2 ho0
    have hl1 : (rk x1).val < (rk x2).val := (hlt x1 hmx1 x2 hmx2).2 ho1
    have hl2 : (rk x2).val < (rk x3).val := (hlt x2 hmx2 x3 hmx3).2 ho2
    have hl3 : (rk z1).val < (rk z2).val := (hlt z1 hmz1 z2 hmz2).2 ho3
    have hl4 : (rk z2).val < (rk z3).val := (hlt z2 hmz2 z3 hmz3).2 ho4
    simp only [List.map_cons, List.map_nil]
    have hn := ranked_nodup (cs := [[a1, a2], [x3, x2, x1], [z3, z2, z1]]) hnd rk heq
    simp only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at hn
    have ht : (gapIdx3 (rk a1).val (rk x1).val (rk x2).val (rk x3).val != gapIdx3 (rk a2).val (rk
      x1).val (rk x2).val (rk x3).val && thirdGapCrossed [(rk a1).val, (rk a2).val] (rk x1).val
      (rk x2).val (rk x3).val [(rk z1).val, (rk z2).val, (rk z3).val]) = true := by
      rw [gapIdx3_rank hlt hma1 hmx1 hmx2 hmx3]
      rw [gapIdx3_rank hlt hma2 hmx1 hmx2 hmx3]
      have hside2 := thirdGapCrossed_rank hlt heq (A := [a1, a2]) (Z := [z1, z2, z3]) (by simp)
        (by simp) hmx1 hmx2 hmx3
      simp only [List.map_cons, List.map_nil] at hside2
      rw [hside2]
      exact hside
    apply checkedPairAndTwoReverseTriples
    all_goals first | assumption | trivial | grind

private theorem liftTwoPairsAndReverseTriple {m : ℕ} {σ : Perm (Fin m)} {a1 a2 b1 b2 x1 x2 x3 :
    Fin m}
    (ho0 : a1 < a2) (ho1 : b1 < b2) (ho2 : x1 < x2) (ho3 : x2 < x3)
    (hs0 : σ a1 = a2) (hs1 : σ a2 = a1) (hs2 : σ b1 = b2) (hs3 : σ b2 = b1) (hs4 : σ x3 = x2)
      (hs5 : σ x2 = x1) (hs6 : σ x1 = x3)
    (hnd : ([[a1, a2], [b1, b2], [x3, x2, x1]] : List (List (Fin m))).flatten.Nodup)
    (h₀ : ∀ i ∈ ([[a1, a2], [b1, b2], [x3, x2, x1]] : List (List (Fin m))).flatten, i.val ≠ 0)
    (hside : (!crossesB [b1.val, b2.val] a1.val a2.val && gapIdx3 a1.val x1.val x2.val x3.val !=
      gapIdx3 a2.val x1.val x2.val x3.val && thirdGapCrossed [a1.val, a2.val] x1.val x2.val
      x3.val [b1.val, b2.val]) = true)
    : MoveGain σ 2 4 := by
  refine exists_config_moves_to_gain (P := fun τ => (∃ i ∉ ([[a1, a2], [b1, b2], [x3, x2, x1]] :
    List (List (Fin m))).flatten, Even #(orb σ i)) → HasEvenCycle τ) ?_
  refine exists_config_moves (k := 7) (tbl := tableTwoPairsAndReverseTriple) (cs := [[a1,
    a2], [b1, b2], [x3, x2, x1]]) rfl (by decide) hnd h₀ ?_ ?_
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact cycleWord_pair (by assumption) (by assumption)
    · exact cycleWord_pair (by assumption) (by assumption)
    · exact cycleWord_triple (by assumption) (by assumption) (by assumption)
  · intro rk hlt heq
    have hma1 : a1 ∈ ([[a1, a2], [b1, b2], [x3, x2, x1]] : List (List (Fin m))).flatten := by simp
    have hba1 := (rk a1).isLt
    have hma2 : a2 ∈ ([[a1, a2], [b1, b2], [x3, x2, x1]] : List (List (Fin m))).flatten := by simp
    have hba2 := (rk a2).isLt
    have hmb1 : b1 ∈ ([[a1, a2], [b1, b2], [x3, x2, x1]] : List (List (Fin m))).flatten := by simp
    have hbb1 := (rk b1).isLt
    have hmb2 : b2 ∈ ([[a1, a2], [b1, b2], [x3, x2, x1]] : List (List (Fin m))).flatten := by simp
    have hbb2 := (rk b2).isLt
    have hmx1 : x1 ∈ ([[a1, a2], [b1, b2], [x3, x2, x1]] : List (List (Fin m))).flatten := by simp
    have hbx1 := (rk x1).isLt
    have hmx2 : x2 ∈ ([[a1, a2], [b1, b2], [x3, x2, x1]] : List (List (Fin m))).flatten := by simp
    have hbx2 := (rk x2).isLt
    have hmx3 : x3 ∈ ([[a1, a2], [b1, b2], [x3, x2, x1]] : List (List (Fin m))).flatten := by simp
    have hbx3 := (rk x3).isLt
    have hl0 : (rk a1).val < (rk a2).val := (hlt a1 hma1 a2 hma2).2 ho0
    have hl1 : (rk b1).val < (rk b2).val := (hlt b1 hmb1 b2 hmb2).2 ho1
    have hl2 : (rk x1).val < (rk x2).val := (hlt x1 hmx1 x2 hmx2).2 ho2
    have hl3 : (rk x2).val < (rk x3).val := (hlt x2 hmx2 x3 hmx3).2 ho3
    simp only [List.map_cons, List.map_nil]
    have hn := ranked_nodup (cs := [[a1, a2], [b1, b2], [x3, x2, x1]]) hnd rk heq
    simp only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at hn
    have ht : (!crossesB [(rk b1).val, (rk b2).val] (rk a1).val (rk a2).val && gapIdx3 (rk
      a1).val (rk x1).val (rk x2).val (rk x3).val != gapIdx3 (rk a2).val (rk x1).val (rk x2).val
      (rk x3).val && thirdGapCrossed [(rk a1).val, (rk a2).val] (rk x1).val (rk x2).val (rk
      x3).val [(rk b1).val, (rk b2).val]) = true := by
      have hside0 := crossesB_rank hlt heq (X := [b1, b2]) (x := a1) (y := a2) (by simp) hma1 hma2
      simp only [List.map_cons, List.map_nil] at hside0
      rw [hside0]
      rw [gapIdx3_rank hlt hma1 hmx1 hmx2 hmx3]
      rw [gapIdx3_rank hlt hma2 hmx1 hmx2 hmx3]
      have hside3 := thirdGapCrossed_rank hlt heq (A := [a1, a2]) (Z := [b1, b2]) (by simp) (by
        simp) hmx1 hmx2 hmx3
      simp only [List.map_cons, List.map_nil] at hside3
      rw [hside3]
      exact hside
    apply checkedTwoPairsAndReverseTriple
    all_goals first | assumption | trivial | grind

private theorem liftTwoPairsAndForwardTriple {m : ℕ} {σ : Perm (Fin m)} {c1 c2 c3 a1 a2 b1 b2 :
    Fin m}
    (ho0 : c1 < c2) (ho1 : c2 < c3) (ho2 : a1 < a2) (ho3 : b1 < b2) (ho4 : a1 < b1)
    (hs0 : σ c1 = c2) (hs1 : σ c2 = c3) (hs2 : σ c3 = c1) (hs3 : σ a1 = a2) (hs4 : σ a2 = a1)
      (hs5 : σ b1 = b2) (hs6 : σ b2 = b1)
    (hnd : ([[c1, c2, c3], [a1, a2], [b1, b2]] : List (List (Fin m))).flatten.Nodup)
    (h₀ : ∀ i ∈ ([[c1, c2, c3], [a1, a2], [b1, b2]] : List (List (Fin m))).flatten, i.val ≠ 0)
    : MoveGain σ 2 4 := by
  refine exists_config_moves_to_gain (P := fun τ => (∃ i ∉ ([[c1, c2, c3], [a1, a2], [b1, b2]] :
    List (List (Fin m))).flatten, Even #(orb σ i)) → HasEvenCycle τ) ?_
  refine exists_config_moves (k := 7) (tbl := tableTwoPairsAndForwardTriple) (cs := [[c1, c2,
    c3], [a1, a2], [b1, b2]]) rfl (by decide) hnd h₀ ?_ ?_
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact cycleWord_triple (by assumption) (by assumption) (by assumption)
    · exact cycleWord_pair (by assumption) (by assumption)
    · exact cycleWord_pair (by assumption) (by assumption)
  · intro rk hlt heq
    have hmc1 : c1 ∈ ([[c1, c2, c3], [a1, a2], [b1, b2]] : List (List (Fin m))).flatten := by simp
    have hbc1 := (rk c1).isLt
    have hmc2 : c2 ∈ ([[c1, c2, c3], [a1, a2], [b1, b2]] : List (List (Fin m))).flatten := by simp
    have hbc2 := (rk c2).isLt
    have hmc3 : c3 ∈ ([[c1, c2, c3], [a1, a2], [b1, b2]] : List (List (Fin m))).flatten := by simp
    have hbc3 := (rk c3).isLt
    have hma1 : a1 ∈ ([[c1, c2, c3], [a1, a2], [b1, b2]] : List (List (Fin m))).flatten := by simp
    have hba1 := (rk a1).isLt
    have hma2 : a2 ∈ ([[c1, c2, c3], [a1, a2], [b1, b2]] : List (List (Fin m))).flatten := by simp
    have hba2 := (rk a2).isLt
    have hmb1 : b1 ∈ ([[c1, c2, c3], [a1, a2], [b1, b2]] : List (List (Fin m))).flatten := by simp
    have hbb1 := (rk b1).isLt
    have hmb2 : b2 ∈ ([[c1, c2, c3], [a1, a2], [b1, b2]] : List (List (Fin m))).flatten := by simp
    have hbb2 := (rk b2).isLt
    have hl0 : (rk c1).val < (rk c2).val := (hlt c1 hmc1 c2 hmc2).2 ho0
    have hl1 : (rk c2).val < (rk c3).val := (hlt c2 hmc2 c3 hmc3).2 ho1
    have hl2 : (rk a1).val < (rk a2).val := (hlt a1 hma1 a2 hma2).2 ho2
    have hl3 : (rk b1).val < (rk b2).val := (hlt b1 hmb1 b2 hmb2).2 ho3
    have hl4 : (rk a1).val < (rk b1).val := (hlt a1 hma1 b1 hmb1).2 ho4
    simp only [List.map_cons, List.map_nil]
    have hn := ranked_nodup (cs := [[c1, c2, c3], [a1, a2], [b1, b2]]) hnd rk heq
    simp only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at hn
    apply checkedTwoPairsAndForwardTriple
    all_goals first | assumption | trivial | grind

section LocalProgress

variable {m : ℕ} {σ : Perm (Fin m)}

private structure PairOrbit (σ : Perm (Fin m)) where
  a : Fin m
  b : Fin m
  ascending : a < b
  step_a : σ a = b
  step_b : σ b = a

private def PairOrbit.points (A : PairOrbit σ) : List (Fin m) := [A.a, A.b]

private theorem PairOrbit.orbit (A : PairOrbit σ) : orb σ A.a = A.points.toFinset := by
  simpa [PairOrbit.points] using orb_pair A.step_a A.step_b

private structure TripleOrbit (σ : Perm (Fin m)) where
  a : Fin m
  b : Fin m
  c : Fin m
  ab : a < b
  bc : b < c
  direction : (σ a = b ∧ σ b = c ∧ σ c = a) ∨ (σ c = b ∧ σ b = a ∧ σ a = c)

private def TripleOrbit.points (C : TripleOrbit σ) : List (Fin m) := [C.a, C.b, C.c]

private def TripleOrbit.Forward (C : TripleOrbit σ) : Prop := σ C.a = C.b

private theorem TripleOrbit.forward (C : TripleOrbit σ) (h : C.Forward) :
    σ C.a = C.b ∧ σ C.b = C.c ∧ σ C.c = C.a := by
  rcases C.direction with hd | hd
  · exact hd
  · exact False.elim (C.bc.ne (h.symm.trans hd.2.2))

private theorem TripleOrbit.backward (C : TripleOrbit σ) (h : ¬ C.Forward) :
    σ C.c = C.b ∧ σ C.b = C.a ∧ σ C.a = C.c :=
  C.direction.resolve_left fun hd => h hd.1

private theorem TripleOrbit.orbit (C : TripleOrbit σ) : orb σ C.a = C.points.toFinset := by
  rcases C.direction with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · simpa [TripleOrbit.points] using orb_triple h₁ h₂ h₃
  · rw [orb_triple h₃ h₁ h₂]
    ext x
    simp only [TripleOrbit.points, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_insert, Finset.mem_singleton]
    tauto

private theorem pair_card (A : PairOrbit σ) : #(orb σ A.a) = 2 := by
  rw [A.orbit]
  simp [PairOrbit.points, Finset.card_insert_of_notMem, A.ascending.ne]

private theorem triple_card (C : TripleOrbit σ) : #(orb σ C.a) = 3 := by
  rw [C.orbit]
  simp [TripleOrbit.points, Finset.card_insert_of_notMem, C.ab.ne, C.bc.ne,
    (C.ab.trans C.bc).ne]

private theorem simple_shape (hs : Simple σ) (x : Fin m) :
    σ x = x ∨ (∃ A : PairOrbit σ, A.points.toFinset = orb σ x) ∨
      ∃ C : TripleOrbit σ, C.points.toFinset = orb σ x := by
  rcases orbit_of_simple hs x with h | ⟨a, b, hab, ha, hb, h⟩ | ⟨a, b, c, hab, hbc, hd, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨⟨a, b, hab, ha, hb⟩, by simpa [PairOrbit.points] using h.symm⟩)
  · refine Or.inr (Or.inr ⟨⟨a, b, c, hab, hbc, ?_⟩, by simpa [TripleOrbit.points] using h.symm⟩)
    rcases hd with hd | ⟨ha, hc, hb⟩
    · exact Or.inl hd
    · exact Or.inr ⟨hc, hb, ha⟩

private theorem simple_even_pair (hs : Simple σ) {x : Fin m} (he : Even #(orb σ x)) :
    ∃ A : PairOrbit σ, A.points.toFinset = orb σ x := by
  rcases simple_shape hs x with h | h | ⟨C, h⟩
  · rw [orb_fixed h, Finset.card_singleton] at he
    exact absurd he (by decide)
  · exact h
  · rw [← h, ← C.orbit, triple_card] at he
    exact absurd he (by decide)

private theorem pair_disjoint_triple (A : PairOrbit σ) (C : TripleOrbit σ) :
    Disjoint A.points.toFinset C.points.toFinset := by
  rw [← A.orbit, ← C.orbit]
  apply disjoint_orbs
  intro h
  have hc := congrArg Finset.card (orb_eq_of_mem h)
  rw [pair_card, triple_card] at hc
  omega

private theorem PairOrbit.nodup (A : PairOrbit σ) : A.points.Nodup := by
  simp [PairOrbit.points, A.ascending.ne]

private theorem TripleOrbit.nodup (C : TripleOrbit σ) : C.points.Nodup := by
  simp [TripleOrbit.points, C.ab.ne, C.bc.ne, (C.ab.trans C.bc).ne]

private theorem PairOrbit.val_ne_zero [NeZero m] (A : PairOrbit σ) (h₀ : σ 0 = 0) :
    ∀ i ∈ A.points, i.val ≠ 0 := by
  intro i hi hv
  have hm := List.mem_toFinset.2 hi
  rw [← A.orbit, show i = 0 from Fin.ext hv] at hm
  exact zero_notMem_orb h₀ (A.step_a ▸ A.ascending.ne.symm) hm

private theorem TripleOrbit.val_ne_zero [NeZero m] (C : TripleOrbit σ) (h₀ : σ 0 = 0) :
    ∀ i ∈ C.points, i.val ≠ 0 := by
  intro i hi hv
  have hm := List.mem_toFinset.2 hi
  rw [← C.orbit, show i = 0 from Fin.ext hv] at hm
  have hn : σ C.a ≠ C.a := by
    rcases C.direction with h | h
    · rw [h.1]; exact C.ab.ne.symm
    · rw [h.2.2]; exact (C.ab.trans C.bc).ne.symm
  exact zero_notMem_orb h₀ hn hm

private theorem disjoint_list_of_finset {m : ℕ} {L R : List (Fin m)}
    (h : Disjoint L.toFinset R.toFinset) : L.Disjoint R := by
  simpa only [Finset.disjoint_left, List.mem_toFinset, List.disjoint_left] using h

private theorem config_inputs {m : ℕ} {cs : List (List (Fin m))}
    (hd : ∀ c ∈ cs, c.Nodup) (hsep : cs.Pairwise List.Disjoint)
    (hz : ∀ c ∈ cs, ∀ x ∈ c, x.val ≠ 0) :
    cs.flatten.Nodup ∧ ∀ x ∈ cs.flatten, x.val ≠ 0 := by
  refine ⟨List.nodup_flatten.2 ⟨hd, hsep⟩, ?_⟩
  intro x hx
  obtain ⟨c, hc, hxc⟩ := List.mem_flatten.1 hx
  exact hz c hc x hxc

private theorem inArcB_eq_true {m : ℕ} {p x y : Fin m} :
    inArcB p.val x.val y.val = true ↔ inArc p x y := by
  unfold inArcB inArc
  simp only [Fin.lt_def]
  split_ifs <;> simp

private theorem crossesB_of_cross {m : ℕ} {L : List (Fin m)} {x y : Fin m}
    (hx : x ∉ L) (hy : y ∉ L) (h : Cross L.toFinset x y) :
    crossesB (L.map Fin.val) x.val y.val = true := by
  obtain ⟨⟨p, hp, hp'⟩, q, hq, hq'⟩ := h
  simp only [crossesB, List.any_map, Bool.and_eq_true, List.any_eq_true, Function.comp_apply]
  refine ⟨⟨p, List.mem_toFinset.1 hp, inArcB_eq_true.2 hp'⟩, q, List.mem_toFinset.1 hq, ?_⟩
  have hqx : q.val ≠ x.val := fun e => hx (Fin.ext e ▸ List.mem_toFinset.1 hq)
  have hqy : q.val ≠ y.val := fun e => hy (Fin.ext e ▸ List.mem_toFinset.1 hq)
  simp only [outArcB, Bool.and_eq_true, bne_iff_ne]
  have hf : inArcB q.val x.val y.val = false := Bool.eq_false_iff.2 (fun he => hq'
    (inArcB_eq_true.1 he))
  exact ⟨⟨by rw [hf]; rfl, hqx⟩, hqy⟩

private theorem cross_of_crossesB {m : ℕ} {L : List (Fin m)} {x y : Fin m}
    (h : crossesB (L.map Fin.val) x.val y.val = true) : Cross L.toFinset x y := by
  simp only [crossesB, List.any_map, Bool.and_eq_true, List.any_eq_true, Function.comp_apply,
    outArcB] at h
  obtain ⟨⟨p, hp, hp'⟩, q, hq, ⟨hq', _⟩, _⟩ := h
  exact ⟨⟨p, List.mem_toFinset.2 hp, inArcB_eq_true.1 hp'⟩,
    q, List.mem_toFinset.2 hq, fun he => by rw [inArcB_eq_true.2 he] at hq'; contradiction⟩

private theorem Cross.not_fixed {m : ℕ} {σ : Perm (Fin m)} {x y z : Fin m}
    (h : Cross (orb σ z) x y) : σ z ≠ z := by
  intro hz
  rw [orb_fixed hz] at h
  simp only [Cross, Finset.mem_singleton] at h
  obtain ⟨⟨p, rfl, hp⟩, q, rfl, hq⟩ := h
  exact hq hp

private theorem Framed.cross_pair {n : ℕ} {q : List ℕ} (h : Framed n q) (A : PairOrbit h.cyc) :
    ∃ z, Cross (orb h.cyc z) A.a A.b ∧ Disjoint (orb h.cyc z) A.points.toFinset := by
  have hgap : ∀ x ∈ orb h.cyc A.a, ¬ inArc x A.a A.b := by
    rw [A.orbit]
    simp [PairOrbit.points, inArc, A.ascending]
  simpa only [A.orbit] using h.cross_gap A.ascending.ne A.step_b hgap

private theorem Framed.cross_triple {n : ℕ} {q : List ℕ} (h : Framed n q) (C : TripleOrbit h.cyc)
    (hb : ¬ C.Forward) (a b : Fin (n + 2))
    (hg : (a = C.a ∧ b = C.b) ∨ (a = C.b ∧ b = C.c) ∨ (a = C.c ∧ b = C.a)) :
    ∃ z, Cross (orb h.cyc z) a b ∧ Disjoint (orb h.cyc z) C.points.toFinset := by
  have ⟨h₁, h₂, h₃⟩ := C.backward hb
  have hcup : a ∈ C.points.toFinset := by
    rcases hg with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [TripleOrbit.points]
  have ho : orb h.cyc a = C.points.toFinset := by
    rw [← C.orbit] at hcup
    rw [orb_eq_of_mem hcup, C.orbit]
  have hab := C.ab
  have hbc := C.bc
  have hac := hab.trans hbc
  have hgap : ∀ z ∈ orb h.cyc a, ¬ inArc z a b := by
    rw [ho]
    intro z hz
    simp only [TripleOrbit.points, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
      at hz
    rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hz with rfl | rfl | rfl <;> simp [inArc, hab, hbc, hac, not_lt_of_ge hac.le,
        not_lt_of_ge hab.le, not_lt_of_ge hbc.le]
  have hne : a ≠ b := by rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hstep : h.cyc b = a := by rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  simpa only [ho] using h.cross_gap hne hstep hgap

end LocalProgress

section ShapeMoves

variable {m : ℕ} {σ : Perm (Fin m)}

private def TripleOrbit.revPoints (C : TripleOrbit σ) : List (Fin m) := [C.c, C.b, C.a]

private theorem TripleOrbit.revPoints_eq (C : TripleOrbit σ) : C.revPoints = C.points.reverse := rfl

private theorem TripleOrbit.rev_nodup (C : TripleOrbit σ) : C.revPoints.Nodup :=
  by simpa only [C.revPoints_eq, List.nodup_reverse] using C.nodup

private theorem TripleOrbit.rev_ne_zero [NeZero m] (C : TripleOrbit σ) (hz : σ 0 = 0) :
    ∀ x ∈ C.revPoints, x.val ≠ 0 := by
  simpa only [C.revPoints_eq, List.mem_reverse] using C.val_ne_zero hz

private theorem TripleOrbit.rev_toFinset (C : TripleOrbit σ) :
    C.revPoints.toFinset = C.points.toFinset := by simp [C.revPoints_eq]

private theorem two_config_inputs {S T : List (Fin m)}
    (hs : S.Nodup) (ht : T.Nodup) (hd : Disjoint S.toFinset T.toFinset)
    (hS : ∀ x ∈ S, x.val ≠ 0) (hT : ∀ x ∈ T, x.val ≠ 0) :
    [S, T].flatten.Nodup ∧ ∀ x ∈ [S, T].flatten, x.val ≠ 0 := by
  apply config_inputs
  · simp [hs, ht]
  · simp [disjoint_list_of_finset hd]
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> assumption

private theorem three_config_inputs {S T U : List (Fin m)}
    (hs : S.Nodup) (ht : T.Nodup) (hu : U.Nodup)
    (hst : Disjoint S.toFinset T.toFinset) (hsu : Disjoint S.toFinset U.toFinset)
    (htu : Disjoint T.toFinset U.toFinset)
    (hS : ∀ x ∈ S, x.val ≠ 0) (hT : ∀ x ∈ T, x.val ≠ 0) (hU : ∀ x ∈ U, x.val ≠ 0) :
    [S, T, U].flatten.Nodup ∧ ∀ x ∈ [S, T, U].flatten, x.val ≠ 0 := by
  apply config_inputs
  · simp [hs, ht, hu]
  · simp [disjoint_list_of_finset hst, disjoint_list_of_finset hsu, disjoint_list_of_finset htu]
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> assumption

variable [NeZero m]

private theorem triple_forward_gain (hz : σ 0 = 0) (C : TripleOrbit σ) (hf : C.Forward) :
    MoveGain σ 1 2 := by
  obtain ⟨ha, hb, hc⟩ := C.forward hf
  exact liftForwardTriple C.ab C.bc ha hb hc (by exact C.nodup) (by exact C.val_ne_zero hz)

private theorem pair_cross_gain (hz : σ 0 = 0) (A B : PairOrbit σ)
    (hd : Disjoint A.points.toFinset B.points.toFinset)
    (hc : Cross B.points.toFinset A.a A.b) : MoveGain σ 2 4 := by
  have ⟨hn, hnz⟩ := two_config_inputs A.nodup B.nodup hd (A.val_ne_zero hz) (B.val_ne_zero hz)
  have ha : A.a ∉ B.points := fun ha => Finset.disjoint_left.1 hd (by simp [PairOrbit.points])
    (List.mem_toFinset.2 ha)
  have hb : A.b ∉ B.points := fun hb => Finset.disjoint_left.1 hd (by simp [PairOrbit.points])
    (List.mem_toFinset.2 hb)
  exact liftCrossedPairs A.ascending B.ascending A.step_a A.step_b B.step_a B.step_b hn hnz
    (crossesB_of_cross ha hb hc)

private theorem forward_pair_gain (hz : σ 0 = 0) (A B : PairOrbit σ) (C : TripleOrbit σ)
    (hd : Disjoint A.points.toFinset B.points.toFinset) (hf : C.Forward) : MoveGain σ 2 4 := by
  suffices key : ∀ (A B : PairOrbit σ), Disjoint A.points.toFinset B.points.toFinset →
      A.a < B.a → MoveGain σ 2 4 by
    have hne : A.a ≠ B.a := by
      rintro he
      have hm : A.a ∈ A.points.toFinset := by simp [PairOrbit.points]
      exact Finset.disjoint_left.1 hd hm
        (by simp [PairOrbit.points, he])
    rcases lt_or_gt_of_ne hne with h | h
    · exact key A B hd h
    · exact key B A hd.symm h
  intro A B hd hab
  have ⟨hn, hnz⟩ := three_config_inputs C.nodup A.nodup B.nodup (pair_disjoint_triple A C).symm
    (pair_disjoint_triple B C).symm hd (C.val_ne_zero hz) (A.val_ne_zero hz) (B.val_ne_zero hz)
  obtain ⟨h₁, h₂, h₃⟩ := C.forward hf
  exact liftTwoPairsAndForwardTriple C.ab C.bc A.ascending B.ascending hab h₁ h₂ h₃
    A.step_a A.step_b B.step_a B.step_b hn hnz

omit [NeZero m] in
private theorem trio_crossesB (C : TripleOrbit σ) {L : List (Fin m)}
    (hd : Disjoint L.toFinset C.points.toFinset) {x y : Fin m}
    (hx : x ∈ C.points) (hy : y ∈ C.points) (hc : Cross L.toFinset x y) :
    crossesB (L.map Fin.val) x.val y.val = true :=
  crossesB_of_cross (fun h => Finset.disjoint_left.1 hd (List.mem_toFinset.2 h)
    (List.mem_toFinset.2 hx))
    (fun h => Finset.disjoint_left.1 hd (List.mem_toFinset.2 h) (List.mem_toFinset.2 hy)) hc

private theorem two_reverse_gain (hz : σ 0 = 0) (C D : TripleOrbit σ)
    (hbC : ¬ C.Forward) (hbD : ¬ D.Forward) (hCD : Disjoint C.points.toFinset D.points.toFinset)
    (h₁ : Cross D.points.toFinset C.a C.b) (h₂ : Cross D.points.toFinset C.b C.c)
    (h₃ : Cross D.points.toFinset C.c C.a) : MoveGain σ 3 4 := by
  obtain ⟨hn, hnz⟩ := two_config_inputs C.rev_nodup D.rev_nodup
    (by simpa only [C.rev_toFinset, D.rev_toFinset] using hCD)
    (C.rev_ne_zero hz) (D.rev_ne_zero hz)
  obtain ⟨hc₁, hc₂, hc₃⟩ := C.backward hbC
  obtain ⟨hd₁, hd₂, hd₃⟩ := D.backward hbD
  have t₁ := trio_crossesB C hCD.symm (by simp [TripleOrbit.points]) (by
    simp [TripleOrbit.points]) h₁
  have t₂ := trio_crossesB C hCD.symm (by simp [TripleOrbit.points]) (by
    simp [TripleOrbit.points]) h₂
  have t₃ := trio_crossesB C hCD.symm (by simp [TripleOrbit.points]) (by
    simp [TripleOrbit.points]) h₃
  exact liftTwoReverseTriples C.ab C.bc D.ab D.bc hc₁ hc₂ hc₃ hd₁ hd₂ hd₃ hn hnz
    (by simp only [Bool.and_eq_true]; exact ⟨⟨t₁, t₂⟩, t₃⟩)

private theorem three_reverse_gain (hz : σ 0 = 0) (C D E : TripleOrbit σ)
    (hbC : ¬ C.Forward) (hbD : ¬ D.Forward) (hbE : ¬ E.Forward)
    (hCD : Disjoint C.points.toFinset D.points.toFinset)
    (hCE : Disjoint C.points.toFinset E.points.toFinset)
    (hDE : Disjoint D.points.toFinset E.points.toFinset)
    (h₁ : Cross D.points.toFinset C.a C.b ∨ Cross E.points.toFinset C.a C.b)
    (h₂ : Cross D.points.toFinset C.b C.c ∨ Cross E.points.toFinset C.b C.c)
    (h₃ : Cross D.points.toFinset C.c C.a ∨ Cross E.points.toFinset C.c C.a) : MoveGain σ 3 4 := by
  suffices key : ∀ D E : TripleOrbit σ, ¬ D.Forward → ¬ E.Forward →
      Disjoint C.points.toFinset D.points.toFinset → Disjoint C.points.toFinset E.points.toFinset →
      Disjoint D.points.toFinset E.points.toFinset → D.a < E.a →
      (Cross D.points.toFinset C.a C.b ∨ Cross E.points.toFinset C.a C.b) →
      (Cross D.points.toFinset C.b C.c ∨ Cross E.points.toFinset C.b C.c) →
      (Cross D.points.toFinset C.c C.a ∨ Cross E.points.toFinset C.c C.a) → MoveGain σ 3 4 by
    have hne : D.a ≠ E.a := by
      intro he
      have hm : D.a ∈ D.points.toFinset := by simp [TripleOrbit.points]
      exact Finset.disjoint_left.1 hDE hm
        (by simp [TripleOrbit.points, he])
    rcases lt_or_gt_of_ne hne with h | h
    · exact key D E hbD hbE hCD hCE hDE h h₁ h₂ h₃
    · exact key E D hbE hbD hCE hCD hDE.symm h h₁.symm h₂.symm h₃.symm
  intro D E hbD hbE hCD hCE hDE hDE' h₁ h₂ h₃
  obtain ⟨hn, hnz⟩ := three_config_inputs C.rev_nodup D.rev_nodup E.rev_nodup
    (by simpa only [C.rev_toFinset, D.rev_toFinset] using hCD)
    (by simpa only [C.rev_toFinset, E.rev_toFinset] using hCE)
    (by simpa only [D.rev_toFinset, E.rev_toFinset] using hDE)
    (C.rev_ne_zero hz) (D.rev_ne_zero hz) (E.rev_ne_zero hz)
  obtain ⟨hc₁, hc₂, hc₃⟩ := C.backward hbC
  obtain ⟨hd₁, hd₂, hd₃⟩ := D.backward hbD
  obtain ⟨he₁, he₂, he₃⟩ := E.backward hbE
  have t {x y : Fin m} (hx : x ∈ C.points) (hy : y ∈ C.points)
      (hc : Cross D.points.toFinset x y ∨ Cross E.points.toFinset x y) :
      (crossesB (D.points.map Fin.val) x.val y.val || crossesB (E.points.map Fin.val) x.val
        y.val) = true :=
    by
      simp only [Bool.or_eq_true]
      exact hc.imp (trio_crossesB C hCD.symm hx hy) (trio_crossesB C hCE.symm hx hy)
  have t₁ := t (by simp [TripleOrbit.points]) (by simp [TripleOrbit.points]) h₁
  have t₂ := t (by simp [TripleOrbit.points]) (by simp [TripleOrbit.points]) h₂
  have t₃ := t (by simp [TripleOrbit.points]) (by simp [TripleOrbit.points]) h₃
  exact liftThreeReverseTriples C.ab C.bc D.ab D.bc E.ab E.bc hDE' hc₁ hc₂ hc₃ hd₁ hd₂ hd₃ he₁
    he₂ he₃
    hn hnz (by
      simp only [Bool.and_eq_true]
      exact ⟨⟨t₁, t₂⟩, t₃⟩)

end ShapeMoves

private theorem triple_crosses_other {m : ℕ} {σ : Perm (Fin m)} (C : TripleOrbit σ)
    {S : Finset (Fin m)} (hd : Disjoint S C.points.toFinset) (h : Cross S C.a C.b) :
    Cross S C.b C.c ∨ Cross S C.c C.a := by
  obtain ⟨⟨u, hu, hu'⟩, v, hv, hv'⟩ := h
  have hab := C.ab
  have hbc := C.bc
  have hac := hab.trans hbc
  have hnot x (hx : x ∈ C.points) : v ≠ x :=
    fun h => Finset.disjoint_left.1 hd (h ▸ hv) (List.mem_toFinset.2 hx)
  have hva := hnot C.a (by simp [TripleOrbit.points])
  have hvb := hnot C.b (by simp [TripleOrbit.points])
  have hvc := hnot C.c (by simp [TripleOrbit.points])
  have huv : ¬ inArc u C.b C.c := by
    simp only [inArc, hab, hbc, ↓reduceIte] at hu' ⊢
    omega
  have huv' : ¬ inArc u C.c C.a := by
    simp only [inArc, hab, not_lt_of_ge hac.le, ↓reduceIte] at hu' ⊢
    omega
  by_cases h : inArc v C.b C.c
  · exact Or.inl ⟨⟨v, hv, h⟩, u, hu, huv⟩
  · right
    refine ⟨⟨v, hv, ?_⟩, u, hu, huv'⟩
    simp only [inArc, hab, hbc, not_lt_of_ge hac.le, ↓reduceIte] at hv' h ⊢
    omega

private theorem triple_disjoint_of_not_cross {m : ℕ} {σ : Perm (Fin m)} (D E : TripleOrbit σ)
    {x y : Fin m} (hD : ¬ Cross D.points.toFinset x y) (hE : Cross E.points.toFinset x y) :
    Disjoint D.points.toFinset E.points.toFinset := by
  rw [← D.orbit, ← E.orbit]
  apply disjoint_orbs
  intro ht
  apply hD
  rw [← D.orbit, ← orb_eq_of_mem ht, E.orbit]
  exact hE

private theorem odd_simple_progress {n : ℕ} {q : List ℕ} (h : Framed n q) (hs : Simple h.cyc)
    (hen : ¬ HasEvenCycle h.cyc) (hns : h.cyc ≠ 1) :
    MoveGain h.cyc 1 2 ∨ MoveGain h.cyc 3 4 := by
  by_cases hf : ∃ C : TripleOrbit h.cyc, C.Forward
  · obtain ⟨C, hC⟩ := hf
    exact Or.inl (triple_forward_gain h.cyc_apply_zero C hC)
  right
  have hb (C : TripleOrbit h.cyc) : ¬ C.Forward := fun hC => hf ⟨C, hC⟩
  have hn (A : PairOrbit h.cyc) : False := hen ⟨A.a, by rw [pair_card]; decide⟩
  obtain ⟨a, ha⟩ : ∃ a, h.cyc a ≠ a := by
    by_contra hc
    apply hns
    push Not at hc
    exact Equiv.ext hc
  obtain ⟨C, -⟩ := ((simple_shape hs a).resolve_left ha).resolve_left (fun ⟨A, _⟩ => hn A)
  have chooseD (x y : Fin (n + 2))
      (hg : (x = C.a ∧ y = C.b) ∨ (x = C.b ∧ y = C.c) ∨ (x = C.c ∧ y = C.a)) :
      ∃ D : TripleOrbit h.cyc, Cross D.points.toFinset x y ∧
        Disjoint D.points.toFinset C.points.toFinset := by
    obtain ⟨v, hv, hdis⟩ := h.cross_triple C (hb C) x y hg
    obtain ⟨D, hD⟩ := ((simple_shape hs v).resolve_left hv.not_fixed).resolve_left (fun ⟨A, _⟩ =>
      hn A)
    exact ⟨D, hD.symm ▸ hv, hD.symm ▸ hdis⟩
  obtain ⟨D, hAB, hDC⟩ := chooseD C.a C.b (Or.inl ⟨rfl, rfl⟩)
  by_cases hBC : Cross D.points.toFinset C.b C.c
  · by_cases hCA : Cross D.points.toFinset C.c C.a
    · exact two_reverse_gain h.cyc_apply_zero C D (hb C) (hb D) hDC.symm hAB hBC hCA
    · obtain ⟨E, hE, hEC⟩ := chooseD C.c C.a (Or.inr (Or.inr ⟨rfl, rfl⟩))
      exact three_reverse_gain h.cyc_apply_zero C D E (hb C) (hb D) (hb E) hDC.symm hEC.symm
        (triple_disjoint_of_not_cross D E hCA hE) (Or.inl hAB) (Or.inl hBC) (Or.inr hE)
  · have hCA := (triple_crosses_other C hDC hAB).resolve_left hBC
    obtain ⟨E, hE, hEC⟩ := chooseD C.b C.c (Or.inr (Or.inl ⟨rfl, rfl⟩))
    exact three_reverse_gain h.cyc_apply_zero C D E (hb C) (hb D) (hb E) hDC.symm hEC.symm
      (triple_disjoint_of_not_cross D E hBC hE) (Or.inl hAB) (Or.inr hE) (Or.inl hCA)

private theorem pair_gap_index {m : ℕ} {σ : Perm (Fin m)} (A : PairOrbit σ) (C : TripleOrbit σ)
    (hd : Disjoint A.points.toFinset C.points.toFinset) (hc : Cross C.points.toFinset A.a A.b) :
    (gapIdx3 A.a.val C.a.val C.b.val C.c.val !=
      gapIdx3 A.b.val C.a.val C.b.val C.c.val) = true := by
  have hab := C.ab
  have hbc := C.bc
  have hA := A.ascending
  obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := hc
  have hne (p : Fin m) (hp : p ∈ A.points) (q : Fin m) (hq : q ∈ C.points) : p.val ≠ q.val := by
    intro h
    have hm : p ∈ A.points.toFinset := List.mem_toFinset.2 hp
    have hq' : q ∈ C.points.toFinset := List.mem_toFinset.2 hq
    exact Finset.disjoint_left.1 hd hm (Fin.ext h ▸ hq')
  have han1 := hne A.a (by simp [PairOrbit.points]) C.a (by simp [TripleOrbit.points])
  have han2 := hne A.a (by simp [PairOrbit.points]) C.b (by simp [TripleOrbit.points])
  have han3 := hne A.a (by simp [PairOrbit.points]) C.c (by simp [TripleOrbit.points])
  have hbn1 := hne A.b (by simp [PairOrbit.points]) C.a (by simp [TripleOrbit.points])
  have hbn2 := hne A.b (by simp [PairOrbit.points]) C.b (by simp [TripleOrbit.points])
  have hbn3 := hne A.b (by simp [PairOrbit.points]) C.c (by simp [TripleOrbit.points])
  simp only [TripleOrbit.points, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false] at hx hy
  simp only [inArc, hA, ↓reduceIte, Fin.lt_def] at hx' hy' hab hbc hA
  simp only [bne_iff_ne, gapIdx3, inArcB, hab, hbc, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> split_ifs <;> omega

private theorem pair_missing_gap {m : ℕ} {σ : Perm (Fin m)} (A : PairOrbit σ) (C : TripleOrbit σ)
    (hd : Disjoint A.points.toFinset C.points.toFinset)
    (hidx : (gapIdx3 A.a.val C.a.val C.b.val C.c.val !=
      gapIdx3 A.b.val C.a.val C.b.val C.c.val) = true) :
    ∃ x y : Fin m,
      ((x = C.a ∧ y = C.b) ∨ (x = C.b ∧ y = C.c) ∨ (x = C.c ∧ y = C.a)) ∧
      ¬ Cross A.points.toFinset x y ∧
      (∀ Z : List ℕ, crossesB Z x.val y.val = true →
        thirdGapCrossed (A.points.map Fin.val) C.a.val C.b.val C.c.val Z = true) := by
  have ha : C.a.val < C.b.val := C.ab
  have hb : C.b.val < C.c.val := C.bc
  have hc : ¬ C.c.val < C.a.val := by omega
  let g₀ (p : Fin m) := inArcB p.val C.a.val C.b.val
  let g₁ (p : Fin m) := inArcB p.val C.b.val C.c.val
  let g₂ (p : Fin m) := inArcB p.val C.c.val C.a.val
  have partition (p : Fin m) (hp : p ∈ A.points) :
      (g₀ p = true ∧ g₁ p = false ∧ g₂ p = false) ∨
      (g₀ p = false ∧ g₁ p = true ∧ g₂ p = false) ∨
      (g₀ p = false ∧ g₁ p = false ∧ g₂ p = true) := by
    have hneq (x : Fin m) (hx : x ∈ C.points) : p.val ≠ x.val := by
      intro he
      have hp' : p ∈ A.points.toFinset := List.mem_toFinset.2 hp
      have hx' : x ∈ C.points.toFinset := List.mem_toFinset.2 hx
      exact Finset.disjoint_left.1 hd hp' (Fin.ext he ▸ hx')
    have h₀ := hneq C.a (by simp [TripleOrbit.points])
    have h₁ := hneq C.b (by simp [TripleOrbit.points])
    have h₂ := hneq C.c (by simp [TripleOrbit.points])
    simp [g₀, g₁, g₂, inArcB, ha, hb, hc]
    omega
  have missing {x y : Fin m} (ha : inArcB A.a.val x.val y.val = false)
      (hb : inArcB A.b.val x.val y.val = false) : ¬ Cross A.points.toFinset x y := by
    rintro ⟨⟨p, hp, hp'⟩, _⟩
    simp only [PairOrbit.points, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [← inArcB_eq_true] at hp'
    rcases hp with rfl | rfl <;> simp_all
  obtain hA | hA | hA := partition A.a (by simp [PairOrbit.points])
  all_goals obtain hB | hB | hB := partition A.b (by simp [PairOrbit.points])
  all_goals
    obtain ⟨hA₀, hA₁, hA₂⟩ := hA
    obtain ⟨hB₀, hB₁, hB₂⟩ := hB
    dsimp only [g₀, g₁, g₂] at hA₀ hA₁ hA₂ hB₀ hB₁ hB₂
    simp [gapIdx3, hA₀, hA₁, hB₀, hB₁] at hidx
  all_goals first
    | refine ⟨C.a, C.b, Or.inl ⟨rfl, rfl⟩, missing (by assumption) (by assumption), ?_⟩
      intro Z hZ
      simp [thirdGapCrossed, PairOrbit.points, hA₀, hA₁, hA₂, hB₀, hB₁, hB₂, hZ]
    | refine ⟨C.b, C.c, Or.inr (Or.inl ⟨rfl, rfl⟩), missing (by assumption) (by assumption), ?_⟩
      intro Z hZ
      simp [thirdGapCrossed, PairOrbit.points, hA₀, hA₁, hA₂, hB₀, hB₁, hB₂, hZ]
    | refine ⟨C.c, C.a, Or.inr (Or.inr ⟨rfl, rfl⟩), missing (by assumption) (by assumption), ?_⟩
      intro Z hZ
      simp [thirdGapCrossed, PairOrbit.points, hA₀, hA₁, hA₂, hB₀, hB₁, hB₂, hZ]

/-! ### Progress with an even cycle -/

private def EvenProgress {m : ℕ} (σ : Perm (Fin m)) : Prop :=
  MoveGain σ 2 4 ∨ ∃ moves : List (Fin m × Fin m × Fin m), moves.length = 3 ∧ ValidMoves moves ∧
    (∀ t ∈ moves, t.1.val ≠ 0) ∧ Dq (applyMoves σ moves) = Dq σ - 4 ∧
    HasEvenCycle (applyMoves σ moves)

private theorem framed_even_progress {n : ℕ} {q : List ℕ} (h : Framed n q) (hs : Simple h.cyc)
    (he : HasEvenCycle h.cyc) : EvenProgress h.cyc := by
  obtain ⟨a, ha⟩ := he
  obtain ⟨b, hb, hbEven⟩ := exists_other_even h.cyc h.sign_cyc ha
  obtain ⟨A, hA⟩ := simple_even_pair hs ha
  obtain ⟨B, hB⟩ := simple_even_pair hs hbEven
  have hAB : Disjoint A.points.toFinset B.points.toFinset := by
    rw [hA, hB]; exact disjoint_orbs hb
  by_cases hf : ∃ C : TripleOrbit h.cyc, C.Forward
  · obtain ⟨C, hfC⟩ := hf
    exact Or.inl (forward_pair_gain h.cyc_apply_zero A B C hAB hfC)
  have hr (C : TripleOrbit h.cyc) : ¬ C.Forward := fun hc => hf ⟨C, hc⟩
  obtain ⟨x, hx, hxA⟩ := h.cross_pair A
  rcases (simple_shape hs x).resolve_left hx.not_fixed with ⟨D, hD⟩ | ⟨C, hC⟩
  · exact Or.inl (pair_cross_gain h.cyc_apply_zero A D (hD.symm ▸ hxA.symm) (hD.symm ▸ hx))
  have hCA : Disjoint C.points.toFinset A.points.toFinset := hC.symm ▸ hxA
  have hidx := pair_gap_index A C hCA.symm (hC.symm ▸ hx)
  obtain ⟨u, v, hgap, hMissing, hThird⟩ := pair_missing_gap A C hCA.symm hidx
  obtain ⟨z, hz, hzC⟩ := h.cross_triple C (hr C) u v hgap
  have hu : u ∈ C.points := by
    rcases hgap with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [TripleOrbit.points]
  have hv : v ∈ C.points := by
    rcases hgap with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [TripleOrbit.points]
  obtain ⟨hc₁, hc₂, hc₃⟩ := C.backward (hr C)
  rcases (simple_shape hs z).resolve_left hz.not_fixed with ⟨D, hD⟩ | ⟨E, hE⟩
  · have hDC : Disjoint D.points.toFinset C.points.toFinset := hD.symm ▸ hzC
    have hCross : Cross D.points.toFinset u v := hD.symm ▸ hz
    have hAD : Disjoint A.points.toFinset D.points.toFinset := by
      rw [← A.orbit, ← D.orbit]
      apply disjoint_orbs
      intro hm
      apply hMissing
      rw [← A.orbit, ← orb_eq_of_mem hm, D.orbit]
      exact hCross
    have ht := hThird _ (trio_crossesB C hDC hu hv hCross)
    by_cases hen : Cross D.points.toFinset A.a A.b
    · exact Or.inl (pair_cross_gain h.cyc_apply_zero A D hAD hen)
    have hn : crossesB (D.points.map Fin.val) A.a.val A.b.val = false :=
      Bool.eq_false_iff.2 (fun hp => hen (cross_of_crossesB hp))
    have ⟨hnd, hnz⟩ := three_config_inputs A.nodup D.nodup C.rev_nodup hAD
      (by simpa only [C.rev_toFinset] using hCA.symm) (by simpa only [C.rev_toFinset] using hDC)
      (A.val_ne_zero h.cyc_apply_zero) (D.val_ne_zero h.cyc_apply_zero) (C.rev_ne_zero
        h.cyc_apply_zero)
    exact Or.inl (liftTwoPairsAndReverseTriple A.ascending D.ascending C.ab C.bc A.step_a
      A.step_b D.step_a D.step_b
      hc₁ hc₂ hc₃ hnd hnz (by
        simp only [Bool.and_eq_true]
        refine ⟨⟨?_, hidx⟩, ht⟩
        change (!crossesB (D.points.map Fin.val) A.a.val A.b.val) = true
        rw [hn]
        rfl))
  · right
    have hEC : Disjoint E.points.toFinset C.points.toFinset := hE.symm ▸ hzC
    have hCross : Cross E.points.toFinset u v := hE.symm ▸ hz
    have ht := hThird _ (trio_crossesB C hEC hu hv hCross)
    obtain ⟨he₁, he₂, he₃⟩ := E.backward (hr E)
    have ⟨hnd, hnz⟩ := three_config_inputs A.nodup C.rev_nodup E.rev_nodup
      (by simpa only [C.rev_toFinset] using hCA.symm)
      (by simpa only [E.rev_toFinset] using pair_disjoint_triple A E)
      (by simpa only [C.rev_toFinset, E.rev_toFinset] using hEC.symm)
      (A.val_ne_zero h.cyc_apply_zero) (C.rev_ne_zero h.cyc_apply_zero) (E.rev_ne_zero
        h.cyc_apply_zero)
    obtain ⟨moves, hl, hm, hz', hd, hkeep⟩ := liftPairAndTwoReverseTriples A.ascending C.ab C.bc
      E.ab E.bc
      A.step_a A.step_b hc₁ hc₂ hc₃ he₁ he₂ he₃ hnd hnz
      (by simp only [Bool.and_eq_true]; exact ⟨hidx, ht⟩)
    refine ⟨moves, hl, hm, hz', hd, hkeep ⟨B.a, ?_, by rw [pair_card]; decide⟩⟩
    have hbmem : B.a ∈ B.points.toFinset := by simp [PairOrbit.points]
    intro hm'
    obtain ⟨V, hV, hm'⟩ := List.mem_flatten.1 hm'
    change V ∈ [A.points, C.revPoints, E.revPoints] at hV
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hV
    rcases hV with rfl | rfl | rfl
    · exact Finset.disjoint_left.1 hAB (List.mem_toFinset.2 hm') hbmem
    · exact Finset.disjoint_left.1 (pair_disjoint_triple B C) hbmem (by
        rw [← C.rev_toFinset]; exact List.mem_toFinset.2 hm')
    · exact Finset.disjoint_left.1 (pair_disjoint_triple B E) hbmem (by
        rw [← E.rev_toFinset]; exact List.mem_toFinset.2 hm')

section Sorting

private theorem defect_nonnegative {m : ℕ} (σ : Perm (Fin m)) : 0 ≤ Dq σ :=
  Finset.sum_nonneg fun _ _ => wt_nonneg _

private theorem defect_eq_zero_iff {m : ℕ} (σ : Perm (Fin m)) : Dq σ = 0 ↔ σ = 1 := by
  constructor
  · intro h
    refine Equiv.ext fun x => ?_
    change σ x = x
    by_contra hn
    have hs : σ x ∈ orb σ x := mem_orb.2 ⟨1, by simp⟩
    have hcard : 2 ≤ #(orb σ x) := Finset.one_lt_card.2 ⟨σ x, hs, x, mem_orb_self _ _, hn⟩
    have hpos := wt_pos hcard
    have hle := Finset.single_le_sum (f := fun x => wt #(orb σ x))
      (fun x _ => wt_nonneg #(orb σ x)) (Finset.mem_univ x)
    change wt #(orb σ x) ≤ Dq σ at hle
    linarith
  · rintro rfl
    unfold Dq
    apply Finset.sum_eq_zero
    intro x _
    rw [orb_fixed (Perm.one_apply x), Finset.card_singleton, wt_one]

private theorem framed_defect_formula {n : ℕ} {p : List ℕ} (h : Framed n p) :
    Dq h.cyc + (oddCycles n p : ℚ) = n + 1 := by
  classical
  have hw (i : Fin (n + 2)) : wt #(orb h.cyc i) =
      1 - (if Odd #(orb h.cyc i) then (1 : ℚ) / #(orb h.cyc i) else 0) := by
    unfold wt
    by_cases he : Even #(orb h.cyc i)
    · simp [he, Nat.not_odd_iff_even.mpr he]
    · have hpos : 0 < (#(orb h.cyc i) : ℚ) := by
        exact_mod_cast Finset.card_pos.2 ⟨i, mem_orb_self _ _⟩
      simp only [ite_eq_right he, ite_eq_left (Nat.not_even_iff_odd.1 he)]
      field_simp
  unfold Dq
  simp_rw [hw]
  rw [Finset.sum_sub_distrib]
  rw [h.sum_odd_orbit_weights (fun i => #(orb h.cyc i)) (fun i => by
    congr 1
    ext x
    simp [mem_orb_iff_sameCycle])]
  simp
  ring

private theorem defect_integral {n : ℕ} {p : List ℕ} (h : Framed n p) :
    Dq h.cyc = ((n + 1 - oddCycles n p : ℕ) : ℚ) := by
  have hn := defect_nonnegative h.cyc
  have hf := framed_defect_formula h
  have hc : oddCycles n p ≤ n + 1 := by
    exact_mod_cast (show (oddCycles n p : ℚ) ≤ n + 1 by linarith)
  rw [Nat.cast_sub hc]
  push_cast
  linarith

private theorem even_when_no_odd {n : ℕ} {p : List ℕ} (h : Framed n p)
    (ho : oddCycles n p = 0) : HasEvenCycle h.cyc := by
  let z : Fin (n + 2) := 1
  have hz : z ≠ 0 := by simp [z]
  have hf := framed_defect_formula h
  rw [ho, Nat.cast_zero, add_zero] at hf
  have h0 : wt #(orb h.cyc 0) = 0 := by
    rw [orb_fixed h.cyc_apply_zero, Finset.card_singleton, wt_one]
  have hzmem : z ∈ (Finset.univ : Finset (Fin (n + 2))).erase 0 :=
    Finset.mem_erase.2 ⟨hz, Finset.mem_univ _⟩
  have hg : Dq h.cyc ≤ (n : ℚ) + wt #(orb h.cyc z) := by
    unfold Dq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 2))), h0, zero_add,
      ← Finset.add_sum_erase _ _ hzmem]
    have hsum := Finset.sum_le_sum (s := (Finset.univ.erase (0 : Fin (n + 2))).erase z)
      (fun x _ => wt_le_one #(orb h.cyc x))
    rw [Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem hzmem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, show n + 2 - 1 - 1 = n by omega] at hsum
    linarith
  refine ⟨z, ?_⟩
  by_contra hOdd
  have hp : (0 : ℚ) < #(orb h.cyc z) := by
    exact_mod_cast Finset.card_pos.2 ⟨z, mem_orb_self _ _⟩
  have hl : wt #(orb h.cyc z) < 1 := by
    rw [wt, ite_eq_right hOdd, div_lt_iff₀ hp]
    linarith
  linarith

private def natCuts {m : ℕ} (t : Fin m × Fin m × Fin m) : ℕ × ℕ × ℕ :=
  (t.1.val, t.2.1.val, t.2.2.val)

private theorem framed_applyMoves {n : ℕ} {p : List ℕ} (h : Framed n p)
    (moves : List (Fin (n + 2) × Fin (n + 2) × Fin (n + 2))) (hv : ValidMoves moves)
    (hz : ∀ t ∈ moves, t.1.val ≠ 0) :
    ∃ H : Framed n (runMoves p (moves.map natCuts)), H.cyc = applyMoves h.cyc moves := by
  induction moves generalizing p with
  | nil => exact ⟨h, rfl⟩
  | cons t moves ih =>
    obtain ⟨a, b, c⟩ := t
    obtain ⟨hab, hbc⟩ := hv _ List.mem_cons_self
    have ha : 0 < a.val := Nat.pos_of_ne_zero (hz _ List.mem_cons_self)
    have hc : c.val ≤ n + 1 := by have := c.isLt; omega
    let H := h.after ha hab hbc hc
    obtain ⟨H', heq⟩ := ih H (fun t ht => hv t (List.mem_cons_of_mem _ ht))
      (fun t ht => hz t (List.mem_cons_of_mem _ ht))
    refine ⟨H', ?_⟩
    change H'.cyc = applyMoves h.cyc ((a, b, c) :: moves)
    rw [heq, applyMoves]
    congr 1
    exact h.cyc_after ha hab hbc hc

private theorem prepend_legal_moves {n m : ℕ} {p : List ℕ} (h : Framed n p)
    (moves : List (Fin (n + 2) × Fin (n + 2) × Fin (n + 2))) (hv : ValidMoves moves)
    (hz : ∀ t ∈ moves, t.1.val ≠ 0)
    (H : Framed n (runMoves p (moves.map natCuts)))
    (hs : SortingByTranspositionsFeasible (runMoves p (moves.map natCuts), m)) :
    SortingByTranspositionsFeasible (p, moves.length + m) := by
  obtain ⟨ops, hlen, hops, hsort⟩ := hs
  refine ⟨moves.map natCuts ++ ops, by simpa using hlen, ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
      have ⟨h₁, h₂⟩ := hv x hx
      have h₃ := x.2.2.isLt
      exact ⟨Nat.pos_of_ne_zero (hz x hx), h₁, h₂, by simp only [natCuts, h.length_eq]; omega⟩
    · have hh := hops t ht
      simpa only [H.length_eq, h.length_eq] using hh
  · rw [List.foldl_append]
    change runMoves (runMoves p (moves.map natCuts)) ops = List.range p.length
    rw [h.length_eq]
    change runMoves (runMoves p (moves.map natCuts)) ops = List.range (runMoves p (moves.map
      natCuts)).length at hsort
    rwa [H.length_eq] at hsort

end Sorting

/-! ### Induction on the defect -/

private theorem sorting_by_defect {n : ℕ} {p : List ℕ} (h : Framed n p) :
    ∃ m, SortingByTranspositionsFeasible (p, m) ∧ (4 : ℚ) * m ≤ 3 * Dq h.cyc ∧
      (HasEvenCycle h.cyc → (4 : ℚ) * m + 4 ≤ 3 * Dq h.cyc) := by
  generalize hd : n + 1 - oddCycles n p = d
  induction d using Nat.strong_induction_on generalizing n p with
  | ind d ih =>
    have hD : Dq h.cyc = d := (defect_integral h).trans (congrArg (fun k : ℕ => (k : ℚ)) hd)
    by_cases hid : h.cyc = 1
    · have hp := h.eq_range_of_cyc hid
      refine ⟨0, ⟨[], Nat.le_refl _, by simp, ?_⟩, ?_, ?_⟩
      · simpa [h.length_eq] using hp
      · have hn := defect_nonnegative h.cyc
        simp only [Nat.cast_zero, mul_zero]
        linarith
      · rintro ⟨x, hx⟩
        rw [hid, orb_fixed (Perm.one_apply x), Finset.card_singleton] at hx
        exact absurd hx (by decide)
    obtain ⟨n', p', H, hSimple, hEq, hEven, hProject⟩ := framed_simplify h
    have advance (moves : List (Fin (n' + 2) × Fin (n' + 2) × Fin (n' + 2))) (gain : ℚ)
        (hv : ValidMoves moves) (hz : ∀ t ∈ moves, t.1.val ≠ 0)
        (hgain : Dq (applyMoves H.cyc moves) = Dq H.cyc - gain)
        (hgainPos : 0 < gain) (hBudget : (4 : ℚ) * moves.length ≤ 3 * gain)
        (hStrong : HasEvenCycle h.cyc → (4 : ℚ) * moves.length + 4 ≤ 3 * gain ∨
          HasEvenCycle (applyMoves H.cyc moves)) :
        ∃ m, SortingByTranspositionsFeasible (p, m) ∧ (4 : ℚ) * m ≤ 3 * Dq h.cyc ∧
          (HasEvenCycle h.cyc → (4 : ℚ) * m + 4 ≤ 3 * Dq h.cyc) := by
      obtain ⟨J, hJ⟩ := framed_applyMoves H moves hv hz
      have hJD := defect_integral J
      rw [hJ, hgain, hEq, hD] at hJD
      have hlt' : ((n' + 1 - oddCycles n' (runMoves p' (moves.map natCuts)) : ℕ) : ℚ) < d := by
        linarith
      have hlt : n' + 1 - oddCycles n' (runMoves p' (moves.map natCuts)) < d := by
        exact_mod_cast hlt'
      obtain ⟨m, hm, hM, hME⟩ := ih _ hlt J rfl
      refine ⟨moves.length + m, hProject _ (prepend_legal_moves H moves hv hz J hm), ?_, ?_⟩
      · rw [hJ, hgain, hEq] at hM
        push_cast
        linarith
      · intro hE
        rcases hStrong hE with hs | hs
        · rw [hJ, hgain, hEq] at hM
          push_cast
          linarith
        · have hh := hME (hJ.symm ▸ hs)
          rw [hJ, hgain, hEq] at hh
          push_cast
          linarith
    by_cases hE : HasEvenCycle H.cyc
    · rcases framed_even_progress H hSimple hE with ⟨moves, hlen, hv, hz, hg⟩ |
          ⟨moves, hlen, hv, hz, hg, hkeep⟩
      · exact advance moves 4 hv hz hg (by norm_num) (by rw [hlen]; norm_num)
          (fun _ => Or.inl (by rw [hlen]; norm_num))
      · exact advance moves 4 hv hz hg (by norm_num) (by rw [hlen]; norm_num) (fun _ => Or.inr
        hkeep)
    · have hNot : H.cyc ≠ 1 := by
        intro he
        apply hid
        apply (defect_eq_zero_iff _).1
        rw [← hEq]
        exact (defect_eq_zero_iff _).2 he
      rcases odd_simple_progress H hSimple hE hNot with ⟨moves, hlen, hv, hz, hg⟩ |
          ⟨moves, hlen, hv, hz, hg⟩
      · exact advance moves 2 hv hz hg (by norm_num) (by rw [hlen]; norm_num)
          (fun he => False.elim (hE (hEven he)))
      · exact advance moves 4 hv hz hg (by norm_num) (by rw [hlen]; norm_num)
          (fun he => False.elim (hE (hEven he)))

/-- **Odd-cycle upper bound on the transposition distance** (implied by Bafna–Pevzner 1998,
Corollary 6.10). Let `p` be a framed permutation of `1, …, n`: a list of length `n + 2` with
`WellFormed (p, 0)` (the bound `0` is not read). Then some number `m` of transpositions sorts `p`
(`SortingByTranspositionsFeasible (p, m)`) with `4m + 3 c_odd(p) ≤ 3(n + 1)`, that is
`m ≤ (3/4)(n + 1 - c_odd(p))`; with Theorem 2.4 this is within a factor `3/2` of `d(p)`.

Source: [V. Bafna and P. A. Pevzner, *Sorting by transpositions* (Corollary
    6.10)][bafna1998sorting].

Source: [A. Labarre, *Combinatorial aspects of genome rearrangements and haplotype networks*
(Theorem 3.4)][labarre2008combinatorial]. -/
theorem exists_sortsWithin_three_quarters (n : ℕ) {p : List ℕ}
    (hlen : p.length = n + 2) (hp : WellFormed (p, 0)) :
    ∃ m, SortingByTranspositionsFeasible (p, m) ∧ 4 * m + 3 * oddCycles n p ≤ 3 * (n + 1) := by
  have h := Framed.of_wellFormed hlen hp
  obtain ⟨m, hm, hM, _⟩ := sorting_by_defect h
  refine ⟨m, hm, ?_⟩
  have hf := framed_defect_formula h
  exact_mod_cast (show (4 : ℚ) * m + 3 * oddCycles n p ≤ 3 * (n + 1) by linarith)

/-- **Transposition diameter** (Bafna–Pevzner 1998, Corollary 6.11). Let `p` be a framed
permutation of `1, …, n`: a list of length `n + 2` with `WellFormed (p, 0)` (the bound `0` is not
read). Then some number `m` of transpositions sorts `p` (`SortingByTranspositionsFeasible (p, m)`)
with `4m ≤ 3n`.

Source: [V. Bafna and P. A. Pevzner, *Sorting by transpositions* (Corollary
    6.11)][bafna1998sorting].

Source: [D. A. Christie, *Genome rearrangement problems* (§1.6, p. 11;
§3.5.3, p. 81)][christie1998genome]. -/
theorem exists_sortsWithin_diameter (n : ℕ) {p : List ℕ} (hlen : p.length = n + 2)
    (hp : WellFormed (p, 0)) :
    ∃ m, SortingByTranspositionsFeasible (p, m) ∧ 4 * m ≤ 3 * n := by
  have h := Framed.of_wellFormed hlen hp
  obtain ⟨m, hm, hM, hE⟩ := sorting_by_defect h
  refine ⟨m, hm, ?_⟩
  have hf := framed_defect_formula h
  by_cases ho : oddCycles n p = 0
  · have hh := hE (even_when_no_odd h ho)
    rw [ho, Nat.cast_zero, add_zero] at hf
    exact_mod_cast (show (4 : ℚ) * m ≤ 3 * n by linarith)
  · have hh : (1 : ℚ) ≤ oddCycles n p := by exact_mod_cast Nat.pos_of_ne_zero ho
    exact_mod_cast (show (4 : ℚ) * m ≤ 3 * n by linarith)

end WantedExt.Biology.ComputationalBiology.TranspositionWanted
