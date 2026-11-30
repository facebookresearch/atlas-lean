/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Max

/-!
# Consecutive weighted zero sums in products of rings and modules

If the consecutive weighted zero-sum constants for two modules over possibly different rings
and for their product with product weights all exist, the product constant is at least the
product of the two factor constants. Finiteness of the modules in the source is not needed
once existence of the constants is assumed.

## References

- Santanu Mondal, Krishnendu Paul and Shameek Paul,
  *On Unit-Weighted Zero-Sum Constants of $\mathbb{Z}_n$*,
  INTEGERS 24 (2024), Article A38, pp. 1–16, Theorem 2.3 (pp. 3–4).
  https://math.colgate.edu/~integers/y38/y38.pdf
-/

namespace MetaMathlibExt

open Finset

set_option quotPrecheck false in
/-- The set of positive `k` such that every length-`k` sequence in `M` has an `A`-weighted
zero-sum subsequence of consecutive terms; `C_A(M)` is its least element. -/
local notation "consecutiveSet" R:max M:max A:max => {k : ℕ | 0 < k ∧ ∀ x : Fin k → M,
  ∃ s t : Fin k, s ≤ t ∧
    ∃ a : Fin k → R, (∀ i ∈ Finset.Icc s t, a i ∈ A) ∧ ∑ i ∈ Finset.Icc s t, a i • x i = 0}

private theorem exists_badWord {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {A : Set R} {c : ℕ} (h : IsLeast (consecutiveSet R M A) c) :
    ∃ x : Fin (c - 1) → M, ¬ ∃ s t : Fin (c - 1), s ≤ t ∧
      ∃ a : Fin (c - 1) → R, (∀ i ∈ Icc s t, a i ∈ A) ∧ ∑ i ∈ Icc s t, a i • x i = 0 := by
  classical
  by_cases hc : 0 < c - 1
  · have hlt : c - 1 < c := by omega
    have hn : c - 1 ∉ consecutiveSet R M A := fun hm => (not_le_of_gt hlt) (h.2 hm)
    exact not_forall.mp fun hall => hn ⟨hc, hall⟩
  · have hzero : c - 1 = 0 := by omega
    refine ⟨fun _ => 0, ?_⟩
    rintro ⟨s, _⟩
    exact (Nat.not_lt_zero s.val) (by simpa only [hzero] using s.isLt)

-- Restrict to the nonempty interval cut out in the embedded word. Terms off its image vanish.
private theorem weightedBlock_of_embedding {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {k n : ℕ} {A : Set R} (e : Fin k ↪o Fin n) (x : Fin k → M) (z : Fin n → M)
    {s t : Fin n} (a : Fin n → R) (hne : ∃ j, e j ∈ Icc s t)
    (ha : ∀ i ∈ Icc s t, a i ∈ A) (he : ∀ j, e j ∈ Icc s t → z (e j) = x j)
    (hz : ∀ i ∈ Icc s t, i ∉ Set.range e → z i = 0)
    (hsum : ∑ i ∈ Icc s t, a i • z i = 0) :
    ∃ u v : Fin k, u ≤ v ∧ ∃ b : Fin k → R,
      (∀ j ∈ Icc u v, b j ∈ A) ∧ ∑ j ∈ Icc u v, b j • x j = 0 := by
  let J := univ.filter (fun j => e j ∈ Icc s t)
  have memJ (j : Fin k) : j ∈ J ↔ e j ∈ Icc s t := by simp [J]
  obtain ⟨j, hj⟩ := hne
  have hJ : J.Nonempty := ⟨j, (memJ j).2 hj⟩
  let u := J.min' hJ
  let v := J.max' hJ
  have hu : u ∈ J := J.min'_mem hJ
  have hv : v ∈ J := J.max'_mem hJ
  have hJ_eq : J = Icc u v := by
    ext i
    rw [mem_Icc]
    constructor
    · exact fun hi => ⟨J.min'_le _ hi, J.le_max' _ hi⟩
    · rintro ⟨hui, hiv⟩
      have hsu := (mem_Icc.mp ((memJ u).1 hu)).1
      have hvt := (mem_Icc.mp ((memJ v).1 hv)).2
      exact (memJ i).2 (mem_Icc.mpr ⟨hsu.trans (e.monotone hui), (e.monotone hiv).trans hvt⟩)
  have hsub : J.map e.toEmbedding ⊆ Icc s t := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    exact (memJ j).1 hj
  refine ⟨u, v, J.min'_le _ hv, fun j => a (e j), fun j hj => ?_, ?_⟩
  · exact ha _ ((memJ j).1 (hJ_eq ▸ hj))
  · rw [← hJ_eq]
    calc
      ∑ j ∈ J, a (e j) • x j = ∑ j ∈ J, a (e j) • z (e j) :=
        sum_congr rfl fun j hj => by rw [he j ((memJ j).1 hj)]
      _ = ∑ i ∈ J.map e.toEmbedding, a i • z i :=
        (sum_map J e.toEmbedding (fun i => a i • z i)).symm
      _ = ∑ i ∈ Icc s t, a i • z i := by
        refine sum_subset hsub fun i hi hni => ?_
        have hir : i ∉ Set.range e := by
          rintro ⟨j, rfl⟩
          exact hni (mem_map.mpr ⟨j, (memJ j).2 hi, rfl⟩)
        rw [hz i hi hir, smul_zero]
      _ = 0 := hsum

-- Repeat the first word, placing the terms of the second word at the ends of all but the last
-- block. Quotient and remainder by `cA` are the block and the within-block index, respectively.
private theorem exists_badProductWord {R R' M N : Type*} [Ring R] [Ring R']
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R' N] (A : Set R) (B : Set R')
    {cA cB : ℕ} (hA : IsLeast (consecutiveSet R M A) cA)
    (hB : IsLeast (consecutiveSet R' N B) cB) :
    ∃ z : Fin (cA * cB - 1) → M × N, ¬ ∃ s t : Fin (cA * cB - 1), s ≤ t ∧
      ∃ a : Fin (cA * cB - 1) → R × R', (∀ i ∈ Icc s t, a i ∈ A ×ˢ B) ∧
        ∑ i ∈ Icc s t, ((a i).1 • (z i).1, (a i).2 • (z i).2) = 0 := by
  obtain ⟨x, hx⟩ := exists_badWord hA
  obtain ⟨y, hy⟩ := exists_badWord hB
  have hApos : 0 < cA := hA.1.1
  have hBpos : 0 < cB := hB.1.1
  let L := cA * cB - 1
  have divLt (i : Fin L) : i.val / cA < cB := by
    apply (Nat.div_lt_iff_lt_mul hApos).2
    have hi := i.isLt
    rw [Nat.mul_comm]
    omega
  have modLe (i : Fin L) : i.val % cA ≤ cA - 1 := by
    have := Nat.mod_lt i.val hApos
    omega
  have divSep (i : Fin L) (hi : ¬ i.val % cA < cA - 1) : i.val / cA < cB - 1 := by
    have hmod := modLe i
    have hsplit := Nat.mod_add_div i.val cA
    have heq : cA * (i.val / cA + 1) = i.val + 1 := by
      rw [Nat.mul_succ]
      omega
    have hlt : cA * (i.val / cA + 1) < cA * cB := by
      rw [heq]
      have := i.isLt
      omega
    have := Nat.lt_of_mul_lt_mul_left hlt
    omega
  let z (i : Fin L) : M × N :=
    if hi : i.val % cA < cA - 1 then (x ⟨_, hi⟩, 0) else (0, y ⟨_, divSep i hi⟩)
  let sep : Fin (cB - 1) ↪o Fin L := OrderEmbedding.ofStrictMono
    (fun j => ⟨cA * j.val + (cA - 1), by
      have hc := Nat.mul_le_mul_left cA (show j.val + 1 ≤ cB - 1 from j.isLt)
      have hlt := Nat.mul_lt_mul_of_pos_left (show cB - 1 < cB by omega) hApos
      rw [Nat.mul_succ] at hc
      change _ < cA * cB - 1
      omega⟩)
    (fun i j hij => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hij hApos) _)
  have hsep_mod (j : Fin (cB - 1)) : (sep j).val % cA = cA - 1 := by
    change (cA * j.val + (cA - 1)) % cA = cA - 1
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hsep_div (j : Fin (cB - 1)) : (sep j).val / cA = j.val := by
    change (cA * j.val + (cA - 1)) / cA = j.val
    rw [Nat.mul_add_div hApos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hnonsep (i : Fin L) (hi : ¬ i.val % cA < cA - 1) :
      sep ⟨i.val / cA, divSep i hi⟩ = i := by
    apply Fin.ext
    change cA * (i.val / cA) + (cA - 1) = i.val
    have := modLe i
    have := Nat.mod_add_div i.val cA
    omega
  refine ⟨z, ?_⟩
  rintro ⟨s, t, hst, a, ha, hsum⟩
  by_cases hseps : ∃ j, sep j ∈ Icc s t
  · -- The separator terms in the interval form a nonempty block of the second word.
    apply hy
    refine weightedBlock_of_embedding sep y (fun i => (z i).2) (fun i => (a i).2) hseps
      (fun i hi => (ha i hi).2) ?_ ?_ ?_
    · intro j _
      have hj : ¬ (sep j).val % cA < cA - 1 := by rw [hsep_mod]; exact lt_irrefl _
      simp only [z, dite_eq_right hj, hsep_div]
    · intro i _ hi
      by_cases hmod : i.val % cA < cA - 1
      · simp [z, hmod]
      · exact (hi ⟨_, hnonsep i hmod⟩).elim
    · have hp := congrArg (AddMonoidHom.snd M N) hsum
      rw [map_sum, map_zero] at hp
      exact hp
  · -- With no separators, the whole interval is in the block containing its first index.
    have hblock (i : Fin L) (hi : i ∈ Icc s t) : i.val / cA = s.val / cA := by
      have hle : s.val / cA ≤ i.val / cA := Nat.div_le_div_right (mem_Icc.mp hi).1
      by_contra hne
      have hlt : s.val / cA < i.val / cA := lt_of_le_of_ne hle (Ne.symm hne)
      let j : Fin (cB - 1) := ⟨s.val / cA, by have := divLt i; omega⟩
      apply hseps
      refine ⟨j, mem_Icc.mpr ⟨?_, le_trans ?_ (mem_Icc.mp hi).2⟩⟩
      · change s.val ≤ cA * (s.val / cA) + (cA - 1)
        have := Nat.mod_add_div s.val cA
        have := modLe s
        omega
      · change cA * (s.val / cA) + (cA - 1) ≤ i.val
        have hmul := Nat.mul_le_mul_left cA hlt
        rw [Nat.mul_succ] at hmul
        have := Nat.mod_add_div i.val cA
        omega
    let block : Fin (cA - 1) ↪o Fin L := OrderEmbedding.ofStrictMono
      (fun j => ⟨cA * (s.val / cA) + j.val, by
        have hmul := Nat.mul_le_mul_left cA (divLt s)
        rw [Nat.mul_succ] at hmul
        have := j.isLt
        omega⟩)
      (fun i j hij => Nat.add_lt_add_left hij _)
    have hpre (i : Fin L) (hi : i ∈ Icc s t) : ∃ j, block j = i := by
      have hm : i.val % cA < cA - 1 := by
        by_contra hm
        exact hseps ⟨_, hnonsep i hm ▸ hi⟩
      refine ⟨⟨_, hm⟩, Fin.ext ?_⟩
      change cA * (s.val / cA) + i.val % cA = i.val
      rw [← hblock i hi, Nat.add_comm, Nat.mod_add_div]
    apply hx
    obtain ⟨j, hj⟩ := hpre s (mem_Icc.mpr ⟨le_rfl, hst⟩)
    refine weightedBlock_of_embedding block x (fun i => (z i).1) (fun i => (a i).1)
      ⟨j, by rw [hj]; exact mem_Icc.mpr ⟨le_rfl, hst⟩⟩ (fun i hi => (ha i hi).1) ?_
      (fun i hi hni => (hni (hpre i hi)).elim) ?_
    · intro j _
      have hj : (block j).val % cA = j.val := by
        change (cA * (s.val / cA) + j.val) % cA = j.val
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
      have hlt : (block j).val % cA < cA - 1 := hj ▸ j.isLt
      simp only [z, dite_eq_left hlt, hj]
    · have hp := congrArg (AddMonoidHom.fst M N) hsum
      rw [map_sum, map_zero] at hp
      exact hp

/-- **Consecutive weighted zero-sum constant of a product with product weights.** Let $R$ and
$R'$ be rings, $M$ an $R$-module, $N$ an $R'$-module, $A \subseteq R$ and $B \subseteq R'$. Let
$C_A(M)$ be the least positive integer $k$, if one exists, such that every sequence
$x_1, \dots, x_k$ in $M$ has indices $s \le t$ and weights $a_s, \dots, a_t \in A$ with
$a_s x_s + \dots + a_t x_t = 0$, and define $C_B(N)$ in the same way. Let
$C_{A \times B}(M \times N)$ be the least positive integer $k$, if one exists, such that every
sequence $(y_1, z_1), \dots, (y_k, z_k)$ in $M \times N$ has indices $s \le t$ and weights
$(a_i, b_i) \in A \times B$ for $s \le i \le t$ with $\sum_{i=s}^{t} (a_i y_i, b_i z_i) = 0$. If
all three constants exist, then $C_{A \times B}(M \times N) \ge C_A(M) \, C_B(N)$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Theorem 2.3 (`integers-2024-A38-thm-2-3`). -/
public theorem consecutive_prod_ring_ge {R R' M N : Type*} [Ring R] [Ring R']
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R' N] (A : Set R) (B : Set R')
    {cA cB c : ℕ} (hA : IsLeast (consecutiveSet R M A) cA)
    (hB : IsLeast (consecutiveSet R' N B) cB)
    (h : IsLeast {k : ℕ | 0 < k ∧ ∀ x : Fin k → M × N, ∃ s t : Fin k, s ≤ t ∧
      ∃ a : Fin k → R × R', (∀ i ∈ Finset.Icc s t, a i ∈ A ×ˢ B) ∧
        ∑ i ∈ Finset.Icc s t, ((a i).1 • (x i).1, (a i).2 • (x i).2) = 0} c) :
    cA * cB ≤ c := by
  by_contra! hlt
  obtain ⟨z, hz⟩ := exists_badProductWord A B hA hB
  have hc : c ≤ cA * cB - 1 := by omega
  obtain ⟨s, t, hst, a, ha, hsum⟩ := h.1.2 (fun i => z (Fin.castLE hc i))
  let b (i : Fin (cA * cB - 1)) : R × R' := if hi : i.val < c then a ⟨_, hi⟩ else 0
  have himage := Fin.map_castLEEmb_Icc hc (a := s) (b := t)
  have hb (i : Fin c) : b (Fin.castLE hc i) = a i := dite_eq_left i.isLt
  refine hz ⟨Fin.castLE hc s, Fin.castLE hc t, hst, b, ?_, ?_⟩
  · intro i hi
    rw [← himage] at hi
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    exact hb j ▸ ha j hj
  · rw [← himage, Finset.sum_map]
    simpa only [Fin.castLEEmb_apply, hb] using hsum

end MetaMathlibExt
