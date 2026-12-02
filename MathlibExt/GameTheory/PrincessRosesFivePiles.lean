/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Parity
public import MathlibExt.GameTheory.PrincessRosesMex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import MathlibExt.GameTheory.SpragueGrundyZero
import Mathlib.Tactic.FinCases

/-!
# Five-pile Princess and the Roses

For five natural pile sizes in non-increasing order, the four P-position parity patterns
are EEEEE, OOOEE, EOOOO, and OEEOO. Trailing zeros allow fewer than five nonempty piles.
Following Lim's induction, we check that no move connects two listed patterns and that every
unlisted position can reach a listed one. The finite check keeps whether each adjacent gap
(and the smallest pile) is zero, odd, or positive even: this retains the information needed
for a unit decrement to preserve nonnegativity, parity, and the order of the piles.

## References

* Kenjoe Lim, *The Princess and Some Roses: An Impartial Game Analysis*, bachelor's thesis,
  KTH Royal Institute of Technology, Stockholm, 2014, Theorem 3.1, Section 5.4, pp. 14–15,
  https://www.diva-portal.org/smash/get/diva2:731262/FULLTEXT01.pdf.
* Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*, INTEGERS 26 (2026),
  Article G4, pp. 1–40, Section 2.2 and Theorem 7 (p. 5),
  https://math.colgate.edu/~integers/aag4/aag4.pdf.
* The common sorting and mex steps follow `MathlibExt.GameTheory.PrincessRosesThreePiles`,
  using `exists_antitone_comp_perm_of_le_add_one` and
  `princessRoses_equiv_nimHeap_iff_mex_options`.
-/

namespace MetaMathlibExt

open SpragueGrundy

private def fivePattern (p : Fin 5 → ℕ) : Prop :=
  (p 0 % 2 = 0 ∧ p 1 % 2 = 0 ∧ p 2 % 2 = 0 ∧ p 3 % 2 = 0 ∧ p 4 % 2 = 0) ∨
    (p 0 % 2 = 1 ∧ p 1 % 2 = 1 ∧ p 2 % 2 = 1 ∧ p 3 % 2 = 0 ∧ p 4 % 2 = 0) ∨
    (p 0 % 2 = 0 ∧ p 1 % 2 = 1 ∧ p 2 % 2 = 1 ∧ p 3 % 2 = 1 ∧ p 4 % 2 = 1) ∨
    (p 0 % 2 = 1 ∧ p 1 % 2 = 0 ∧ p 2 % 2 = 0 ∧ p 3 % 2 = 1 ∧ p 4 % 2 = 1)

private instance (p : Fin 5 → ℕ) : Decidable (fivePattern p) := by
  unfold fivePattern
  infer_instance

private def afterMask (p : Fin 5 → ℕ) (u : Fin 5 → Fin 2) : Fin 5 → ℕ :=
  fun i => p i - (u i).val

-- In a tied pair, the larger index must be lowered if the smaller index is.
private def legalMask (p : Fin 5 → ℕ) (u : Fin 5 → Fin 2) : Prop :=
  (1 ≤ ∑ i, (u i).val) ∧ (∑ i, (u i).val) ≤ 2 ∧
    (∀ i, (u i).val ≤ p i) ∧
    ∀ i : Fin 4, p i.castSucc = p i.succ → (u i.castSucc).val ≤ (u i.succ).val

private instance (p : Fin 5 → ℕ) (u : Fin 5 → Fin 2) : Decidable (legalMask p u) := by
  unfold legalMask
  infer_instance

private def gapFlag (d : ℕ) : Fin 3 := if d = 0 then 0 else if d % 2 = 1 then 1 else 2

private theorem gapFlag_spec (d : ℕ) : ((gapFlag d).val = 0 ↔ d = 0) ∧
    (gapFlag d).val % 2 = d % 2 := by
  unfold gapFlag
  split_ifs <;> simp_all

-- Replace the four adjacent gaps and the bottom pile by their representatives 0, 1, or 2.
private def representative (g : Fin 5 → Fin 3) : Fin 5 → ℕ :=
  ![(g 0).val + ((g 1).val + ((g 2).val + ((g 3).val + (g 4).val))),
    (g 1).val + ((g 2).val + ((g 3).val + (g 4).val)),
    (g 2).val + ((g 3).val + (g 4).val), (g 3).val + (g 4).val, (g 4).val]

private def flags (p : Fin 5 → ℕ) : Fin 5 → Fin 3 :=
  ![gapFlag (p 0 - p 1), gapFlag (p 1 - p 2), gapFlag (p 2 - p 3),
    gapFlag (p 3 - p 4), gapFlag (p 4)]

private theorem gap_transfer {a b x y : ℕ} (hab : b ≤ a)
    (hxy : x = (gapFlag (a - b)).val + y) (hz : y = 0 ↔ b = 0) (hp : y % 2 = b % 2) :
    (x = 0 ↔ a = 0) ∧ x % 2 = a % 2 ∧ (x = y ↔ a = b) := by
  obtain ⟨h₀, h₁⟩ := gapFlag_spec (a - b)
  exact ⟨by omega, by omega, by omega⟩

private theorem representative_spec (p : Fin 5 → ℕ) (hp : Antitone p) :
    let r := representative (flags p)
    (∀ i, r i = 0 ↔ p i = 0) ∧ (∀ i, r i % 2 = p i % 2) ∧
      ∀ i : Fin 4, r i.castSucc = r i.succ ↔ p i.castSucc = p i.succ := by
  let r := representative (flags p)
  have h₄ : (r 4 = 0 ↔ p 4 = 0) ∧ r 4 % 2 = p 4 % 2 := gapFlag_spec (p 4)
  have h₃ := gap_transfer (hp (show (3 : Fin 5) ≤ 4 by decide))
    (show r 3 = (gapFlag (p 3 - p 4)).val + r 4 from rfl) h₄.1 h₄.2
  have h₂ := gap_transfer (hp (show (2 : Fin 5) ≤ 3 by decide))
    (show r 2 = (gapFlag (p 2 - p 3)).val + r 3 from rfl) h₃.1 h₃.2.1
  have h₁ := gap_transfer (hp (show (1 : Fin 5) ≤ 2 by decide))
    (show r 1 = (gapFlag (p 1 - p 2)).val + r 2 from rfl) h₂.1 h₂.2.1
  have h₀ := gap_transfer (hp (show (0 : Fin 5) ≤ 1 by decide))
    (show r 0 = (gapFlag (p 0 - p 1)).val + r 1 from rfl) h₁.1 h₁.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact h₀.1
    · exact h₁.1
    · exact h₂.1
    · exact h₃.1
    · exact h₄.1
  · intro i
    fin_cases i
    · exact h₀.2.1
    · exact h₁.2.1
    · exact h₂.2.1
    · exact h₃.2.1
    · exact h₄.2
  · intro i
    fin_cases i
    · exact h₀.2.2
    · exact h₁.2.2
    · exact h₂.2.2
    · exact h₃.2.2

private theorem fivePattern_congr {p q : Fin 5 → ℕ} (h : ∀ i, p i % 2 = q i % 2) :
    fivePattern p ↔ fivePattern q := by
  simp only [fivePattern, h]

private theorem legalMask_congr {p q : Fin 5 → ℕ} (u : Fin 5 → Fin 2)
    (hz : ∀ i, p i = 0 ↔ q i = 0)
    (ht : ∀ i : Fin 4, p i.castSucc = p i.succ ↔ q i.castSucc = q i.succ) :
    legalMask p u ↔ legalMask q u := by
  have hu (i : Fin 5) : (u i).val ≤ p i ↔ (u i).val ≤ q i := by
    have := (u i).isLt
    have := hz i
    omega
  simp only [legalMask, hu, ht]

private theorem afterMask_parity {p q : Fin 5 → ℕ} {u : Fin 5 → Fin 2}
    (hpq : ∀ i, p i % 2 = q i % 2) (hp : legalMask p u) (hq : legalMask q u) :
    fivePattern (afterMask p u) ↔ fivePattern (afterMask q u) := by
  apply fivePattern_congr
  intro i
  have h₁ := hp.2.2.1 i
  have h₂ := hq.2.2.1 i
  have h₃ := hpq i
  dsimp [afterMask]
  omega

-- Exhaust the 3^5 gap patterns and the 2^5 decrement masks in the kernel.
set_option maxHeartbeats 4000000 in
-- The kernel checks all 243 rows of the finite certificate.
set_option maxRecDepth 10000 in
private theorem representative_table : ∀ g : Fin 5 → Fin 3,
    fivePattern (representative g) ↔
      ¬ ∃ u : Fin 5 → Fin 2, legalMask (representative g) u ∧
        fivePattern (afterMask (representative g) u) := by
  decide

private theorem fivePattern_iff_no_mask (p : Fin 5 → ℕ) (hp : Antitone p) :
    fivePattern p ↔ ¬ ∃ u : Fin 5 → Fin 2, legalMask p u ∧ fivePattern (afterMask p u) := by
  obtain ⟨hz, hpar, ht⟩ := representative_spec p hp
  rw [← fivePattern_congr hpar, representative_table]
  apply not_congr
  constructor
  · rintro ⟨u, hu, hv⟩
    have hu' := (legalMask_congr u hz ht).mp hu
    exact ⟨u, hu', (afterMask_parity hpar hu hu').mp hv⟩
  · rintro ⟨u, hu, hv⟩
    have hu' := (legalMask_congr u hz ht).mpr hu
    exact ⟨u, hu', (afterMask_parity hpar hu' hu).mpr hv⟩

-- The move bounds give the mask, and the arithmetic on ties recovers sortedness.
private theorem sorted_move_iff_mask {p q : Fin 5 → ℕ} (hp : Antitone p) :
    (q ∈ (princessRoses p).moves p ∧ Antitone q) ↔
      ∃ u : Fin 5 → Fin 2, legalMask p u ∧ q = afterMask p u := by
  constructor
  · rintro ⟨hm, hq⟩
    obtain ⟨hb, h₁, h₂⟩ := mem_princessRoses_moves_iff.mp hm
    let u (i : Fin 5) : Fin 2 := ⟨p i - q i, by have := hb i; omega⟩
    have hsum : (∑ i, p i) = (∑ i, q i) + ∑ i, (u i).val := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have := hb i
      dsimp [u]
      omega
    refine ⟨u, ⟨by omega, by omega, fun i => Nat.sub_le .., ?_⟩, ?_⟩
    · rw [Fin.antitone_iff_succ_le] at hq
      intro i hi
      have := hq i
      dsimp [u]
      omega
    · funext i
      have := hb i
      dsimp [afterMask, u]
      omega
  · rintro ⟨u, ⟨h₁, h₂, hb, ht⟩, rfl⟩
    have hsum : (∑ i, p i) = (∑ i, afterMask p u i) + ∑ i, (u i).val := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      exact (Nat.sub_add_cancel (hb i)).symm
    refine ⟨mem_princessRoses_moves_iff.mpr ⟨fun i => ?_, by omega, by omega⟩, ?_⟩
    · have := (u i).isLt
      dsimp [afterMask]
      omega
    · rw [Fin.antitone_iff_succ_le] at hp ⊢
      intro i
      have hmono := hp i
      have hle := ht i
      have htop := (u i.castSucc).isLt
      dsimp [afterMask]
      omega

private theorem equiv_zero_iff_sorted_pattern (p : Fin 5 → ℕ) :
    Equiv (princessRoses p) (nimHeap 0) ↔ fivePattern (p ∘ Tuple.sortDesc p) := by
  rw [princessRoses_equiv_nimHeap_iff_mex_options]
  dsimp only
  simp only [Nat.not_lt_zero, false_implies, implies_true, and_true]
  simp_rw [← mem_princessRoses_moves_iff (s := p)]
  rw [fivePattern_iff_no_mask _ (Tuple.antitone_sortDesc p)]
  constructor
  · intro h
    rintro ⟨u, hu, hv⟩
    let σ := Tuple.sortDesc p
    let r := afterMask (p ∘ σ) u
    have hr := (sorted_move_iff_mask (Tuple.antitone_sortDesc p)).mpr ⟨u, hu, rfl⟩
    let q := r ∘ σ.symm
    obtain ⟨hb, hlo, hhi⟩ := mem_princessRoses_moves_iff.mp hr.1
    have hm : q ∈ (princessRoses p).moves p := by
      refine mem_princessRoses_moves_iff.mpr ⟨fun i => ?_, ?_⟩
      · have hbi := hb (σ.symm i)
        change r (σ.symm i) ≤ p (σ (σ.symm i)) ∧
          p (σ (σ.symm i)) ≤ r (σ.symm i) + 1 at hbi
        simpa only [q, Function.comp_apply, Equiv.apply_symm_apply] using hbi
      · dsimp only [q, Function.comp_apply]
        rw [Equiv.sum_comp σ.symm r, ← Equiv.sum_comp σ p]
        exact ⟨hlo, hhi⟩
    have hsort : q ∘ σ = r := by ext i; simp [q, σ]
    have hsortq : q ∘ Tuple.sortDesc q = r :=
      (Tuple.unique_antitone (Tuple.antitone_sortDesc q) (hsort.symm ▸ hr.2)).trans hsort
    exact h q hm ((equiv_zero_iff_sorted_pattern q).mpr (hsortq.symm ▸ hv))
  · intro h q hq heq
    obtain ⟨hb, hlo, hhi⟩ := mem_princessRoses_moves_iff.mp hq
    obtain ⟨σ, hs, ht⟩ := exists_antitone_comp_perm_of_le_add_one hb
    have hpσ := Tuple.unique_antitone hs (Tuple.antitone_sortDesc p)
    have hqσ := Tuple.unique_antitone ht (Tuple.antitone_sortDesc q)
    have hm : q ∘ σ ∈ (princessRoses (p ∘ σ)).moves (p ∘ σ) := by
      refine mem_princessRoses_moves_iff.mpr ⟨fun i => hb (σ i), ?_⟩
      simp only [Function.comp_apply, Equiv.sum_comp]
      exact ⟨hlo, hhi⟩
    rw [hpσ] at hm
    obtain ⟨u, hu, he⟩ := (sorted_move_iff_mask (Tuple.antitone_sortDesc p)).mp ⟨hm, ht⟩
    have hv := (equiv_zero_iff_sorted_pattern q).mp heq
    exact h ⟨u, hu, he ▸ (hqσ.symm ▸ hv)⟩
termination_by ∑ i, p i
decreasing_by
  · exact (mem_princessRoses_moves_iff.mp hm).2.1
  · exact (mem_princessRoses_moves_iff.mp hq).2.1

/-- **Lim's theorem on five-pile P&R.** Let $a \ge b \ge c \ge d \ge e$ be natural numbers. The
Princess and the Roses position $(a, b, c, d, e)$ is a P-position if and only if the parities of
$a, b, c, d, e$ are, in this order, (even, even, even, even, even), (odd, odd, odd, even, even),
(even, odd, odd, odd, odd) or (odd, even, even, odd, odd).

Positions with fewer piles are the cases with trailing zero piles.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Theorem 7 (`integers-2026-G4-thm-7`). -/
public theorem princessRoses_five_piles_isP_iff (a b c d e : ℕ) (hab : b ≤ a)
    (hbc : c ≤ b) (hcd : d ≤ c) (hde : e ≤ d) :
    IsP (princessRoses ![a, b, c, d, e]) (princessRoses ![a, b, c, d, e]).start ↔
      (Even a ∧ Even b ∧ Even c ∧ Even d ∧ Even e) ∨
        (Odd a ∧ Odd b ∧ Odd c ∧ Even d ∧ Even e) ∨
        (Even a ∧ Odd b ∧ Odd c ∧ Odd d ∧ Odd e) ∨
        (Odd a ∧ Even b ∧ Even c ∧ Odd d ∧ Odd e) := by
  let p : Fin 5 → ℕ := ![a, b, c, d, e]
  have hs : Antitone p := by
    rw [Fin.antitone_iff_succ_le]
    intro i
    fin_cases i
    · exact hab
    · exact hbc
    · exact hcd
    · exact hde
  have hself : Antitone (p ∘ _root_.Equiv.refl (Fin 5)) := hs
  have hsort : p ∘ Tuple.sortDesc p = p :=
    Tuple.unique_antitone (Tuple.antitone_sortDesc p) hself
  obtain ⟨n, hn⟩ := sprague_grundy (princessRoses p)
  refine (isP_start_iff_of_equiv_nimHeap _ _ hn).trans ?_
  have hzero : n = 0 ↔ Equiv (princessRoses p) (nimHeap 0) := by
    constructor
    · rintro rfl
      exact hn
    · intro h
      by_contra hn₀
      obtain ⟨q, hq, hzero⟩ := (spragueGrundyValue_eq_mex_options _ _ hn).2 0 (by omega)
      exact (spragueGrundyValue_eq_mex_options _ _ h).1 q hq hzero
  rw [hzero, equiv_zero_iff_sorted_pattern, hsort]
  simp [fivePattern, p, Nat.even_iff, Nat.odd_iff]

end MetaMathlibExt
