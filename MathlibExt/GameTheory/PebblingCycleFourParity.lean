/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ImpartialPebblingGame
import Mathlib.Tactic.FinCases

/-!
# Parity and mod-four replies in $(2:1)$-pebbling on $C_4$

In the closed union of the two mod-three patterns from Theorem 16, the parity of the
remaining number of pebbles determines the outcome. For Theorem 17, a reply that restores
equal residues at opposite vertices yields a P-position by induction. For Theorem 19, an
AABC position admits a single move into that P-position class.
-/

namespace MetaMathlibExt

open SpragueGrundy

private theorem cycleFour_move_total {a b : Fin 4 → ℕ}
    (hb : b ∈ pebblingMoves (SimpleGraph.cycleGraph 4) 1 a) :
    (∑ i, b i) + 1 = ∑ i, a i := by
  obtain ⟨i, j, hij, hi, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hb
  exact sum_pebblingStep_add_one 1 a hij.ne hi

-- If there is no source pile, every count is zero or one and the total is at most four.
-- Checking those 16 distributions suffices: the ones in the two pattern classes have even total.
private theorem cycleFour_has_move_of_not_even (a : Fin 4 → ℕ)
    (ha : C4PatternAABBHat a ∨ C4PatternABAC a) (hodd : ¬ Even (∑ i, a i)) :
    ∃ b, b ∈ pebblingMoves (SimpleGraph.cycleGraph 4) 1 a := by
  by_cases h : ∃ i, 2 ≤ a i
  · obtain ⟨i, hi⟩ := h
    have adj : ∀ i : Fin 4, (SimpleGraph.cycleGraph 4).Adj i (i + 1) := by decide
    exact ⟨_, (mem_pebblingMoves _ _ _ _).2 ⟨i, i + 1, adj i, hi, rfl⟩⟩
  · have hsmall (i : Fin 4) : a i < 2 := Nat.lt_of_not_ge fun hi => h ⟨i, hi⟩
    let p (i : Fin 4) : Fin 2 := ⟨a i, hsmall i⟩
    have finite : ∀ p : Fin 4 → Fin 2,
        C4PatternAABBHat (fun i => (p i).val) ∨ C4PatternABAC (fun i => (p i).val) →
          (∑ i, (p i).val) % 2 = 0 := by
      unfold C4PatternAABBHat C4PatternABAC
      decide
    exact (hodd (Nat.even_iff.mpr (finite p ha))).elim

/-- **Parity decides $(2:1)$-pebbling on $C_4$ in $\hat X_{aabb} \cup X_{abac}$.** Consider the
$(2:1)$-pebbling game on the cycle $C_4$ with vertices $v_0, v_1, v_2, v_3$, where $v_i$ is
adjacent to $v_{i \pm 1}$ (indices mod $4$), and let $a = (a_0, a_1, a_2, a_3)$ be a position
with $a_i$ pebbles on $v_i$. Suppose that $a$ lies in $\hat X_{aabb} \cup X_{abac}$, where
$\hat X_{aabb}$ means that for some $i \in \{0, 1\}$, $a_i \equiv a_{i+1}$ and
$a_{i+2} \equiv a_{i-1} \pmod 3$, and $X_{abac}$ means that for some $i \in \{0, 1\}$,
$a_i \equiv a_{i+2} \pmod 3$ and $a_i$, $a_{i+1}$, $a_{i-1}$ are pairwise incongruent mod $3$.
Then $a$ is a P-position if and only if $a_0 + a_1 + a_2 + a_3$ is even.

Source: Barker, DeStefano, Fiorini, Gohn, Miller, Roeder, and Wong, *Generalized Impartial
Two-player Pebbling Games on `K_3` and `C_4`*, Journal of Integer Sequences 27 (2024),
Article 24.5.8, Theorem 16. -/
public theorem pebbling_cycleFour_isP_iff_even (a : Fin 4 → ℕ)
    (ha : C4PatternAABBHat a ∨ C4PatternABAC a) :
    IsP (pebblingGame (SimpleGraph.cycleGraph 4) 1) a ↔ Even (∑ i, a i) := by
  suffices aux : ∀ n (p : Fin 4 → ℕ), (∑ i, p i) = n →
      (C4PatternAABBHat p ∨ C4PatternABAC p) →
      (IsP (pebblingGame (SimpleGraph.cycleGraph 4) 1) p ↔ Even (∑ i, p i)) from
    aux _ a rfl ha
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hp hpattern
    have option (q : Fin 4 → ℕ) (hq : q ∈ pebblingMoves (SimpleGraph.cycleGraph 4) 1 p) :
        IsP (pebblingGame (SimpleGraph.cycleGraph 4) 1) q ↔ ¬ Even (∑ i, p i) := by
      have htotal := cycleFour_move_total hq
      rw [ih (∑ i, q i) (by omega) q rfl ((c4Pattern_closed_under_moves p q hq).1 hpattern)]
      simp only [Nat.even_iff]
      omega
    constructor
    · intro hP
      by_contra hodd
      obtain ⟨q, hq⟩ := cycleFour_has_move_of_not_even p hpattern hodd
      exact (isP_iff (pebblingGame (SimpleGraph.cycleGraph 4) 1) p).1 hP q hq
        ((option q hq).2 hodd)
    · intro heven
      refine (isP_iff (pebblingGame (SimpleGraph.cycleGraph 4) 1) p).2 fun q hq hP => ?_
      exact (option q hq).1 hP heven

-- The endpoints of any edge represent the two opposite pairs, in some order.
private theorem c4ModFour_iff_adjacent (a : Fin 4 → ℕ) (i j : Fin 4)
    (hij : (SimpleGraph.cycleGraph 4).Adj i j) :
    C4ModFourABABHat a ↔ (a i ≡ a (i + 2) [MOD 4]) ∧ (a j ≡ a (j + 2) [MOD 4]) := by
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  all_goals
    constructor <;> intro h <;> constructor <;>
      first | exact h.1 | exact h.2 | exact h.1.symm | exact h.2.symm

private theorem cycleFour_modFour_reply {a b : Fin 4 → ℕ} (ha : C4ModFourABABHat a)
    (hb : b ∈ pebblingMoves (SimpleGraph.cycleGraph 4) 1 a) :
    ∃ c ∈ pebblingMoves (SimpleGraph.cycleGraph 4) 1 b, C4ModFourABABHat c := by
  obtain ⟨i, j, hij, hi, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hb
  have geometry : ∀ i j : Fin 4, (SimpleGraph.cycleGraph 4).Adj i j →
      (SimpleGraph.cycleGraph 4).Adj i (j + 2) ∧
      (SimpleGraph.cycleGraph 4).Adj (i + 2) (j + 2) ∧
      i + 2 ≠ i ∧ i + 2 ≠ j ∧ j + 2 ≠ j := by decide
  obtain ⟨hsame, hopp, hii, hij', hjj⟩ := geometry i j hij
  have ⟨his, hjs⟩ := (c4ModFour_iff_adjacent a i j hij).1 ha
  by_cases hlarge : 4 ≤ a i
  · -- Use the same source; it loses four pebbles in total.
    have hlegal : 2 ≤ pebblingStep 1 a i j i := by
      simp [pebblingStep_apply, hij.ne]
      omega
    refine ⟨_, (mem_pebblingMoves _ _ _ _).2 ⟨i, j + 2, hsame, hlegal, rfl⟩,
      (c4ModFour_iff_adjacent _ i j hij).2 ⟨?_, ?_⟩⟩
    · simp [pebblingStep_apply, hij.ne, hsame.ne, hopp.ne, hii, hij', Nat.ModEq] at his ⊢
      omega
    · simp [pebblingStep_apply, hjj, hjj.symm, hij.ne.symm, hsame.ne.symm, Nat.ModEq] at hjs ⊢
      omega
  · -- With two or three at the source, its opposite has at least two by congruence.
    have hlegal : 2 ≤ pebblingStep 1 a i j (i + 2) := by
      simp [pebblingStep_apply, hii, hij']
      change a i % 4 = a (i + 2) % 4 at his
      omega
    refine ⟨_, (mem_pebblingMoves _ _ _ _).2 ⟨i + 2, j + 2, hopp, hlegal, rfl⟩,
      (c4ModFour_iff_adjacent _ i j hij).2 ⟨?_, ?_⟩⟩
    · simp [pebblingStep_apply, hij.ne, hsame.ne, hopp.ne, hii, hii.symm, hij', Nat.ModEq]
        at his hlegal ⊢
      omega
    · simp [pebblingStep_apply, hjj, hjj.symm, hij'.symm, hsame.ne.symm, Nat.ModEq] at hjs ⊢
      omega

/-- **Positions in $\hat Y_{abab}$ are P-positions of $(2:1)$-pebbling on $C_4$.** Consider the
$(2:1)$-pebbling game on the cycle $C_4$ with vertices $v_0, v_1, v_2, v_3$, where $v_i$ is
adjacent to $v_{i \pm 1}$ (indices mod $4$). Every position $a = (a_0, a_1, a_2, a_3)$, with
$a_i$ pebbles on $v_i$, that lies in $\hat Y_{abab}$, that is, with $a_0 \equiv a_2$ and
$a_1 \equiv a_3 \pmod 4$, is a P-position.

The paper's sets range over positive totals; this statement also covers the empty position,
which lies in $\hat Y_{abab}$ and is a P-position because no move is possible from it.

Source: Barker, DeStefano, Fiorini, Gohn, Miller, Roeder, and Wong, *Generalized Impartial
Two-player Pebbling Games on `K_3` and `C_4`*, Journal of Integer Sequences 27 (2024),
Article 24.5.8, Theorem 17. -/
public theorem pebbling_cycleFour_isP_of_modFourABABHat (a : Fin 4 → ℕ)
    (ha : C4ModFourABABHat a) : IsP (pebblingGame (SimpleGraph.cycleGraph 4) 1) a := by
  suffices aux : ∀ n (p : Fin 4 → ℕ), (∑ i, p i) = n → C4ModFourABABHat p →
      IsP (pebblingGame (SimpleGraph.cycleGraph 4) 1) p from aux _ a rfl ha
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hp hpattern
    refine (isP_iff (pebblingGame (SimpleGraph.cycleGraph 4) 1) p).2 fun q hq hqP => ?_
    obtain ⟨r, hr, hrpattern⟩ := cycleFour_modFour_reply hpattern hq
    have hqtotal := cycleFour_move_total hq
    have hrtotal := cycleFour_move_total hr
    exact (isP_iff (pebblingGame (SimpleGraph.cycleGraph 4) 1) q).1 hqP r hr
      (ih (∑ i, r i) (by omega) r rfl hrpattern)

/-- **Positions in $Y_{aabc}$ are N-positions of $(2:1)$-pebbling on $C_4$.** Consider the
$(2:1)$-pebbling game on the cycle $C_4$ with vertices $v_0, v_1, v_2, v_3$, where $v_i$ is
adjacent to $v_{i \pm 1}$ (indices mod $4$). Let $a = (a_0, a_1, a_2, a_3)$ be a position, with
$a_i$ pebbles on $v_i$, that lies in $Y_{aabc}$: for some $i$, $a_{i+2} \equiv a_i + 2$ and
$a_{i+1} \equiv a_{i-1} + 1 \pmod 4$. Then $a$ is an N-position, that is, not a P-position.

Source: Barker, DeStefano, Fiorini, Gohn, Miller, Roeder, and Wong, *Generalized Impartial
Two-player Pebbling Games on `K_3` and `C_4`*, Journal of Integer Sequences 27 (2024),
Article 24.5.8, Theorem 19. -/
public theorem pebbling_cycleFour_isN_of_modFourAABC (a : Fin 4 → ℕ)
    (ha : C4ModFourAABC a) : ¬ IsP (pebblingGame (SimpleGraph.cycleGraph 4) 1) a := by
  obtain ⟨i, htwo, hone⟩ := ha
  -- Send to i - 1 from whichever of i and i + 2 can spare two pebbles.
  have geometry : ∀ i : Fin 4, (SimpleGraph.cycleGraph 4).Adj i (i - 1) ∧
      (SimpleGraph.cycleGraph 4).Adj (i + 2) (i - 1) ∧
      i - 1 + 2 = i + 1 ∧ i + 2 + 2 = i := by decide
  obtain ⟨hadj, hadj', hnext, hopp⟩ := geometry i
  obtain ⟨s, hs, hlegal, hmatch⟩ : ∃ s : Fin 4, (SimpleGraph.cycleGraph 4).Adj s (i - 1) ∧
      2 ≤ a s ∧ a s - 2 ≡ a (s + 2) [MOD 4] := by
    unfold Nat.ModEq at htwo ⊢
    by_cases h : 2 ≤ a i
    · exact ⟨i, hadj, h, by omega⟩
    · exact ⟨i + 2, hadj', by omega, by rw [hopp]; omega⟩
  -- The move equalizes residues on both opposite pairs, reaching a P-position.
  let t := i - 1
  change (SimpleGraph.cycleGraph 4).Adj s t at hs
  have disjoint : ∀ s t : Fin 4, (SimpleGraph.cycleGraph 4).Adj s t →
      s + 2 ≠ s ∧ s + 2 ≠ t ∧ t + 2 ≠ s ∧ t + 2 ≠ t := by decide
  obtain ⟨hss, hst, hts, htt⟩ := disjoint s t hs
  intro hP
  apply (isP_iff _ _).1 hP (pebblingStep 1 a s t)
    ((mem_pebblingMoves _ _ _ _).2 ⟨s, t, hs, hlegal, rfl⟩)
  apply pebbling_cycleFour_isP_of_modFourABABHat
  apply (c4ModFour_iff_adjacent _ s t hs).2
  constructor
  · simpa [pebblingStep_apply, hs.ne, hss, hst] using hmatch
  · have hrecv : a t + 1 ≡ a (t + 2) [MOD 4] := by simpa only [t, hnext] using hone.symm
    simpa [pebblingStep_apply, hts, htt] using hrecv

end MetaMathlibExt
