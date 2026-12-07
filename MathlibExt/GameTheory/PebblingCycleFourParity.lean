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
AABC position admits a single move into that P-position class. For Theorem 18, every
move from the specified ABAC class admits a reply into the same class. For Theorem 20, a
position in one of the other three mod-three patterns, with even total and outside the class
of Theorem 17, admits a single move into the P-position class of Theorem 18.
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

-- In an edge frame (s,t,s+2,t+2), either opposite pair can witness ABAC.
-- The two possible orientations of the other pair give exactly unequal parity.
private def abacFrame (x y z w : ℕ) : Prop :=
  (x % 4 = z % 4 ∧ y % 2 ≠ w % 2) ∨ (x % 2 ≠ z % 2 ∧ y % 4 = w % 4)

private theorem abacFrame_iff (p : Fin 4 → ℕ) (s t : Fin 4)
    (he : (SimpleGraph.cycleGraph 4).Adj s t) :
    C4ModFourABACHat p ↔ abacFrame (p s) (p t) (p (s + 2)) (p (t + 2)) := by
  have finite : ∀ (r : Fin 4 → Fin 4) (i j : Fin 4), (SimpleGraph.cycleGraph 4).Adj i j →
      (C4ModFourABACHat (fun v => (r v).val) ↔
        abacFrame (r i).val (r j).val (r (i + 2)).val (r (j + 2)).val) := by
    -- Separate the eight edge frames before checking the four residues.
    intro r i j he'
    fin_cases i <;> fin_cases j <;> try exact absurd he' (by decide)
    all_goals
      clear he'
      revert r
      unfold C4ModFourABACHat Nat.ModEq abacFrame
      decide +kernel
  have h := finite (fun v => Fin.ofNat 4 (p v)) s t he
  have parity (n : ℕ) : n % 4 % 2 = n % 2 := by omega
  simpa only [C4ModFourABACHat, Nat.ModEq, abacFrame, Fin.val_ofNat, Nat.mod_mod,
    Nat.mod_add_mod, parity] using h

private abbrev abacClasses (p : Fin 4 → ℕ) : Prop :=
  C4PatternABAB p ∨ C4PatternAABC p ∨ C4PatternAAAB p

-- The exceptional source pairs (2,1) and (3,0) cannot have two empty neighboring piles:
-- none of the rotations of (2,0,1,0) or (3,0,0,0) lies in the mod-three classes.
private theorem neighbors_nonempty {p : Fin 4 → ℕ} {s t : Fin 4}
    (he : (SimpleGraph.cycleGraph 4).Adj s t) (hX : abacClasses p)
    (hs : p s = 2 ∧ p (s + 2) = 1 ∨ p s = 3 ∧ p (s + 2) = 0) :
    p t ≠ 0 ∨ p (t + 2) ≠ 0 := by
  by_contra! hz
  let bad (s : Fin 4) (x z : ℕ) (v : Fin 4) := if v = s then x else if v = s + 2 then z else 0
  have excluded : ∀ i : Fin 4, ¬ abacClasses (bad i 2 1) ∧ ¬ abacClasses (bad i 3 0) := by
    unfold abacClasses C4PatternABAB C4PatternAABC C4PatternAAAB
    decide +revert
  have cover : ∀ i j v : Fin 4, (SimpleGraph.cycleGraph 4).Adj i j →
      v = i ∨ v = i + 2 ∨ v = j ∨ v = j + 2 := by decide
  have ne : ∀ i : Fin 4, i + 2 ≠ i := by decide
  have hp : p = bad s (p s) (p (s + 2)) := by
    funext v
    by_cases h : v = s
    · simp [bad, h]
    by_cases h' : v = s + 2
    · simp [bad, h', ne]
    obtain heq | heq := ((cover s t v he).resolve_left h).resolve_left h'
    · simpa [bad, h, h'] using heq ▸ hz.1
    · simpa [bad, h, h'] using heq ▸ hz.2
  rw [hp] at hX
  rcases hs with h | h
  · exact (excluded s).1 (by simpa only [h.1, h.2] using hX)
  · exact (excluded s).2 (by simpa only [h.1, h.2] using hX)

-- Theorem 18: every move out of the ABAC class has a legal reply back into it.
private theorem abac_reply {p q : Fin 4 → ℕ} (hX : abacClasses p) (hY : C4ModFourABACHat p)
    (hq : q ∈ pebblingMoves (SimpleGraph.cycleGraph 4) 1 p) :
    ∃ r ∈ pebblingMoves (SimpleGraph.cycleGraph 4) 1 q, C4ModFourABACHat r := by
  obtain ⟨s, t, he, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hq
  have geometry : ∀ s t : Fin 4, (SimpleGraph.cycleGraph 4).Adj s t →
      (SimpleGraph.cycleGraph 4).Adj s (t + 2) ∧ (SimpleGraph.cycleGraph 4).Adj (s + 2) t ∧
      (SimpleGraph.cycleGraph 4).Adj (s + 2) (t + 2) ∧ s ≠ s + 2 ∧ t ≠ t + 2 := by decide
  obtain ⟨h03, h21, h23, h02, h13⟩ := geometry s t he
  let q := pebblingStep 1 p s t
  have move (i j : Fin 4) (hij : (SimpleGraph.cycleGraph 4).Adj i j) (hi : 2 ≤ q i)
      (h : let r := pebblingStep 1 q i j
           abacFrame (r s) (r t) (r (s + 2)) (r (t + 2))) :
      ∃ r ∈ pebblingMoves (SimpleGraph.cycleGraph 4) 1 q, C4ModFourABACHat r :=
    ⟨_, (mem_pebblingMoves _ _ _ _).2 ⟨i, j, hij, hi, rfl⟩, (abacFrame_iff _ s t he).2 h⟩
  have frame := (abacFrame_iff p s t he).1 hY
  change 2 ≤ p s at hs
  -- Send to the opposite receiver from the original or opposite source whenever possible.
  by_cases hlarge : 4 ≤ p s
  · apply move s (t + 2) h03
    · simp [q, pebblingStep_apply, he.ne]; omega
    · unfold abacFrame at frame ⊢
      simp [q, pebblingStep_apply, he.ne, he.ne.symm, h02.symm, h03.ne, h03.ne.symm,
        h13, h13.symm, h21.ne, h23.ne]; omega
  by_cases hopp : 2 ≤ p (s + 2)
  · apply move (s + 2) (t + 2) h23
    · simpa [q, pebblingStep_apply, h02.symm, h21.ne] using hopp
    · unfold abacFrame at frame ⊢
      simp [q, pebblingStep_apply, he.ne, h02, h02.symm, h03.ne, h03.ne.symm,
        h13, h13.symm, h21.ne, h21.ne.symm, h23.ne]; omega
  -- The small source and its opposite are now (2,1) or (3,0). The neighbors agree mod four.
  have small : p s = 2 ∧ p (s + 2) = 1 ∨ p s = 3 ∧ p (s + 2) = 0 := by
    unfold abacFrame at frame
    omega
  have hn := neighbors_nonempty he hX small
  -- In both exceptional cases, add the reply pebble to the smaller of the two depleted piles.
  let d := if p s = 2 then s else s + 2
  have adj₁ : (SimpleGraph.cycleGraph 4).Adj t d := by
    dsimp [d]; split <;> first | exact he.symm | exact h21.symm
  have adj₃ : (SimpleGraph.cycleGraph 4).Adj (t + 2) d := by
    dsimp [d]; split <;> first | exact h03.symm | exact h23.symm
  by_cases ht : 0 < p t
  · apply move t d adj₁
    · simp [q, pebblingStep_apply]; omega
    · unfold abacFrame at frame ⊢
      rcases small with h | h <;>
        simp [d, q, h.1, h.2, pebblingStep_apply, he.ne, he.ne.symm, h02, h02.symm,
          h03.ne.symm, h13.symm, h21.ne, h21.ne.symm, h23.ne.symm] <;> omega
  · apply move (t + 2) d adj₃
    · simp [q, pebblingStep_apply, h13.symm, h03.ne.symm]
      unfold abacFrame at frame
      omega
    · unfold abacFrame at frame ⊢
      rcases small with h | h <;>
        simp [d, q, h.1, h.2, pebblingStep_apply, he.ne, he.ne.symm, h02, h02.symm,
          h03.ne, h03.ne.symm, h13, h13.symm, h21.ne, h21.ne.symm, h23.ne, h23.ne.symm] <;> omega

/-- **Positions in $(X_{abab} \cup X_{aabc} \cup X_{aaab}) \cap \hat Y_{abac}$ are P-positions
of $(2:1)$-pebbling on $C_4$.** Consider the
$(2:1)$-pebbling game on the cycle $C_4$ with vertices $v_0, v_1, v_2, v_3$, where $v_i$ is
adjacent to $v_{i \pm 1}$ (indices mod $4$), and let $a = (a_0, a_1, a_2, a_3)$ be a position
with $a_i$ pebbles on $v_i$. Suppose that $a$ lies in $X_{abab} \cup X_{aabc} \cup X_{aaab}$,
where $X_{abab}$ means $a_0 \equiv a_2$, $a_1 \equiv a_3$ and $a_0 \not\equiv a_1 \pmod 3$;
$X_{aabc}$ means that for some $i$, $a_i \equiv a_{i+1} \pmod 3$ and $a_i$, $a_{i+2}$, $a_{i-1}$
are pairwise incongruent mod $3$; and $X_{aaab}$ means that for some $i$,
$a_i \equiv a_{i+1} \equiv a_{i+2} \not\equiv a_{i-1} \pmod 3$. Suppose also that $a$ lies in
$\hat Y_{abac}$: for some $i$, $a_i \equiv a_{i+2}$ and $a_{i+1} \equiv a_{i-1} + 1 \pmod 4$.
Then $a$ is a P-position.

Source: Barker, DeStefano, Fiorini, Gohn, Miller, Roeder, and Wong, *Generalized Impartial
Two-player Pebbling Games on `K_3` and `C_4`*, Journal of Integer Sequences 27 (2024),
Article 24.5.8, Theorem 18. -/
public theorem pebbling_cycleFour_isP_of_modFourABACHat (a : Fin 4 → ℕ)
    (hX : C4PatternABAB a ∨ C4PatternAABC a ∨ C4PatternAAAB a) (hY : C4ModFourABACHat a) :
    IsP (pebblingGame (SimpleGraph.cycleGraph 4) 1) a := by
  suffices aux : ∀ n (p : Fin 4 → ℕ), (∑ i, p i) = n → abacClasses p → C4ModFourABACHat p →
      IsP (pebblingGame (SimpleGraph.cycleGraph 4) 1) p from aux _ a rfl hX hY
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hp hx hy
    refine (isP_iff _ _).2 fun q hq hP => ?_
    obtain ⟨r, hr, hry⟩ := abac_reply hx hy hq
    have closed {u v : Fin 4 → ℕ} (hu : abacClasses u)
        (hv : v ∈ pebblingMoves (SimpleGraph.cycleGraph 4) 1 u) : abacClasses v := by
      have h := (c4Pattern_closed_under_moves u v hv).2
      unfold abacClasses at hu ⊢
      tauto
    have hqtotal := cycleFour_move_total hq
    have hrtotal := cycleFour_move_total hr
    exact (isP_iff _ _).1 hP r hr (ih (∑ i, r i) (by omega) r rfl (closed (closed hx hq) hr) hry)

-- If every pile holds at most one pebble, there are 16 positions; each one in the three classes
-- with even total lies in Ŷ_abab.
private theorem exists_two_le_of_modFourABABHatCompl {a : Fin 4 → ℕ} (hX : abacClasses a)
    (hY : C4ModFourABABHatCompl a) : ∃ i, 2 ≤ a i := by
  by_contra! h
  let p (i : Fin 4) : Fin 2 := ⟨a i, h i⟩
  have finite : ∀ p : Fin 4 → Fin 2, abacClasses (fun i => (p i).val) →
      (∑ i, (p i).val) % 2 = 0 → C4ModFourABABHat (fun i => (p i).val) := by
    unfold abacClasses C4PatternABAB C4PatternAABC C4PatternAAAB C4ModFourABABHat
    decide
  exact hY.2 (finite p hX (Nat.even_iff.mp hY.1))

-- Theorem 20: from a position with even total outside Ŷ_abab and a pile of at least two, some
-- move reaches Ŷ_abac, stated in the frame `(s, t, s + 2, t + 2)` of its edge (`abacFrame_iff`).
private theorem exists_move_of_modFourABABHatCompl {a : Fin 4 → ℕ}
    (hY : C4ModFourABABHatCompl a) (h2 : ∃ i, 2 ≤ a i) :
    ∃ s t : Fin 4, (SimpleGraph.cycleGraph 4).Adj s t ∧ 2 ≤ a s ∧
      abacFrame (a s - 2) (a t + 1) (a (s + 2)) (a (t + 2)) := by
  obtain ⟨heven, hnot⟩ := hY
  simp only [C4ModFourABABHat, Nat.ModEq, Fin.sum_univ_four, Nat.even_iff] at heven hnot
  unfold abacFrame
  by_cases hpar : a 0 % 2 = a 2 % 2
  · -- Both opposite pairs differ by even amounts, one of them by two modulo four, so one of its
    -- piles holds at least two. A move from that pile takes two pebbles from it, so its pair then
    -- agrees modulo four, and adds one to the other pair, which then differs by an odd amount.
    by_cases h02 : a 0 % 4 = a 2 % 4
    · by_cases h1 : 2 ≤ a 1
      · refine ⟨1, 0, by decide, h1, .inl ⟨?_, ?_⟩⟩ <;> simp only [Fin.reduceAdd] <;> omega
      · refine ⟨3, 0, by decide, by omega, .inl ⟨?_, ?_⟩⟩ <;> simp only [Fin.reduceAdd] <;> omega
    · by_cases h0 : 2 ≤ a 0
      · refine ⟨0, 1, by decide, h0, .inl ⟨?_, ?_⟩⟩ <;> simp only [Fin.reduceAdd] <;> omega
      · refine ⟨2, 1, by decide, by omega, .inl ⟨?_, ?_⟩⟩ <;> simp only [Fin.reduceAdd] <;> omega
  · -- Both pairs differ by odd amounts. A pile of at least two sends to whichever neighbor is one
    -- less than its opposite modulo four: that pair then agrees modulo four, and the source pair
    -- still differs by an odd amount.
    obtain ⟨i, hi⟩ := h2
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi
    · by_cases h : (a 1 + 1) % 4 = a 3 % 4
      · refine ⟨0, 1, by decide, hi, .inr ⟨?_, ?_⟩⟩ <;> simp only [Fin.reduceAdd] <;> omega
      · refine ⟨0, 3, by decide, hi, .inr ⟨?_, ?_⟩⟩ <;> simp only [Fin.reduceAdd] <;> omega
    · by_cases h : (a 0 + 1) % 4 = a 2 % 4
      · refine ⟨1, 0, by decide, hi, .inr ⟨?_, ?_⟩⟩ <;> simp only [Fin.reduceAdd] <;> omega
      · refine ⟨1, 2, by decide, hi, .inr ⟨?_, ?_⟩⟩ <;> simp only [Fin.reduceAdd] <;> omega
    · by_cases h : (a 1 + 1) % 4 = a 3 % 4
      · refine ⟨2, 1, by decide, hi, .inr ⟨?_, ?_⟩⟩ <;> simp only [Fin.reduceAdd] <;> omega
      · refine ⟨2, 3, by decide, hi, .inr ⟨?_, ?_⟩⟩ <;> simp only [Fin.reduceAdd] <;> omega
    · by_cases h : (a 0 + 1) % 4 = a 2 % 4
      · refine ⟨3, 0, by decide, hi, .inr ⟨?_, ?_⟩⟩ <;> simp only [Fin.reduceAdd] <;> omega
      · refine ⟨3, 2, by decide, hi, .inr ⟨?_, ?_⟩⟩ <;> simp only [Fin.reduceAdd] <;> omega

/-- **Positions in $(X_{abab} \cup X_{aabc} \cup X_{aaab}) \cap (\hat Y_{abab})^c$ are
N-positions of $(2:1)$-pebbling on $C_4$.** Consider the
$(2:1)$-pebbling game on the cycle $C_4$ with vertices $v_0, v_1, v_2, v_3$, where $v_i$ is
adjacent to $v_{i \pm 1}$ (indices mod $4$), and let $a = (a_0, a_1, a_2, a_3)$ be a position
with $a_i$ pebbles on $v_i$. Suppose that $a$ lies in $X_{abab} \cup X_{aabc} \cup X_{aaab}$,
where $X_{abab}$ means $a_0 \equiv a_2$, $a_1 \equiv a_3$ and $a_0 \not\equiv a_1 \pmod 3$;
$X_{aabc}$ means that for some $i$, $a_i \equiv a_{i+1} \pmod 3$ and $a_i$, $a_{i+2}$, $a_{i-1}$
are pairwise incongruent mod $3$; and $X_{aaab}$ means that for some $i$,
$a_i \equiv a_{i+1} \equiv a_{i+2} \not\equiv a_{i-1} \pmod 3$. Suppose also that $a$ lies in
$(\hat Y_{abab})^c$: the total $a_0 + a_1 + a_2 + a_3$ is even, and it is not the case that both
$a_0 \equiv a_2$ and $a_1 \equiv a_3 \pmod 4$. Then $a$ is an N-position, that is, not a
P-position.

Source: Barker, DeStefano, Fiorini, Gohn, Miller, Roeder, and Wong, *Generalized Impartial
Two-player Pebbling Games on `K_3` and `C_4`*, Journal of Integer Sequences 27 (2024),
Article 24.5.8, Theorem 20. -/
public theorem pebbling_cycleFour_isN_of_modFourABABHatCompl (a : Fin 4 → ℕ)
    (hX : C4PatternABAB a ∨ C4PatternAABC a ∨ C4PatternAAAB a)
    (hY : C4ModFourABABHatCompl a) : ¬ IsP (pebblingGame (SimpleGraph.cycleGraph 4) 1) a := by
  obtain ⟨s, t, hs, hlegal, hframe⟩ :=
    exists_move_of_modFourABABHatCompl hY (exists_two_le_of_modFourABABHatCompl hX hY)
  have disjoint : ∀ s t : Fin 4, (SimpleGraph.cycleGraph 4).Adj s t →
      s + 2 ≠ s ∧ s + 2 ≠ t ∧ t + 2 ≠ s ∧ t + 2 ≠ t := by decide
  obtain ⟨hss, hst, hts, htt⟩ := disjoint s t hs
  have hmove : pebblingStep 1 a s t ∈ pebblingMoves (SimpleGraph.cycleGraph 4) 1 a :=
    (mem_pebblingMoves _ _ _ _).2 ⟨s, t, hs, hlegal, rfl⟩
  -- The position after the move stays in the three classes (Lemma 15) and lies in Ŷ_abac, so
  -- it is a P-position by Theorem 18.
  intro hP
  apply (isP_iff _ _).1 hP _ hmove
  apply pebbling_cycleFour_isP_of_modFourABACHat
  · have h := (c4Pattern_closed_under_moves a _ hmove).2 (by tauto)
    tauto
  · apply (abacFrame_iff _ s t hs).2
    simpa [pebblingStep_apply, hs.ne, hss, hst, hts, htt] using hframe

end MetaMathlibExt
