/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.CubeNim
import Mathlib.Tactic.FinCases

/-! # P-positions of slow rotation Nim on a cube

Use the parities of the minimum and maximum counts of each opposite pair, so the invariant
is defined even when a move reverses the order of two faces. A move fixes at least one pair.
-/

namespace MetaMathlibExt

private def lowFace (i : Fin 3) : Fin 6 := i.castLE (by decide)
private def highFace (i : Fin 3) : Fin 6 := i.natAdd 3

private def pairParity (a b : ℕ) : ℕ × ℕ := (min a b % 2, max a b % 2)

private def parityAt (p : Fin 6 → ℕ) (i : Fin 3) : ℕ × ℕ :=
  pairParity (p (lowFace i)) (p (highFace i))

private def balanced (p : Fin 6 → ℕ) : Prop := ∀ i : Fin 3, parityAt p i = parityAt p 0

private theorem pairParity_comm (a b : ℕ) : pairParity a b = pairParity b a := by
  simp only [pairParity, min_comm, max_comm]

private theorem pairParity_eq_of_le {a b : ℕ} (h : a ≤ b) : pairParity a b = (a % 2, b % 2) := by
  simp only [pairParity, min_eq_left h, max_eq_right h]

private theorem rotation_iff_fixed_pair (p q : Fin 6 → ℕ) : CubeRotationMove p q ↔
    q ≤ p ∧ q ≠ p ∧ ∃ i : Fin 3, q (lowFace i) = p (lowFace i) ∧
      q (highFace i) = p (highFace i) := by
  constructor
  · rintro ⟨i, j, hij, hle, hne, hf⟩
    refine ⟨hle, hne, ?_⟩
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨2, hf 2 (by decide) (by decide) (by decide) (by decide),
        hf 5 (by decide) (by decide) (by decide) (by decide)⟩
    · exact ⟨1, hf 1 (by decide) (by decide) (by decide) (by decide),
        hf 4 (by decide) (by decide) (by decide) (by decide)⟩
    · exact ⟨0, hf 0 (by decide) (by decide) (by decide) (by decide),
        hf 3 (by decide) (by decide) (by decide) (by decide)⟩
  · rintro ⟨hle, hne, i, hlo, hhi⟩
    fin_cases i
    · refine ⟨1, 2, by decide, hle, hne, ?_⟩
      intro k hk₁ hk₂ hk₄ hk₅
      fin_cases k <;> first | exact hlo | exact hhi | contradiction
    · refine ⟨0, 2, by decide, hle, hne, ?_⟩
      intro k hk₀ hk₂ hk₃ hk₅
      fin_cases k <;> first | exact hlo | exact hhi | contradiction
    · refine ⟨0, 1, by decide, hle, hne, ?_⟩
      intro k hk₀ hk₁ hk₃ hk₄
      fin_cases k <;> first | exact hlo | exact hhi | contradiction

-- Equal parities before and after a slow move force both sorted counts, and then
-- both original counts, to be unchanged.
private theorem pair_eq_of_slow_of_parity {a b x y : ℕ}
    (hx : x ≤ a) (hy : y ≤ b) (ha : a ≤ x + 1) (hb : b ≤ y + 1)
    (hp : pairParity x y = pairParity a b) : x = a ∧ y = b := by
  have hmin := congrArg Prod.fst hp
  have hmax := congrArg Prod.snd hp
  simp only [pairParity] at hmin hmax
  have h₁ : min x y ≤ min a b := min_le_min hx hy
  have h₂ : min a b ≤ min x y + 1 := by omega
  have h₃ : max x y ≤ max a b := max_le_max hx hy
  have h₄ : max a b ≤ max x y + 1 := by omega
  have em : min x y = min a b := by omega
  have eM : max x y = max a b := by omega
  have hs : x + y = a + b := by omega
  omega

private theorem parityAt_bits (p : Fin 6 → ℕ) (i : Fin 3) :
    parityAt p i = (0, 0) ∨ parityAt p i = (0, 1) ∨
      parityAt p i = (1, 0) ∨ parityAt p i = (1, 1) := by
  unfold parityAt pairParity
  have bit (x : ℕ) : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases bit (min (p (lowFace i)) (p (highFace i))) with h | h <;>
    rcases bit (max (p (lowFace i)) (p (highFace i))) with h' | h' <;>
    simp [h, h']

private def canTrim (a b : ℕ) (target : ℕ × ℕ) : Prop :=
  ∃ x y : ℕ, x ≤ a ∧ y ≤ b ∧ a ≤ x + 1 ∧ b ≤ y + 1 ∧ pairParity x y = target

private theorem canTrim_of_ordered {a b : ℕ} {target : ℕ × ℕ}
    (h : ∀ l r : ℕ, l ≤ r → pairParity l r = pairParity a b → canTrim l r target) :
    canTrim a b target := by
  rcases le_total a b with hab | hba
  · exact h a b hab rfl
  · obtain ⟨y, x, hy, hx, hb, ha, ht⟩ := h b a hba (pairParity_comm b a)
    exact ⟨x, y, hx, hy, ha, hb, (pairParity_comm x y).trans ht⟩

private theorem trim00 (a b : ℕ) : canTrim a b (0, 0) := by
  apply canTrim_of_ordered
  intro l r hl _
  refine ⟨l - l % 2, r - r % 2, by omega, by omega, by omega, by omega, ?_⟩
  rw [pairParity_eq_of_le (by omega)]
  exact Prod.ext (by omega : (l - l % 2) % 2 = 0) (by omega : (r - r % 2) % 2 = 0)

private theorem trim01 (a b : ℕ) (h : pairParity a b ≠ (0, 0)) : canTrim a b (0, 1) := by
  apply canTrim_of_ordered
  intro l r hl he
  have hn : pairParity l r ≠ (0, 0) := he.trans_ne h
  have hpar : l % 2 ≠ 0 ∨ r % 2 ≠ 0 := by
    by_contra! hz
    apply hn
    rw [pairParity_eq_of_le hl, hz.1, hz.2]
  have hr : 0 < r := by omega
  refine ⟨l - l % 2, r - (1 - r % 2), by omega, by omega, by omega, by omega, ?_⟩
  rw [pairParity_eq_of_le (by omega)]
  exact Prod.ext (by omega : (l - l % 2) % 2 = 0)
    (by omega : (r - (1 - r % 2)) % 2 = 1)

private theorem trim11 (a b : ℕ) (h : pairParity a b ≠ (0, 0))
    (h' : pairParity a b ≠ (0, 1)) : canTrim a b (1, 1) := by
  apply canTrim_of_ordered
  intro l r hl he
  have hn : pairParity l r ≠ (0, 0) := he.trans_ne h
  have hn' : pairParity l r ≠ (0, 1) := he.trans_ne h'
  rw [pairParity_eq_of_le hl] at hn hn'
  have hp : l % 2 = 1 := by
    by_contra hzero
    have hzero' : l % 2 = 0 := by omega
    by_cases hz : r % 2 = 0
    · exact hn (Prod.ext hzero' hz)
    · exact hn' (Prod.ext hzero' (by omega))
  refine ⟨l, r - (1 - r % 2), le_rfl, by omega, by omega, by omega, ?_⟩
  rw [pairParity_eq_of_le (by omega)]
  exact Prod.ext hp (by omega : (r - (1 - r % 2)) % 2 = 1)

private theorem no_balanced_move {p q : Fin 6 → ℕ} (hp : balanced p) (hq : balanced q)
    (hm : CubeRotationMove p q) (hslow : ∀ k, p k ≤ q k + 1) : False := by
  obtain ⟨hle, hne, i, hf, hf'⟩ := (rotation_iff_fixed_pair p q).mp hm
  have hi : parityAt q i = parityAt p i := by simp only [parityAt, hf, hf']
  have hpar (j : Fin 3) : parityAt q j = parityAt p j :=
    (hq j).trans ((hq i).symm.trans (hi.trans ((hp i).trans (hp j).symm)))
  have hpair (j : Fin 3) := pair_eq_of_slow_of_parity (hle (lowFace j)) (hle (highFace j))
    (hslow (lowFace j)) (hslow (highFace j)) (hpar j)
  exact hne (funext fun k ↦ by
    fin_cases k
    · exact (hpair 0).1
    · exact (hpair 1).1
    · exact (hpair 2).1
    · exact (hpair 0).2
    · exact (hpair 1).2
    · exact (hpair 2).2)

private theorem exists_target (p : Fin 6 → ℕ) (hp : ¬ balanced p) :
    ∃ target : ℕ × ℕ, (∃ i, parityAt p i = target) ∧
      ∀ i : Fin 3, canTrim (p (lowFace i)) (p (highFace i)) target := by
  by_cases h₀ : ∃ i : Fin 3, parityAt p i = (0, 0)
  · exact ⟨(0, 0), h₀, fun _ ↦ trim00 _ _⟩
  push Not at h₀
  by_cases h₁ : ∃ i : Fin 3, parityAt p i = (0, 1)
  · exact ⟨(0, 1), h₁, fun i ↦ trim01 _ _ (h₀ i)⟩
  push Not at h₁
  by_cases h₂ : ∃ i : Fin 3, parityAt p i = (1, 1)
  · exact ⟨(1, 1), h₂, fun i ↦ trim11 _ _ (h₀ i) (h₁ i)⟩
  push Not at h₂
  have h₃ (i : Fin 3) : parityAt p i = (1, 0) := by
    rcases parityAt_bits p i with h | h | h | h
    · exact (h₀ i h).elim
    · exact (h₁ i h).elim
    · exact h
    · exact (h₂ i h).elim
  exact (hp fun i ↦ (h₃ i).trans (h₃ 0).symm).elim

private theorem exists_balanced_move (p : Fin 6 → ℕ) (hp : ¬ balanced p) :
    ∃ q, CubeRotationMove p q ∧ (∀ k, p k ≤ q k + 1) ∧ balanced q := by
  obtain ⟨target, ⟨i, hi⟩, htrim⟩ := exists_target p hp
  have htrim' (j : Fin 3) : ∃ x y, x ≤ p (lowFace j) ∧ y ≤ p (highFace j) ∧
      p (lowFace j) ≤ x + 1 ∧ p (highFace j) ≤ y + 1 ∧ pairParity x y = target ∧
      (j = i → x = p (lowFace j) ∧ y = p (highFace j)) := by
    by_cases hj : j = i
    · subst j
      exact ⟨_, _, le_rfl, le_rfl, by omega, by omega, hi, fun _ ↦ ⟨rfl, rfl⟩⟩
    · obtain ⟨x, y, hx, hy, hx', hy', ht⟩ := htrim j
      exact ⟨x, y, hx, hy, hx', hy', ht, fun h ↦ (hj h).elim⟩
  obtain ⟨a, A, ha, hA, ha', hA', pa, fa⟩ := htrim' 0
  obtain ⟨b, B, hb, hB, hb', hB', pb, fb⟩ := htrim' 1
  obtain ⟨c, C, hc, hC, hc', hC', pc, fc⟩ := htrim' 2
  let q : Fin 6 → ℕ := ![a, b, c, A, B, C]
  have hbal (j : Fin 3) : parityAt q j = target := by fin_cases j <;> assumption
  have hq : balanced q := fun j ↦ (hbal j).trans (hbal 0).symm
  refine ⟨q, (rotation_iff_fixed_pair p q).mpr ⟨?_, fun h ↦ hp (h ▸ hq), i, ?_⟩, ?_, hq⟩
  · intro k
    fin_cases k <;> assumption
  · fin_cases i
    · exact fa rfl
    · exact fb rfl
    · exact fc rfl
  · intro k
    fin_cases k <;> assumption

private def pileSum (p : Fin 6 → ℕ) : ℕ := p 0 + p 1 + p 2 + p 3 + p 4 + p 5

private theorem pileSum_lt {p q : Fin 6 → ℕ} (hm : CubeRotationMove p q) :
    pileSum q < pileSum p := by
  obtain ⟨hle, hne, _⟩ := (rotation_iff_fixed_pair p q).mp hm
  have h₀ : q 0 ≤ p 0 := hle 0
  have h₁ : q 1 ≤ p 1 := hle 1
  have h₂ : q 2 ≤ p 2 := hle 2
  have h₃ : q 3 ≤ p 3 := hle 3
  have h₄ : q 4 ≤ p 4 := hle 4
  have h₅ : q 5 ≤ p 5 := hle 5
  by_contra! h
  unfold pileSum at h
  have e₀ : q 0 = p 0 := by omega
  have e₁ : q 1 = p 1 := by omega
  have e₂ : q 2 = p 2 := by omega
  have e₃ : q 3 = p 3 := by omega
  have e₄ : q 4 = p 4 := by omega
  have e₅ : q 5 = p 5 := by omega
  exact hne (funext fun k ↦ by fin_cases k <;> assumption)

private theorem mem_iff_balanced (P : Set (Fin 6 → ℕ))
    (hP : ∀ p, p ∈ P ↔ ∀ q, (CubeRotationMove p q ∧ ∀ k, p k ≤ q k + 1) → q ∉ P)
    (p : Fin 6 → ℕ) : p ∈ P ↔ balanced p := by
  suffices h : ∀ m : ℕ, ∀ x : Fin 6 → ℕ, pileSum x = m → (x ∈ P ↔ balanced x) by
    exact h _ p rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p hpile
    have step (q : Fin 6 → ℕ) (hm : CubeRotationMove p q) : q ∈ P ↔ balanced q :=
      ih (pileSum q) (by rw [← hpile]; exact pileSum_lt hm) q rfl
    constructor
    · intro hp
      by_contra hb
      obtain ⟨q, hm, hs, hq⟩ := exists_balanced_move p hb
      exact (hP p).mp hp q ⟨hm, hs⟩ ((step q hm).mpr hq)
    · intro hp
      refine (hP p).mpr fun q ⟨hm, hs⟩ hq ↦ ?_
      exact no_balanced_move hp ((step q hm).mp hq) hm hs

/-- **P-positions of slow rotation Nim on a cube.** Write a position of the cube game as
$p = (a, b, c, A, B, C)$, the numbers of tokens on the six faces of a cube, where the faces
carrying $A$, $B$, $C$ are opposite those carrying $a$, $b$, $c$. A slow rotation move is a
rotation move (removing at least one token in total from the four faces of one rotation, that is
from the faces of two opposite pairs) in which each face loses at most one token. Let $P$ be any
set of positions such that $p \in P$ if and only if no slow rotation move from $p$ leads to a
position in $P$ (the P-positions under normal play). Then for every position $p$ with
$a \le A$, $b \le B$ and $c \le C$, we have $p \in P$ if and only if the vector of remainders
$(a, b, c, A, B, C) \bmod 2$ is one of $(0, 0, 0, 0, 0, 0)$, $(0, 0, 0, 1, 1, 1)$,
$(1, 1, 1, 0, 0, 0)$ and $(1, 1, 1, 1, 1, 1)$.

Source: Balaji R. Kadam and A. J. Shaiju, *Variations of the Nim Game Played on a Cube*,
INTEGERS 25 (2025), Article G2, Theorem 13 (`integers-2025-G2-thm-13`). -/
public theorem slowCubeRotationNim_pPositions (P : Set (Fin 6 → ℕ))
    (hP : ∀ p, p ∈ P ↔ ∀ q, (CubeRotationMove p q ∧ ∀ k, p k ≤ q k + 1) → q ∉ P)
    (p : Fin 6 → ℕ) (ha : p 0 ≤ p 3) (hb : p 1 ≤ p 4) (hc : p 2 ≤ p 5) :
    p ∈ P ↔ (fun k => p k % 2) ∈ ({![0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 1, 1], ![1, 1, 1, 0, 0, 0],
      ![1, 1, 1, 1, 1, 1]} : Set (Fin 6 → ℕ)) := by
  rw [mem_iff_balanced P hP]
  have h₀ : parityAt p 0 = (p 0 % 2, p 3 % 2) := pairParity_eq_of_le ha
  have h₁ : parityAt p 1 = (p 1 % 2, p 4 % 2) := pairParity_eq_of_le hb
  have h₂ : parityAt p 2 = (p 2 % 2, p 5 % 2) := pairParity_eq_of_le hc
  constructor
  · intro hp
    have h₁' := hp 1
    have h₂' := hp 2
    rw [h₀, h₁] at h₁'
    rw [h₀, h₂] at h₂'
    have e₁ := congrArg Prod.fst h₁'
    have e₂ := congrArg Prod.fst h₂'
    have e₄ := congrArg Prod.snd h₁'
    have e₅ := congrArg Prod.snd h₂'
    change p 1 % 2 = p 0 % 2 at e₁
    change p 2 % 2 = p 0 % 2 at e₂
    change p 4 % 2 = p 3 % 2 at e₄
    change p 5 % 2 = p 3 % 2 at e₅
    have bits (x : ℕ) : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hvec : (fun k => p k % 2) =
        ![p 0 % 2, p 0 % 2, p 0 % 2, p 3 % 2, p 3 % 2, p 3 % 2] := by
      funext k
      fin_cases k <;> first | rfl | exact e₁ | exact e₂ | exact e₄ | exact e₅
    rw [hvec]
    rcases bits (p 0) with h | h <;> rcases bits (p 3) with h' | h' <;> simp [h, h']
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro h
    have hb (x y : ℕ) (hv : (fun k => p k % 2) = ![x, x, x, y, y, y]) : balanced p := by
      have e₀ := congrFun hv 0
      have e₁ := congrFun hv 1
      have e₂ := congrFun hv 2
      have e₃ := congrFun hv 3
      have e₄ := congrFun hv 4
      have e₅ := congrFun hv 5
      change p 0 % 2 = x at e₀
      change p 1 % 2 = x at e₁
      change p 2 % 2 = x at e₂
      change p 3 % 2 = y at e₃
      change p 4 % 2 = y at e₄
      change p 5 % 2 = y at e₅
      intro i
      fin_cases i
      · rfl
      · change parityAt p 1 = parityAt p 0
        rw [h₁, h₀, e₁, e₀, e₄, e₃]
      · change parityAt p 2 = parityAt p 0
        rw [h₂, h₀, e₂, e₀, e₅, e₃]
    rcases h with h | h | h | h
    · exact hb 0 0 h
    · exact hb 0 1 h
    · exact hb 1 0 h
    · exact hb 1 1 h

end MetaMathlibExt
