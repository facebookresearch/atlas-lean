/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Set.Basic
import Mathlib.Tactic

/-!
# Ternary digits and comply-number subtraction

A proposal specifies two possible removals from one heap. The opponent decides which removal
is made, then becomes the proposer for the smaller heap. We classify heap outcomes for both the
unrestricted discrepancies and the restriction to positive discrepancies with ternary digits
zero or one. The digit mask computes a winning proposal without searching the game tree.

Source: The model is defined here; the results in this module are proved here.
Bibliography only: Urban Larsson, *Comply subtraction games avoiding arithmetic progressions*,
arXiv:1206.5359.
-/

@[expose] public section

namespace MathlibExt.GameTheory.TernaryComply

/-- **Ternary digit set.** A nonnegative integer belongs to $A$ when its ordinary base-three
expansion has no digit two. Zero belongs since its digit list is empty.

Source: This implementation is defined here.
Bibliography only: Urban Larsson, *Comply subtraction games avoiding arithmetic progressions*,
arXiv:1206.5359. -/
def InA (x : ℕ) : Prop := 2 ∉ Nat.digits 3 x

private theorem low (x : ℕ) : InA x ↔ x % 3 ≠ 2 ∧ InA (x / 3) := by
  by_cases hx : x = 0
  · subst x; simp [InA]
  · unfold InA
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 3) hx]
    simp [eq_comm]

/-- **No nonconstant three-term progression in the ternary digit set.** If $a,b,c$ are natural
numbers without a two in base three and $a+c=2b$, then the endpoints coincide (and hence
both equal the midpoint).

Source: This statement is proved here.
Bibliography only: Urban Larsson, *Comply subtraction games avoiding arithmetic progressions*,
arXiv:1206.5359. -/
theorem eq_of_midpoint {a b c : ℕ} (ha : InA a) (hb : InA b) (hc : InA c)
    (hm : a + c = 2 * b) : a = c := by
  by_cases hz : a + c = 0
  · omega
  obtain ⟨har, haq⟩ := (low a).mp ha
  obtain ⟨hbr, hbq⟩ := (low b).mp hb
  obtain ⟨hcr, hcq⟩ := (low c).mp hc
  have hq : a / 3 + c / 3 = 2 * (b / 3) := by omega
  have he := eq_of_midpoint haq hbq hcq hq
  omega
termination_by a + c
decreasing_by omega

/-- **Discrepancy mask.** Given a natural heap size $x$, put a one exactly at those ternary
places where $x$ has digit two and put zero at the remaining places. Interpret the resulting
digits in base three to get the proposed discrepancy.

Source: This implementation is defined here.
Bibliography only: Urban Larsson, *Comply subtraction games avoiding arithmetic progressions*,
arXiv:1206.5359. -/
def mask (x : ℕ) : ℕ := Nat.ofDigits 3 ((Nat.digits 3 x).map (fun k => if k = 2 then 1 else 0))

private theorem mask_step (x : ℕ) :
    mask x = (if x % 3 = 2 then 1 else 0) + 3 * mask (x / 3) := by
  by_cases hx : x = 0
  · subst x; simp [mask]
  · unfold mask; rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 3) hx]
    rfl

private theorem mask_spec (x : ℕ) :
    2 * mask x ≤ x ∧ InA (mask x) ∧ InA (x - mask x) ∧ InA (x - 2 * mask x) ∧
      (mask x = 0 ↔ InA x) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases hx : x = 0
    · subst x; simp [mask, InA]
    obtain ⟨hfit, hd, h1, h2, hzero⟩ := ih (x / 3) (Nat.div_lt_self (by omega) (by decide))
    have hs := mask_step x
    have lift (y q : ℕ) (hy : y / 3 = q) (hr : y % 3 ≠ 2) (hq : InA q) : InA y :=
      (low y).mpr ⟨hr, hy ▸ hq⟩
    by_cases hr : x % 3 = 2 <;> simp only [hr, ite_true, ite_false] at hs <;>
      refine ⟨by omega, lift _ _ (by omega) (by omega) hd,
        lift _ _ (by omega) (by omega) h1, lift _ _ (by omega) (by omega) h2, ?_⟩ <;>
      rw [low x] <;> simp_all

/-- **A legal proposal with two digit-set followers.** Let $x$ contain a ternary two and let
$d$ be its discrepancy mask. Then $d>0$, $2d\le x$, and $d,x-d,x-2d$ all have only zero and
one as ternary digits. Natural subtraction means $\max(x-s,0)$ for removal $s$; neither
removal in this proposal exceeds the heap.

Source: This statement is proved here.
Bibliography only: Urban Larsson, *Comply subtraction games avoiding arithmetic progressions*,
arXiv:1206.5359. -/
theorem mask_witness {x : ℕ} (hx : ¬ InA x) :
    0 < mask x ∧ 2 * mask x ≤ x ∧ InA (mask x) ∧ InA (x - mask x) ∧ InA (x - 2 * mask x) := by
  obtain ⟨hfit, hd, h1, h2, he⟩ := mask_spec x
  exact ⟨Nat.pos_of_ne_zero (fun h => hx (he.mp h)), hfit, hd, h1, h2⟩

/-- **Losing heaps in the comply-number game.** A fixed set $D$ specifies discrepancies. At
heap $x$ the proposer must name a positive $d\in D$ with $2d\le x$. The opponent chooses a
removal, either $d$ or $2d$, then takes the proposer's role at the remaining heap. A player
without a legal proposal loses. Thus a heap is losing when no legal proposal forces both
resulting heaps to be losing for the next proposer. Natural subtraction is $\max(x-s,0)$
for a removal $s$; legality ensures $s\le x$ for either choice.

Source: This implementation is defined here.
Bibliography only: Urban Larsson, *Comply subtraction games avoiding arithmetic progressions*,
arXiv:1206.5359. -/
def Losing (D : Set ℕ) (x : ℕ) : Prop :=
  ∀ d ∈ D, (hp : 0 < d) → (hf : 2 * d ≤ x) → ¬ (Losing D (x - d) ∧ Losing D (x - 2 * d))
termination_by x
decreasing_by all_goals omega

/-- **Outcome recurrence for a proposal.** On one natural heap $x$ the player to move may offer
$d$ and $2d$ for any positive discrepancy $d$ in a fixed set $D$ with $2d\le x$. The opponent
chooses a removal and becomes proposer. The current proposer loses with best play exactly when
every legal offer has at least one response that is not losing for the opponent. If none fits,
the proposer loses. Subtracting a removal $s$ uses $\max(x-s,0)$, with $s\le x$ for legal offers.

Source: This statement is proved here.
Bibliography only: Urban Larsson, *Comply subtraction games avoiding arithmetic progressions*,
arXiv:1206.5359. -/
theorem losing_iff_forall (D : Set ℕ) (x : ℕ) : Losing D x ↔
    ∀ d ∈ D, 0 < d → 2 * d ≤ x → ¬ (Losing D (x - d) ∧ Losing D (x - 2 * d)) := by
  rw [Losing]

private theorem losing_of_lower_iff {D : Set ℕ} {x : ℕ} (hx : InA x)
    (ih : ∀ y < x, Losing D y ↔ InA y) : Losing D x := by
  rw [Losing]
  intro d _ hp hf ⟨h1, h2⟩
  have h1' := (ih _ (show x - d < x by omega)).1 h1
  have h2' := (ih _ (show x - 2 * d < x by omega)).1 h2
  have := eq_of_midpoint h2' h1' hx (by omega)
  omega

private theorem status {D : Set ℕ} (includeA : ∀ d, 0 < d → InA d → d ∈ D) (x : ℕ) :
    Losing D x ↔ InA x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    constructor
    · intro hl; by_contra hx
      obtain ⟨hp, hf, hd, h1, h2⟩ := mask_witness hx
      rw [Losing] at hl
      exact hl _ (includeA _ hp hd) hp hf
        ⟨(ih _ (by omega)).2 h1, (ih _ (by omega)).2 h2⟩
    · exact fun hx => losing_of_lower_iff hx ih

/-- **The unrestricted and ternary-restricted games have the same losing heaps.** Two players
alternate proposing from a single natural heap $x$. A proposal offers removals $d$ and $2d$
with $d>0$ and $2d\le x$; the other player chooses the removal and next proposes. Under the
no-proposal-loses rule, the losing heaps are precisely those without a ternary two, both when
all positive discrepancies are allowed and when $d$ must also have only zero and one digits
in base three. No proposal with $d=0$ is legal, even though zero is a losing heap.

Source: This statement is proved here.
Bibliography only: Urban Larsson, *Comply subtraction games avoiding arithmetic progressions*,
arXiv:1206.5359. -/
theorem losing_iff_ternary (x : ℕ) :
    (Losing Set.univ x ↔ InA x) ∧ (Losing {d | InA d} x ↔ InA x) :=
  ⟨status (fun _ _ _ => Set.mem_univ _) x, status (fun _ _ h => h) x⟩

/-- **Strictly fewer ternary discrepancies force a losing progression.** In the one-heap
comply-number game, fix an allowed set $D$ strictly contained in the positive naturals with
no ternary two. At a heap of $x$ tokens, each legal offer has removals $d,2d$ with $d\in D$
and $2d\le x$, the opponent selecting which to remove before proposing next; inability to
offer loses. Some three distinct losing heap sizes then form an arithmetic progression with
positive step.

Source: This statement is proved here.
Bibliography only: Urban Larsson, *Comply subtraction games avoiding arithmetic progressions*,
arXiv:1206.5359. -/
theorem progression_of_strict_restriction {D : Set ℕ} (hD : D ⊂ {d | 0 < d ∧ InA d}) :
    ∃ a s : ℕ, 0 < s ∧ Losing D a ∧ Losing D (a + s) ∧ Losing D (a + 2 * s) := by
  by_contra noAP
  have canon (x : ℕ) : Losing D x ↔ InA x := by
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      constructor
      · intro hl; by_contra hx
        obtain ⟨hp, hf, _, h1, h2⟩ := mask_witness hx
        let s := mask x
        refine noAP ⟨x - 2 * s, s, hp, (ih _ (by dsimp [s]; omega)).2 h2, ?_, ?_⟩
        · rw [show x - 2 * s + s = x - s by dsimp [s]; omega]
          exact (ih _ (by dsimp [s]; omega)).2 h1
        · rwa [show x - 2 * s + 2 * s = x by dsimp [s]; omega]
      · exact fun hx => losing_of_lower_iff hx ih
  obtain ⟨d, ⟨hp, hd⟩, hmissing⟩ := Set.exists_of_ssubset hD
  have hz : InA 0 := by simp [InA]
  have hbad : ¬ InA (2*d) := fun h => by have := eq_of_midpoint hz hd h (by omega); omega
  have hl := mt (canon (2*d)).1 hbad
  rw [Losing] at hl
  push Not at hl
  obtain ⟨c, hc, _, hfit, h1, _⟩ := hl
  have hcA := (hD.le hc).2
  have he := eq_of_midpoint hcA hd ((canon _).1 h1) (by omega)
  exact hmissing ((show c = d by omega) ▸ hc)

end MathlibExt.GameTheory.TernaryComply
