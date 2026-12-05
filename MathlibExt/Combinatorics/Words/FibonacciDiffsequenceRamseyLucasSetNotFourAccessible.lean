/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AccessibleSets
public import MathlibExt.NumberTheory.LucasSequence

/-!
# The Lucas numbers are not $4$-accessible

Wesley's periodic $4$-coloring of the positive integers pairs residues modulo $8$ as
$\{1, 7\}$, $\{2, 4\}$, $\{3, 5\}$ and $\{0, 6\}$. No Lucas number is $0$ or $6$ modulo $8$,
so a monochromatic Lucas step has difference $2$ modulo $8$; this forces the middle term of a
monochromatic $3$-term Lucas diffsequence into a residue from which every monochromatic step
is $0$ or $6$ modulo $8$, a contradiction. Hence such a coloring admits no monochromatic
$3$-term Lucas diffsequence, and the Lucas set is not $r$-accessible for any $r \ge 4$.

This module proves `MetaMathlibExt.lucasSet_not_four_accessible`.

Source: William J. Wesley, *Improved Ramsey-Type Theorems for Fibonacci Numbers and Other
Sequences*, INTEGERS 25 (2025), Article A29.
-/

namespace MetaMathlibExt

namespace lucasSet_not_four_accessible

/-- Colors of residues modulo $8$: $0 \mapsto 3$, $1 \mapsto 0$, $2 \mapsto 1$, $3 \mapsto 2$,
$4 \mapsto 1$, $5 \mapsto 2$, $6 \mapsto 3$, $7 \mapsto 0$. -/
private def residueColor : Fin 8 → Fin 4 := fun u =>
  match u.val with
  | 0 => 3
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | 5 => 2
  | 6 => 3
  | _ => 0

/-- Wesley's $4$-coloring: the color of the residue of $x$ modulo $8$. -/
private def lucasColor (x : ℕ+) : Fin 4 :=
  residueColor ⟨(x : ℕ) % 8, Nat.mod_lt _ (by norm_num)⟩

/-- Monochromatic residues differ by $0$, $2$ or $6$ modulo $8$. -/
private lemma residueColor_diff :
    ∀ (u v : Fin 8), residueColor u = residueColor v →
      ((v.val : ℤ) - (u.val : ℤ)) % 8 = 0 ∨ ((v.val : ℤ) - (u.val : ℤ)) % 8 = 2 ∨
        ((v.val : ℤ) - (u.val : ℤ)) % 8 = 6 := by
  decide

/-- A monochromatic step of $2$ modulo $8$ goes $7 \to 1$, $2 \to 4$, $3 \to 5$ or
$6 \to 0$. -/
private lemma residueColor_step_two :
    ∀ (u v : Fin 8), residueColor u = residueColor v →
      ((v.val : ℤ) - (u.val : ℤ)) % 8 = 2 →
      (u.val = 7 ∧ v.val = 1) ∨ (u.val = 2 ∧ v.val = 4) ∨
        (u.val = 3 ∧ v.val = 5) ∨ (u.val = 6 ∧ v.val = 0) := by
  decide

/-- From residues $1$, $4$, $5$ or $0$, a monochromatic step is $0$ or $6$ modulo $8$. -/
private lemma residueColor_after :
    ∀ (u v : Fin 8), residueColor u = residueColor v →
      (u.val = 1 ∨ u.val = 4 ∨ u.val = 5 ∨ u.val = 0) →
      ((v.val : ℤ) - (u.val : ℤ)) % 8 = 0 ∨ ((v.val : ℤ) - (u.val : ℤ)) % 8 = 6 := by
  decide

/-- Monochromatic pairs for `lucasColor` differ by $0$, $2$ or $6$ modulo $8$. -/
private theorem lucasColor_diff_mem (a b : ℕ+) (h : lucasColor a = lucasColor b) :
    ((((b : ℕ) % 8 : ℕ) : ℤ) - (((a : ℕ) % 8 : ℕ) : ℤ)) % 8 = 0 ∨
      ((((b : ℕ) % 8 : ℕ) : ℤ) - (((a : ℕ) % 8 : ℕ) : ℤ)) % 8 = 2 ∨
      ((((b : ℕ) % 8 : ℕ) : ℤ) - (((a : ℕ) % 8 : ℕ) : ℤ)) % 8 = 6 := by
  have h' : residueColor ⟨(a : ℕ) % 8, Nat.mod_lt _ (by norm_num)⟩ =
      residueColor ⟨(b : ℕ) % 8, Nat.mod_lt _ (by norm_num)⟩ := h
  exact residueColor_diff _ _ h'

/-- A monochromatic `lucasColor` step of $2$ modulo $8$ determines both residues. -/
private theorem lucasColor_step_two (a b : ℕ+) (h : lucasColor a = lucasColor b)
    (h2 : ((((b : ℕ) % 8 : ℕ) : ℤ) - (((a : ℕ) % 8 : ℕ) : ℤ)) % 8 = 2) :
    ((a : ℕ) % 8 = 7 ∧ (b : ℕ) % 8 = 1) ∨ ((a : ℕ) % 8 = 2 ∧ (b : ℕ) % 8 = 4) ∨
      ((a : ℕ) % 8 = 3 ∧ (b : ℕ) % 8 = 5) ∨ ((a : ℕ) % 8 = 6 ∧ (b : ℕ) % 8 = 0) := by
  have h' : residueColor ⟨(a : ℕ) % 8, Nat.mod_lt _ (by norm_num)⟩ =
      residueColor ⟨(b : ℕ) % 8, Nat.mod_lt _ (by norm_num)⟩ := h
  exact residueColor_step_two _ _ h' h2

/-- From residues $1$, $4$, $5$ or $0$, a monochromatic `lucasColor` step is $0$ or $6$
modulo $8$. -/
private theorem lucasColor_after (a b : ℕ+) (h : lucasColor a = lucasColor b)
    (hmem : (a : ℕ) % 8 = 1 ∨ (a : ℕ) % 8 = 4 ∨ (a : ℕ) % 8 = 5 ∨ (a : ℕ) % 8 = 0) :
    ((((b : ℕ) % 8 : ℕ) : ℤ) - (((a : ℕ) % 8 : ℕ) : ℤ)) % 8 = 0 ∨
      ((((b : ℕ) % 8 : ℕ) : ℤ) - (((a : ℕ) % 8 : ℕ) : ℤ)) % 8 = 6 := by
  have h' : residueColor ⟨(a : ℕ) % 8, Nat.mod_lt _ (by norm_num)⟩ =
      residueColor ⟨(b : ℕ) % 8, Nat.mod_lt _ (by norm_num)⟩ := h
  exact residueColor_after _ _ h' hmem

/-- Twelve steps of the Lucas recurrence give $L_{n+12} = 144 L_{n+1} + 89 L_n$. -/
private lemma lucas_add_twelve (n : ℕ) :
    lucasNumber (n + 12) = 144 * lucasNumber (n + 1) + 89 * lucasNumber n := by
  have e12 : lucasNumber (n + 12) = lucasNumber (n + 11) + lucasNumber (n + 10) := rfl
  have e11 : lucasNumber (n + 11) = lucasNumber (n + 10) + lucasNumber (n + 9) := rfl
  have e10 : lucasNumber (n + 10) = lucasNumber (n + 9) + lucasNumber (n + 8) := rfl
  have e9 : lucasNumber (n + 9) = lucasNumber (n + 8) + lucasNumber (n + 7) := rfl
  have e8 : lucasNumber (n + 8) = lucasNumber (n + 7) + lucasNumber (n + 6) := rfl
  have e7 : lucasNumber (n + 7) = lucasNumber (n + 6) + lucasNumber (n + 5) := rfl
  have e6 : lucasNumber (n + 6) = lucasNumber (n + 5) + lucasNumber (n + 4) := rfl
  have e5 : lucasNumber (n + 5) = lucasNumber (n + 4) + lucasNumber (n + 3) := rfl
  have e4 : lucasNumber (n + 4) = lucasNumber (n + 3) + lucasNumber (n + 2) := rfl
  have e3 : lucasNumber (n + 3) = lucasNumber (n + 2) + lucasNumber (n + 1) := rfl
  have e2 : lucasNumber (n + 2) = lucasNumber (n + 1) + lucasNumber n := rfl
  omega

/-- The Lucas numbers modulo $8$ have period $12$. -/
private lemma lucas_mod8_period (n : ℕ) :
    lucasNumber (n + 12) % 8 = lucasNumber n % 8 := by
  rw [lucas_add_twelve]
  omega

/-- The first twelve Lucas numbers are not $0$ or $6$ modulo $8$. -/
private lemma lucas_small_ne :
    ∀ k : Fin 12, lucasNumber k.val % 8 ≠ 0 ∧ lucasNumber k.val % 8 ≠ 6 := by
  decide

/-- No Lucas number is $0$ or $6$ modulo $8$. -/
private lemma lucas_mod8_ne (n : ℕ) :
    lucasNumber n % 8 ≠ 0 ∧ lucasNumber n % 8 ≠ 6 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 12 with h | h
    · exact lucas_small_ne ⟨n, h⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
      rw [lucas_mod8_period]
      exact ih m (by omega)

/-- A difference modulo $8$ depends only on the residues modulo $8$. -/
private lemma nat_sub_mod8_eq (a b : ℕ) :
    (((b : ℤ) - (a : ℤ)) % 8) = ((((b % 8 : ℕ) : ℤ) - ((a % 8 : ℕ) : ℤ)) % 8) := by
  generalize ha : a % 8 = u
  generalize hb : b % 8 = v
  omega

/-- Wesley's coloring admits no monochromatic $3$-term Lucas diffsequence. -/
private theorem lucasColor_avoids_three : ¬ ∃ x : Fin 3 → ℕ+,
    IsMonochromatic lucasColor x ∧
      IsDDiffSequence (Set.range lucasNumber) (fun i => ((x i : ℕ) : ℤ)) := by
  rintro ⟨x, hmono, hdiff⟩
  obtain ⟨d₁, hd₁, hgap₁⟩ := hdiff 0 (by decide)
  obtain ⟨d₂, hd₂, hgap₂⟩ := hdiff 1 (by decide)
  obtain ⟨n₁, rfl⟩ := hd₁
  obtain ⟨n₂, rfl⟩ := hd₂
  have hgap₁' : ((x ⟨1, by decide⟩ : ℕ) : ℤ) - ((x ⟨0, by decide⟩ : ℕ) : ℤ) =
      ((lucasNumber n₁ : ℕ) : ℤ) := hgap₁
  have hgap₂' : ((x ⟨2, by decide⟩ : ℕ) : ℤ) - ((x ⟨1, by decide⟩ : ℕ) : ℤ) =
      ((lucasNumber n₂ : ℕ) : ℤ) := hgap₂
  have hc01 : lucasColor (x ⟨0, by decide⟩) = lucasColor (x ⟨1, by decide⟩) :=
    (hmono _ _).symm
  have hc12 : lucasColor (x ⟨1, by decide⟩) = lucasColor (x ⟨2, by decide⟩) :=
    (hmono _ _).symm
  have h1 := lucasColor_diff_mem _ _ hc01
  have hL1 := lucas_mod8_ne n₁
  have hconn : ((((x ⟨1, by decide⟩ : ℕ) % 8 : ℕ) : ℤ) -
      (((x ⟨0, by decide⟩ : ℕ) % 8 : ℕ) : ℤ)) % 8 =
      (((lucasNumber n₁ : ℕ) : ℤ)) % 8 := by
    rw [← nat_sub_mod8_eq, hgap₁']
  have e1 : ((((x ⟨1, by decide⟩ : ℕ) % 8 : ℕ) : ℤ) -
      (((x ⟨0, by decide⟩ : ℕ) % 8 : ℕ) : ℤ)) % 8 = 2 := by
    omega
  have hp := lucasColor_step_two _ _ hc01 e1
  have hmem : (x ⟨1, by decide⟩ : ℕ) % 8 = 1 ∨ (x ⟨1, by decide⟩ : ℕ) % 8 = 4 ∨
      (x ⟨1, by decide⟩ : ℕ) % 8 = 5 ∨ (x ⟨1, by decide⟩ : ℕ) % 8 = 0 := by
    rcases hp with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have h2 := lucasColor_after _ _ hc12 hmem
  have hL2 := lucas_mod8_ne n₂
  have hconn2 : ((((x ⟨2, by decide⟩ : ℕ) % 8 : ℕ) : ℤ) -
      (((x ⟨1, by decide⟩ : ℕ) % 8 : ℕ) : ℤ)) % 8 =
      (((lucasNumber n₂ : ℕ) : ℤ)) % 8 := by
    rw [← nat_sub_mod8_eq, hgap₂']
  omega

end lucasSet_not_four_accessible

open lucasSet_not_four_accessible in
/-- **The Lucas numbers are not $4$-accessible.** Let $L = \{2, 1, 3, 4, 7, \dots\}$ be the set of
Lucas numbers $L_0 = 2$, $L_1 = 1$, $L_{n+2} = L_{n+1} + L_n$. There is a coloring of the positive
integers with the colors $0, 1, 2, 3$ for which no sequence $x_0, x_1, x_2$ of positive integers is
both monochromatic and an $L$-diffsequence; and $L$ is not $r$-accessible for any $r \ge 4$.

Source: William J. Wesley, *Improved Ramsey-Type Theorems for Fibonacci Numbers and Other
Sequences*, INTEGERS 25 (2025), Article A29, Lemma 6 (`integers-2025-A29-lem-6`). -/
public theorem lucasSet_not_four_accessible :
    (∃ c : ℕ+ → Fin 4, ¬ ∃ x : Fin 3 → ℕ+,
      IsMonochromatic c x ∧ IsDDiffSequence (Set.range lucasNumber) (fun i => ((x i : ℕ) : ℤ))) ∧
    ∀ r, 4 ≤ r → ¬ IsRAccessible r (Set.range lucasNumber) := by
  refine ⟨⟨lucasColor, lucasColor_avoids_three⟩, fun r hr h => ?_⟩
  exact lucasColor_avoids_three ((h.mono _ (by decide) hr).2.2 lucasColor 3 (by decide))

end MetaMathlibExt
