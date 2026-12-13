/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-!
# Cells and adjacent pairs of finite real projective spaces
-/

public section
namespace CellularHomology.ProjectiveProduct

-- A lone cell is the bottom cell or the unpaired top cell in odd dimension.
abbrev Lone (m : ℕ) := {i : Fin (m + 1) // i.val = 0 ∨ (i.val = m ∧ m % 2 = 1)}

@[expose]
def low {m : ℕ} (p : Fin (m / 2)) : Fin (m + 1) :=
  ⟨2 * p.val + 1, by have := p.isLt; omega⟩
@[expose]
def high {m : ℕ} (p : Fin (m / 2)) : Fin (m + 1) :=
  ⟨2 * p.val + 2, by have := p.isLt; omega⟩

@[expose]
def factorCell (m : ℕ) : Lone m ⊕ (Fin (m / 2) ⊕ Fin (m / 2)) → Fin (m + 1)
  | .inl i => i.val
  | .inr (.inl p) => low p
  | .inr (.inr p) => high p

private lemma lone_not_low {m : ℕ} (i : Lone m) (p : Fin (m / 2)) : i.val ≠ low p := by
  rcases i.property with h | ⟨h, hm⟩ <;> intro e <;> have := congrArg Fin.val e <;>
    dsimp [low] at * <;> have := p.isLt <;> omega

private lemma lone_not_high {m : ℕ} (i : Lone m) (p : Fin (m / 2)) : i.val ≠ high p := by
  rcases i.property with h | ⟨h, hm⟩ <;> intro e <;> have := congrArg Fin.val e <;>
    dsimp [high] at * <;> omega

private lemma factor_injective (m : ℕ) : Function.Injective (factorCell m) := by
  rintro (i | (i | i)) (j | (j | j)) e <;> dsimp [factorCell] at e
  · exact congrArg Sum.inl (Subtype.ext e)
  · exact (lone_not_low i j e).elim
  · exact (lone_not_high i j e).elim
  · exact (lone_not_low j i e.symm).elim
  · congr 2; apply Fin.ext; have := congrArg Fin.val e; dsimp [low] at this; omega
  · have := congrArg Fin.val e; dsimp [low, high] at this; omega
  · exact (lone_not_high j i e.symm).elim
  · have := congrArg Fin.val e; dsimp [low, high] at this; omega
  · congr 2; apply Fin.ext; have := congrArg Fin.val e; dsimp [high] at this; omega

private lemma factor_surjective (m : ℕ) : Function.Surjective (factorCell m) := by
  intro i; by_cases h : i.val = 0 ∨ i.val = m ∧ m % 2 = 1
  · exact ⟨.inl ⟨i,h⟩, rfl⟩
  · have hi := i.isLt; by_cases ho : i.val % 2 = 1
    · refine ⟨.inr (.inl ⟨i.val/2, by omega⟩), Fin.ext ?_⟩
      dsimp [factorCell, low]; omega
    · refine ⟨.inr (.inr ⟨i.val/2-1, by omega⟩), Fin.ext ?_⟩
      dsimp [factorCell, high]; omega

/-- **Single cells and adjacent pairs index the cells of finite real projective space.**
For the standard cellular model of $\mathbb{RP}^m$, the degrees $0,\ldots,m$ partition into
singletons at $0$ and (only for odd $m$) at $m$, and pairs $(2r+1,2r+2)$ for $r<\lfloor m/2\rfloor$.

Source: Derived here for the cellular computation posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 1, printed p. 280. Example 2.42, printed p. 144, gives the one-factor cells. -/
noncomputable def factor (m : ℕ) : Lone m ⊕ (Fin (m / 2) ⊕ Fin (m / 2)) ≃ Fin (m + 1) :=
  Equiv.ofBijective _ ⟨factor_injective m, factor_surjective m⟩

lemma factor_apply (m : ℕ) (i : Lone m ⊕ (Fin (m / 2) ⊕ Fin (m / 2))) :
    factor m i = factorCell m i := by rfl

end CellularHomology.ProjectiveProduct
