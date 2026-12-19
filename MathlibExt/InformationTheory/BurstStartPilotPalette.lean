/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-!
# Calibrating random burst starts with a bounded pilot alphabet

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, received words and finite alphabets, pp. 132–134. Vadhan describes indexed received words.
The marginal-only random deletion inverse and the common-pilot alphabet bound are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.BurstStartPilotPalette

/-- **One-symbol marginal after a fixed-width deletion.** At output position $j$,
read the original site $j+k$ if the burst started at or before $j$, and site $j$ otherwise.
Here $u$ is that cumulative start probability. Named symbol masses, not just a mismatch count,
are available; no joint observations of output positions are assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, received words and finite alphabets, pp. 132–134. Vadhan uses received words on an
alphabet. The single-coordinate marginal for this deletion model is defined here. -/
def readout {A : Type*} [DecidableEq A] (p : ℕ → A) (k j : ℕ) (u : ℝ) (x : A) :=
  (if p j=x then 1-u else 0)+(if p (j+k)=x then u else 0)

/-- **One pilot working for all widths through $K$ needs exactly $K+1$ symbols.**
For each known width, the output marginals identify the cumulative start probabilities at
exactly the shifted disagreements. If a comparison is blind, deterministic bursts starting
at its two adjacent cuts are indistinguishable. For a word longer than $K$, universal
identification requires at least $K+1$ alphabet symbols and the periodic residue pilot
attains this bound. Multiple simultaneous binary pilots may be viewed as one tuple symbol.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, received words and finite alphabets, pp. 132–134. Vadhan defines coordinate comparisons for
finite words. The random deletion inverse and the sharp universal pilot size are proved here. -/
theorem pilot {A : Type*} [DecidableEq A] [Fintype A] (p : ℕ → A) (n K : ℕ) (long : K < n) :
    let see := fun (k : ℕ) (f g : ℕ → ℝ) ↦ ∀ j,j+k < n → readout p k j (f j)=readout p k j (g j)
    let atom := fun (a j : ℕ) ↦ if a ≤ j then (1:ℝ) else 0
    (∀ k f g,see k f g ↔ ∀ j,j+k < n → p j ≠ p (j+k) → f j=g j) ∧
      (∀ k j,j+k < n → p j=p (j+k) → see k (atom j) (atom (j+1))) ∧
      ((∀ k,0 < k → k ≤ K → ∀ j,j+k < n → p j ≠ p (j+k)) → K+1 ≤ Fintype.card A) ∧
      (∀ k,0 < k → k ≤ K → ∀ j : ℕ,j%(K+1) ≠ (j+k)%(K+1)) := by
  classical
  intro see atom
  have fiber k f g : see k f g ↔ ∀ j,j+k < n → p j ≠ p (j+k) → f j=g j := by
    constructor
    · intro h j lt diff; have e := congrFun (h j lt) (p (j+k)); simpa [readout,diff] using e
    · intro h j lt; by_cases eq : p j=p (j+k)
      · funext x; dsimp [readout]; rw [eq]; by_cases v : p (j+k)=x <;> simp [v]
      · rw [h j lt eq]
  refine ⟨fiber,?_,?_,?_⟩
  · intro k j _ eq; apply (fiber ..).mpr; intro i _ dif; by_cases ij : i=j
    · subst i; contradiction
    · dsimp [atom]; by_cases z : j ≤ i
      · rw [ite_eq_left z,ite_eq_left (by omega : j+1 ≤ i)]
      · rw [ite_eq_right z,ite_eq_right (by omega : ¬j+1 ≤ i)]
  · intro all; let f := fun x : Fin (K+1) ↦ p x.val
    have less (x y : Fin (K+1)) (lt : x < y) : f x ≠ f y := by
      have h := all (y.val-x.val) (by omega) (by have := y.isLt; omega) x.val (by omega)
      simpa only [Nat.add_sub_of_le lt.le,f] using h
    have inj : Function.Injective f := by
      intro x y eq; rcases lt_trichotomy x y with l|l|l
      · exact (less x y l eq).elim
      · exact l
      · exact (less y x l eq.symm).elim
    simpa using Fintype.card_le_of_injective f inj
  · intro k pk cap j eq; have dv := (Nat.modEq_iff_dvd' (Nat.le_add_right j k)).mp eq
    rw [Nat.add_sub_cancel_left] at dv; have le := Nat.le_of_dvd pk dv; omega

end MathlibExt.InformationTheory.BurstStartPilotPalette
