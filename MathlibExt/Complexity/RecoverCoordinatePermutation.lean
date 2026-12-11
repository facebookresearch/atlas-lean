/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma single_rename {n : ℕ} (f : BoolCube n → ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    boolFourierCoeff n (fun x => f (x ∘ σ.symm)) {i} = boolFourierCoeff n f {σ i} := by
  let e : BoolCube n ≃ BoolCube n :=
    ⟨fun x => x ∘ σ.symm,fun y => y ∘ σ,fun _ => by ext; simp,fun _ => by ext; simp⟩
  simp only [boolFourierCoeff_eq_expect,cubeChi,prod_singleton]
  exact Fintype.expect_equiv e _ _ (fun x => by simp [e])

/-- **Learning a hidden renaming from separated singleton correlations.**
Let a real table $g$ on the uniform $n$-bit sign cube be obtained from a known table $f$ by
renaming coordinates by a permutation $\sigma$: $g(x)=f(x\circ\sigma^{-1})$. Approximate
each singleton Fourier coefficient of both tables with absolute error at most a real tolerance $e$.
If distinct singleton coefficients of $f$ differ by more than $4e$, then at every position
$i$ the estimate for $g$ lies within $2e$ of exactly one template estimate, at $\sigma(i)$.
In particular no other permutation matches every position within that tolerance. This
recovers the renaming, not just equivalence of the tables.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 1.30(a,d), p. 39, asks about permutation of coefficients and
canonical forms with distinct singletons. Proposition 3.30, p. 80, estimates one Fourier
coefficient of a sign function. The robust recovery criterion from separated estimates of real
tables is proved here. -/
theorem recover_coordinate_permutation {n : ℕ} (f g : BoolCube n → ℝ) (σ : Equiv.Perm (Fin n))
    (renamed : ∀ x, g x = f (x ∘ σ.symm)) (a b : Fin n → ℝ) (e : ℝ)
    (template : ∀ i, |a i - boolFourierCoeff n f {i}| ≤ e)
    (sample : ∀ i, |b i - boolFourierCoeff n g {i}| ≤ e)
    (gap : ∀ i j : Fin n, i ≠ j → 4*e < |boolFourierCoeff n f {i}-boolFourierCoeff n f {j}|) :
    (∀ i j, |b i-a j| ≤ 2*e ↔ j=σ i) ∧
      ∀ τ : Equiv.Perm (Fin n), (∀ i, |b i-a (τ i)| ≤ 2*e) → τ=σ := by
  classical
  have tr i : boolFourierCoeff n g {i} = boolFourierCoeff n f {σ i} := by
    rw [funext renamed]; exact single_rename ..
  have unique i j : |b i-a j| ≤ 2*e ↔ j=σ i := by
    have left := abs_le.mp (sample i); rw [tr] at left
    have right := abs_le.mp (template j)
    constructor
    · intro near; by_contra ne
      have big := gap j (σ i) ne
      rcases lt_abs.mp big with h|h <;> have dist := abs_le.mp near <;> linarith
    · rintro rfl; apply abs_le.mpr; constructor <;> linarith
  exact ⟨unique,fun τ h => Equiv.ext fun i => (unique i _).mp (h i)⟩

end BooleanCube
