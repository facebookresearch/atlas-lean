/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.FinsuppShift
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public meta import Lean.Elab.Tactic.Omega

/-!
# Nonconstant finite-support classes for the native tail map

The original coefficient world is F2 and the original prepend-zero shift.
The diagonal sequence puts one in coefficient n+r at time n. Its standard
difference has no finitely supported preimage: lower coordinates vanish,
while the recurrence forces one in all later coordinates of one parity.

The same proof applies to the sum of the offset-zero and offset-one
diagonals. Their actual difference-cokernel classes and canonical native
R1lim classes are consequently nonzero and distinct. No class or cokernel
isomorphism is postulated, and the public vector-shift engine is reused.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite LinearMap.SequentialFinsupp

namespace SequentialTailFinsuppClasses

abbrev k := ZMod 2
abbrev V := ℕ →₀ k
abbrev T : V →ₗ[k] V := vectorShift (R := k)
abbrev A := LinearEndomorphismTower.tower T
abbrev D := LinearEndomorphismTower.differenceMorphism T

def diagonal (r : ℕ) : ℕ → V := fun n => Finsupp.single (n + r) (1 : k)
def sumDiagonal : ℕ → V := fun n => diagonal 0 n + diagonal 1 n

private theorem coordinate_eq {a y : ℕ → V} (h : standardDifference (R := k) a = y) (n j : ℕ) :
    a n j - vectorShift (R := k) (a (n + 1)) j = y n j := by
  simpa only [standardDifference_apply, Finsupp.sub_apply] using congrArg (fun f => f n j) h

private theorem lower_zero {a y : ℕ → V} (r : ℕ) (h : standardDifference (R := k) a = y)
    (hl : ∀ n j : ℕ, j < n + r → y n j = 0) : ∀ j n : ℕ, j < n + r → a n j = 0 := by
  intro j
  induction j with
  | zero =>
    intro n hj
    have hc := coordinate_eq h n 0
    rw [vectorShift_zero, sub_zero, hl n 0 hj] at hc
    exact hc
  | succ j ih =>
    intro n hj
    have hc := coordinate_eq h n (j + 1)
    rw [vectorShift_succ, ih (n + 1) (by omega), sub_zero, hl n (j + 1) hj] at hc
    exact hc

private theorem shifted_lower_zero {a y : ℕ → V} (r : ℕ)
    (h : standardDifference (R := k) a = y)
    (hl : ∀ n j : ℕ, j < n + r → y n j = 0) (n j : ℕ) (hj : j < n + r + 2) :
    vectorShift (R := k) (a (n + 1)) j = 0 := by
  cases j with
  | zero => exact vectorShift_zero _
  | succ j =>
    rw [vectorShift_succ]
    exact lower_zero r h hl j (n + 1) (by omega)

private theorem parity_forced {a y : ℕ → V} (r : ℕ)
    (h : standardDifference (R := k) a = y)
    (hl : ∀ n j : ℕ, j < n + r → y n j = 0)
    (hb : ∀ n : ℕ, y n (n + r) = 1)
    (hg : ∀ n t : ℕ, y n (n + r + 2 * t + 2) = 0) :
    ∀ t n : ℕ, a n (n + r + 2 * t) = 1 := by
  intro t
  induction t with
  | zero =>
    intro n
    have hc := coordinate_eq h n (n + r)
    rw [shifted_lower_zero r h hl n (n + r) (by omega), sub_zero, hb] at hc
    simpa only [Nat.mul_zero, Nat.add_zero] using hc
  | succ t ih =>
    intro n
    have hc := coordinate_eq h n (n + r + 2 * (t + 1))
    have hj : n + r + 2 * (t + 1) = ((n + 1) + r + 2 * t) + 1 := by omega
    have hs : vectorShift (R := k) (a (n + 1)) (n + r + 2 * (t + 1)) = 1 := by
      rw [hj, vectorShift_succ]
      exact ih (n + 1)
    have hy : y n (n + r + 2 * (t + 1)) = 0 := by
      simpa only [Nat.mul_succ, Nat.add_assoc] using hg n t
    rw [hs, hy] at hc
    exact sub_eq_zero.mp hc

private theorem not_range_of_pattern (r : ℕ) (y : ℕ → V)
    (hl : ∀ n j : ℕ, j < n + r → y n j = 0)
    (hb : ∀ n : ℕ, y n (n + r) = 1)
    (hg : ∀ n t : ℕ, y n (n + r + 2 * t + 2) = 0) :
    y ∉ LinearMap.range (standardDifference (R := k)) := by
  rintro ⟨a, ha⟩
  let t := (a 0).support.sup (fun i : ℕ => i) + 1
  have hp := parity_forced r ha hl hb hg t 0
  have hn : r + 2 * t ∉ (a 0).support := by
    intro hmem
    have hbound := Finset.le_sup (s := (a 0).support) (f := fun i : ℕ => i) hmem
    change r + 2 * ((a 0).support.sup (fun i : ℕ => i) + 1) ≤
      (a 0).support.sup (fun i : ℕ => i) at hbound
    omega
  have hz := Finsupp.notMem_support_iff.mp hn
  have hp' : a 0 (r + 2 * t) = 1 := by simpa only [Nat.zero_add] using hp
  exact one_ne_zero (hp'.symm.trans hz)

theorem diagonal_not_range (r : ℕ) : diagonal r ∉ LinearMap.range (standardDifference (R := k)) := by
  apply not_range_of_pattern r
  · intro n j hj
    simp only [diagonal, Finsupp.single_apply, if_neg (by omega : n + r ≠ j)]
  · intro n
    simp only [diagonal, Finsupp.single_eq_same]
  · intro n t
    simp only [diagonal, Finsupp.single_apply, if_neg (by omega : n + r ≠ n + r + 2 * t + 2)]

theorem sumDiagonal_not_range : sumDiagonal ∉ LinearMap.range (standardDifference (R := k)) := by
  apply not_range_of_pattern 0
  · intro n j hj
    simp only [sumDiagonal, diagonal, Finsupp.add_apply, Finsupp.single_apply,
      if_neg (by omega : n + 0 ≠ j), if_neg (by omega : n + 1 ≠ j), zero_add]
  · intro n
    simp only [sumDiagonal, diagonal, Finsupp.add_apply, Finsupp.single_apply,
      Nat.add_zero, if_pos rfl, if_neg (by omega : n + 1 ≠ n), add_zero]
  · intro n t
    simp only [sumDiagonal, diagonal, Finsupp.add_apply, Finsupp.single_apply,
      if_neg (by omega : n + 0 ≠ n + 0 + 2 * t + 2),
      if_neg (by omega : n + 1 ≠ n + 0 + 2 * t + 2), zero_add]

def cokernelClass (y : ℕ → V) : cokernel D := (cokernel.π D).hom y

private theorem cokernelClass_ne_zero {y : ℕ → V}
    (hy : y ∉ LinearMap.range (standardDifference (R := k))) : cokernelClass y ≠ 0 := by
  intro h
  have hq := congrArg (fun z => (ModuleCat.cokernelIsoRangeQuotient D).hom.hom z) h
  rw [map_zero] at hq
  change (cokernel.π D ≫ (ModuleCat.cokernelIsoRangeQuotient D).hom).hom y = 0 at hq
  rw [ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom] at hq
  exact hy (Submodule.Quotient.mk_eq_zero.mp hq)

theorem diagonalClass_ne_zero (r : ℕ) : cokernelClass (diagonal r) ≠ 0 :=
  cokernelClass_ne_zero (diagonal_not_range r)

theorem diagonalClasses_distinct : cokernelClass (diagonal 0) ≠ cokernelClass (diagonal 1) := by
  intro h
  have hz : cokernelClass sumDiagonal = 0 := by
    change (cokernel.π D).hom (diagonal 0 + diagonal 1) = 0
    rw [map_add, ← h]
    change cokernelClass (diagonal 0) + cokernelClass (diagonal 0) = 0
    rw [← two_smul k, show (2 : k) = 0 by decide, zero_smul]
  exact cokernelClass_ne_zero sumDiagonal_not_range hz

def derivedClass (r : ℕ) :=
  (LinearEndomorphismTower.differenceCokernelIsoRightDerived T).hom.hom (cokernelClass (diagonal r))

theorem derivedClass_ne_zero (r : ℕ) : derivedClass r ≠ 0 := by
  intro h
  have hh := congrArg (fun z => (LinearEndomorphismTower.differenceCokernelIsoRightDerived T).inv.hom z) h
  exact diagonalClass_ne_zero r (by simpa only [derivedClass, ModuleCat.inv_hom_apply, map_zero] using hh)

theorem derivedClasses_distinct : derivedClass 0 ≠ derivedClass 1 := by
  intro h
  have hh := congrArg (fun z => (LinearEndomorphismTower.differenceCokernelIsoRightDerived T).inv.hom z) h
  exact diagonalClasses_distinct (by simpa only [derivedClass, ModuleCat.inv_hom_apply] using hh)

end SequentialTailFinsuppClasses
