/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic

/-!
# Divisor structure of the reversal-symmetry lag tail

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan studies walks by applying their transition
matrices. The arithmetic structure of reversible observation lags for possibly singular tables is
local.
-/

@[expose] public section

namespace MathlibExt.Probability.ReversalLagTailDivisor
open Matrix

private theorem strip {I : Type*} [Fintype I] {B X : Matrix I I ℝ} (herm : Bᴴ = B)
    (zero : B * (B * X) = 0) : B * X = 0 := by
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [conjTranspose_mul,herm,mul_assoc,zero,mul_zero]

private abbrev agrees {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) (k : ℕ) :=
  A^k=Aᴴ^k

private theorem advance {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ)
    (m k : ℕ) (base : agrees A m) (late : m ≤ k) : agrees A (k + m) ↔ agrees A k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le late
  let B := A^m
  have hm : B=Aᴴ^m := base
  have herm : Bᴴ=B := by rw [show B=A^m from rfl,conjTranspose_pow,←base]
  constructor
  · intro high; let X := A^j-Aᴴ^j
    have eq : B*(B*X)=0 := by
      dsimp only [X]; rw [mul_sub,mul_sub,sub_eq_zero]
      calc
        _ = A^(m+(m+j)) := by rw [pow_add,pow_add]
        _ = Aᴴ^(m+(m+j)) := by simpa only [Nat.add_comm (m+j) m] using high
        _ = _ := by rw [hm,pow_add,pow_add]
    have v := strip herm eq; dsimp only [X] at v; rw [mul_sub,sub_eq_zero] at v
    change A^(m+j)=Aᴴ^(m+j); rw [pow_add,pow_add,←hm]; exact v
  · intro h; change A^(m+j+m)=Aᴴ^(m+j+m); rw [pow_add A (m+j) m,pow_add Aᴴ (m+j) m,h,base]

private theorem tail {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) (h : ℕ) (pos :
    0 < h)
    (pilot : (A ^ h).IsHermitian) :
    ∃ d : ℕ, 0<d ∧ d∣h ∧ ∀ t : ℕ,(A^(h+t)).IsHermitian ↔ d∣t := by
  classical
  have convertR (t : ℕ) : (A^t).IsHermitian ↔ agrees A t := by
    change (A^t)ᴴ=A^t ↔ A^t=Aᴴ^t; rw [conjTranspose_pow,eq_comm]
  have base := (convertR h).1 pilot
  have doubled := (advance A h h base le_rfl).2 base
  have existsHit : ∃ v : ℕ, 0<v ∧ agrees A (h+v) := ⟨h,pos,doubled⟩
  let d := Nat.find existsHit
  have prop : 0<d ∧ agrees A (h+d) := Nat.find_spec existsHit
  have small : d≤h := Nat.find_min' existsHit ⟨pos,doubled⟩
  have shift (s : ℕ) : agrees A (h+(s+d)) ↔ agrees A (h+s) := by
    let u := h+s; let v := h+d
    have a := advance A h (u+d) base (by dsimp [u]; omega)
    have b := advance A h (u+v) base (by dsimp [u,v]; omega)
    have c := advance A v (u+h) prop.2 (by dsimp [u,v]; omega)
    have e := advance A h u base (by dsimp [u]; omega)
    have av : u+d+h=u+v := by dsimp [v]; omega
    have cv : u+v+h=u+h+v := by omega
    rw [av] at a; rw [cv] at b
    simpa only [u,Nat.add_assoc] using a.symm.trans (b.symm.trans (c.trans e))
  have iterate (s j : ℕ) : agrees A (h+(s+j*d)) ↔ agrees A (h+s) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul,←Nat.add_assoc s (j*d) d,shift,ih]
  have exactHit (t : ℕ) : agrees A (h+t) ↔ d∣t := by
    have eq := iterate (t%d) (t/d); rw [Nat.mul_comm (t/d) d,Nat.mod_add_div] at eq
    rw [eq,Nat.dvd_iff_mod_eq_zero]; constructor
    · intro hit; by_contra nz
      have bound : d≤t%d := Nat.find_min' existsHit ⟨Nat.pos_of_ne_zero nz,hit⟩
      exact (Nat.mod_lt t prop.1).not_ge bound
    · intro zero; simpa only [zero,Nat.add_zero] using base
  exact ⟨d,prop.1,(exactHit h).1 doubled,fun t ↦ (convertR _).trans (exactHit t)⟩

/-- **Reversal-symmetric positive lags form a delayed divisor class.**
A nonsymmetric finite real transition table passes the symmetry test at some positive
lag. Let $h$ be the first positive lag that passes. There is a positive divisor $d$ of
$h$ such that a positive lag passes exactly when it is at least $h$ and divisible by
$d$. The first passing lag after $h$ is thus $h+d$, visible by $2h$. Early multiples
of $d$ can genuinely fail. For a walk with known positive stationary masses the same
symmetry test applies in stationary coordinates, after conjugating by the diagonal of
their square roots. The matrix need not be invertible or the walk aperiodic; the
algebraic statement does not require nonnegative entries or row normalization.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan studies walks via powers of their
transition matrices. The onset and divisor classification for reversal tests is local. -/
theorem schedule {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ)
    (early : ¬A.IsHermitian) (seen : ∃ k : ℕ, 0 < k ∧ (A ^ k).IsHermitian) :
    ∃ h d : ℕ, 2 ≤ h ∧ 0 < d ∧ d ∣ h ∧ ∀ k : ℕ, 0 < k →
      ((A^k).IsHermitian ↔ h ≤ k ∧ d ∣ k) := by
  classical
  let h := Nat.find seen
  have hit : 0 < h ∧ (A^h).IsHermitian := Nat.find_spec seen
  have big : 2 ≤ h := by
    by_contra! small
    have eq : h=1 := by omega
    exact early (by simpa [eq] using hit.2)
  obtain ⟨d,pos,divides,period⟩ := tail A h hit.1 hit.2
  refine ⟨h,d,big,pos,divides,?_⟩; intro k pk
  by_cases late : h ≤ k
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le late
    rw [period]; simp [Nat.dvd_add_right divides]
  · have absent : ¬(A^k).IsHermitian := fun v ↦ late (Nat.find_min' seen ⟨pk,v⟩)
    exact ⟨fun v ↦ False.elim (absent v),fun v ↦ False.elim (late v.1)⟩

end MathlibExt.Probability.ReversalLagTailDivisor
