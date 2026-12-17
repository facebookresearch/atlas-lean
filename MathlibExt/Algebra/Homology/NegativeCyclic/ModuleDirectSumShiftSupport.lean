/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.ModuleDirectSumShiftTower
public import Mathlib.Data.Finset.Lattice.Fold
meta import Lean.Elab.Tactic.Omega

/-!
# The finite-support obstruction for the original direct-sum shift difference

For a ring $R$ and an $R$-module $M$, put $V=\mathbb N\to_0M$ and let $s(e_i)=e_{i+1}$.
Suppose an actual family $v_N\in V$ solves
$v_N-s(v_{N+1})=ae_0$ for every $N\ge0$.
The zeroth coordinate gives $(v_N)_0=a$, and the successor coordinates give
$(v_N)_{i+1}=(v_{N+1})_i$. Hence every coefficient of $v_0$ equals $a$.

Finite support of the original row $v_0$ then forces $a=0$. In particular the
constant coefficient family $(ae_0)_N$ has no shift-difference preimage for
$a\ne0$. No nonzero cokernel or kernel class is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CochainComplex.NegativeCyclic

variable (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M]

/-- **Original zeroth-coordinate consequence of the shift-difference recurrence.**

For a family $v_N\in V$ satisfying $v_N-s(v_{N+1})=ae_0$, the original
zeroth coordinate is $(v_N)_0=a$ at every stage.

Source: derived here. -/
theorem moduleDirectSumDifference_zero_coordinate (a : M) (v : ℕ → ℕ →₀ M)
    (hv : ∀ N : ℕ, v N - moduleDirectSumShift R M (v (N + 1)) = Finsupp.single 0 a)
    (N : ℕ) : v N 0 = a := by
  have h := congrArg (fun z : ℕ →₀ M => z 0) (hv N)
  change v N 0 - moduleDirectSumShift R M (v (N + 1)) 0 = (Finsupp.single 0 a) 0 at h
  simpa only [moduleDirectSumShift_zero, Finsupp.single_eq_same, sub_zero] using h

/-- **Original successor-coordinate consequence of the shift-difference recurrence.**

For the same family and every $i,N\ge0$, the original equation gives
$(v_N)_{i+1}=(v_{N+1})_i$. The original shift and finite-support coordinates
are retained.

Source: derived here. -/
theorem moduleDirectSumDifference_succ_coordinate (a : M) (v : ℕ → ℕ →₀ M)
    (hv : ∀ N : ℕ, v N - moduleDirectSumShift R M (v (N + 1)) = Finsupp.single 0 a)
    (N i : ℕ) : v N (i + 1) = v (N + 1) i := by
  have h := congrArg (fun z : ℕ →₀ M => z (i + 1)) (hv N)
  change v N (i + 1) - moduleDirectSumShift R M (v (N + 1)) (i + 1) =
    (Finsupp.single 0 a) (i + 1) at h
  have hsingle : (Finsupp.single 0 a : ℕ →₀ M) (i + 1) = 0 := by simp
  rw [moduleDirectSumShift_succ, hsingle] at h
  exact sub_eq_zero.mp h

/-- **Every original row coordinate is forced to equal the same module coefficient.**

For the actual recurrence family, $(v_N)_i=a$ for every $N,i\ge0$.
The equality follows by induction on the original coefficient index, not by
assuming an infinite-support solution.

Source: derived here. -/
theorem moduleDirectSumDifference_all_coordinates (a : M) (v : ℕ → ℕ →₀ M)
    (hv : ∀ N : ℕ, v N - moduleDirectSumShift R M (v (N + 1)) = Finsupp.single 0 a)
    (i N : ℕ) : v N i = a := by
  induction i generalizing N with
  | zero => exact moduleDirectSumDifference_zero_coordinate R M a v hv N
  | succ i ih =>
      exact (moduleDirectSumDifference_succ_coordinate R M a v hv N i).trans (ih (N + 1))

/-- **Finite support forces a solvable constant-input recurrence to have zero coefficient.**

For actual finitely supported rows $v_N$, the equations
$v_N-s(v_{N+1})=ae_0$ imply $a=0$. A coefficient beyond the finite support
of the original zeroth row is zero, while the recurrence forces it to equal $a$.

Source: derived here. -/
theorem moduleDirectSumDifference_coefficient_eq_zero (a : M) (v : ℕ → ℕ →₀ M)
    (hv : ∀ N : ℕ, v N - moduleDirectSumShift R M (v (N + 1)) = Finsupp.single 0 a) :
    a = 0 := by
  classical
  let i := (v 0).support.sup id + 1
  have hi : i ∉ (v 0).support := by
    intro hmem
    have hle : i ≤ (v 0).support.sup id := Finset.le_sup hmem
    dsimp only [i] at hle
    omega
  have hzero : v 0 i = 0 := by
    by_contra hn
    exact hi (Finsupp.mem_support_iff.mpr hn)
  exact (moduleDirectSumDifference_all_coordinates R M a v hv i 0).symm.trans hzero

/-- **Nonzero original coefficient input has no actual shift-difference preimage.**

For $a\ne0$, no family of original finite-support rows solves
$v_N-s(v_{N+1})=ae_0$ at every stage. This is the precise non-ML support
obstruction used to construct a nonzero native Roos class.

Source: derived here. -/
theorem moduleDirectSumDifference_no_preimage (a : M) (ha : a ≠ 0) :
    ¬ ∃ v : ℕ → ℕ →₀ M,
      ∀ N : ℕ, v N - moduleDirectSumShift R M (v (N + 1)) = Finsupp.single 0 a := by
  rintro ⟨v, hv⟩
  exact ha (moduleDirectSumDifference_coefficient_eq_zero R M a v hv)

end CochainComplex.NegativeCyclic
