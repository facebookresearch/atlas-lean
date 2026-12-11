/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Biased sampling in polynomial identity tests

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4 and its univariate case, p. 14. Vadhan gives the root-count bound and the uniform
sampling estimate. The weighted optimization and exact attainment by a root product are derived
here.
-/

@[expose] public section
namespace MathlibExt.Probability.WeightedPolynomialRootBudget
open Finset Polynomial
variable {F : Type*} [Field F] [DecidableEq F]

/-- **Failure mass on an evaluation grid.** Sum the sampling weights at all grid points
where the polynomial vanishes. Weights summing to one give the failure probability of a
one-point identity test against this candidate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4 and its univariate case, p. 14. Lemma 2.4 bounds the error for uniform samples.
This score allows unequal point probabilities. -/
noncomputable def fail (S : Finset F) (w : F → ℝ) (p : F[X]) := ∑ x ∈ S with p.eval x=0,w x

/-- **Exact worst weighted root mass.** Given a finite grid in a field and a degree ceiling $d$,
a nonzero polynomial in one variable can vanish on any chosen subset of at most $d$ grid points,
and on no larger one. Thus the optimum equals the heaviest admissible subset, including an
empty one. An optimal subset never contains a lighter atom while omitting a heavier one.
With nonnegative unit-mass weights this is a sharp false-accept probability, not just a
union bound. The algebraic maximization does not need normalized or positive weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4 and its univariate case, p. 14. Vadhan invokes the degree bound for distinct
roots. The weighted maximization and its attaining polynomial are derived here. -/
theorem worst (S : Finset F) (w : F → ℝ) (d : ℕ) :
    ∃ T ⊆ S, T.card ≤ d ∧ ∃ p : F[X], p ≠ 0 ∧ p.natDegree ≤ d ∧ fail S w p = ∑ x ∈ T,w x ∧
      (∀ g : F[X], g ≠ 0 → g.natDegree ≤ d → fail S w g ≤ fail S w p) ∧
      ∀ x ∈ T, ∀ y ∈ S \ T, w y ≤ w x := by
  classical
  let C := S.powerset.filter (fun T ↦ T.card ≤ d)
  have empty : ∅ ∈ C := by simp [C]
  obtain ⟨T,mem,maxim⟩ := C.exists_max_image (fun U ↦ ∑ i ∈ U,w i) ⟨_,empty⟩
  obtain ⟨sub,le⟩ := mem_filter.mp mem; have ts := mem_powerset.mp sub
  let p : F[X] := ∏ x ∈ T, (X - Polynomial.C x)
  have nz : p ≠ 0 := prod_ne_zero_iff.mpr fun x _ ↦ X_sub_C_ne_zero x
  have deg : p.natDegree = T.card := by simp [p]
  have roots : S.filter (fun x ↦ p.eval x=0) = T := by
    ext x
    have ev : p.eval x = 0 ↔ x ∈ T := by simp [p,eval_prod,prod_eq_zero_iff,sub_eq_zero]
    rw [mem_filter,ev]; exact and_iff_right_of_imp fun h ↦ ts h
  have fp : fail S w p = ∑ x ∈ T,w x := by unfold fail; rw [roots]
  refine ⟨T,ts,le,p,nz,deg.le.trans le,fp,?_,?_⟩
  · intro g gn gd; rw [fp]; apply maxim; apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (filter_subset ..),?_⟩
    apply le_trans _ gd; apply card_le_degree_of_subset_roots; intro x hx
    exact (mem_roots gn).mpr (mem_filter.mp hx).2
  · intro x hx y hy; obtain ⟨ys,yt⟩ := mem_sdiff.mp hy
    let U := insert y (T.erase x); have ny : y ∉ T.erase x := fun h ↦ yt (mem_of_mem_erase h)
    have lc : U.card ≤ d := by
      have pos := card_pos.mpr ⟨_,hx⟩; change (insert y (T.erase x)).card ≤ d
      rw [card_insert_of_notMem ny,card_erase_of_mem hx]; omega
    have uc : U ∈ C :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ys ((erase_subset ..).trans ts)),lc⟩
    have m := maxim U uc; dsimp [U] at m; rw [sum_insert ny] at m
    have eq := sum_erase_add T w hx; linarith

end MathlibExt.Probability.WeightedPolynomialRootBudget
