/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! # Marginal-preserving deviations on three recommendations -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.StationaryDeviationCycles
open Finset

/-- **Stationary rerouting flows.** Index three recommended actions cyclically. On the
edge from $i$ to $i+1$ send mass $u_i$ forward and $v_i$ backward. At action $i$, outgoing
mass may not exceed the available recommendation mass $p_i$; unused mass follows the
original recommendation. The rerouting preserves every action frequency if inflow equals
outflow at each vertex, or equivalently if $u_i-v_i$ is constant around the triangle.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 7.2.3, p. 143, compares the payoff
of following a recommendation with deviating. The marginal-preserving flows are defined here. -/
def Feasible (p u v : Fin 3 → ℝ) := (∀ i, 0 ≤ u i ∧ 0 ≤ v i ∧ u i + v (i - 1) ≤ p i) ∧
  ∃ z, ∀ i, u i - v i=z

/-- **Maximum gain per changed recommendation.** Let $a_i,b_i$ be the expected gains per
unit rerouted forward and backward on edge $i$, each conditional on its source action.
All three action masses are positive. Among stationary deviations that move positive mass,
the greatest total gain divided by moved mass is the maximum of five numbers: the three
pair averages $(a_i+b_i)/2$, and the two triangle averages $\sum a_i/3$ and $\sum b_i/3$.
Negative gains are allowed. Thus preserving the recommendation frequencies rules out all
profitable deviations exactly when these five numbers are nonpositive. If masses are not
normalized the same ratio holds, since common scaling does not change the optimization.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 7.2.3, p. 143, concerns conditional
deviation incentives. The sharp frequency-preserving gain ratio is proved here. -/
theorem maximum (p a b : Fin 3 → ℝ) (pos : ∀ i, 0 < p i) :
    let P := fun i => (a i + b i) / 2; let A := (∑ i, a i) / 3; let B := (∑ i, b i) / 3
    let mass := fun u v : Fin 3 → ℝ => ∑ i, (u i + v i)
    let gain := fun (u v : Fin 3 → ℝ) => ∑ i, (a i * u i + b i * v i)
    let rates := {r : ℝ | ∃ u v, Feasible p u v ∧ 0 < mass u v ∧ gain u v / mass u v=r}
    IsGreatest rates (max (univ.sup' univ_nonempty P) (max A B)) := by
  classical
  intro P A B mass gain rates
  let cap := univ.inf' univ_nonempty p
  obtain ⟨j, _, eq⟩ := exists_mem_eq_inf' (s := univ) univ_nonempty p
  have cp : 0 < cap := by change cap=p j at eq; rw [eq]; exact pos j
  have fits i : cap ≤ p i := inf'_le p (mem_univ i)
  let R := max (univ.sup' univ_nonempty P) (max A B)
  have lp i : a i + b i ≤ 2 * R := by
    have e : P i ≤ R := (le_sup' P (mem_univ i)).trans (le_max_left ..); dsimp [P] at e; linarith
  have ca : A ∈ rates := by
    refine ⟨fun _ => cap, fun _ => 0,⟨fun i => ⟨cp.le, le_rfl, by simpa using fits i⟩,
      cap, by simp⟩, ?_, ?_⟩
    · simp [mass, Fin.sum_univ_three]; linarith
    · dsimp [gain, mass, A]; simp only [add_zero, mul_zero, Fin.sum_univ_three]; field_simp; ring
  have cb : B ∈ rates := by
    refine ⟨fun _ => 0, fun _ => cap,⟨fun i => ⟨le_rfl, cp.le, by simpa using fits i⟩,
      -cap, by simp⟩, ?_, ?_⟩
    · simp [mass, Fin.sum_univ_three]; linarith
    · dsimp [gain, mass, B]; simp only [zero_add, mul_zero, Fin.sum_univ_three]; field_simp; ring
  have pairs k : P k ∈ rates := by
    let f := fun i => if i=k then cap else 0
    refine ⟨f, f,⟨?_, 0, by simp⟩, ?_, ?_⟩
    · intro i; have diff : i - 1 ≠ i := by fin_cases i <;> decide
      dsimp [f]; split_ifs <;> grind [fits i]
    · dsimp [mass, f]; simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true]; linarith
    · dsimp [gain, mass, f, P]
      simp only [sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
      field_simp; ring
  constructor
  · obtain ⟨k, _, ek⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty P
    have maxmem (x y : ℝ) (hx : x ∈ rates) (hy : y ∈ rates) : max x y ∈ rates := by
      rcases le_total x y with h | h
      · simpa [max_eq_right h] using hy
      · simpa [max_eq_left h] using hx
    rw [ek]; exact maxmem _ _ (pairs k) (maxmem _ _ ca cb)
  · rintro _ ⟨u, v,⟨nn, z, flow⟩, pm, rfl⟩; apply (div_le_iff₀ pm).2
    have bound (w : Fin 3 → ℝ) (nw : ∀ i, 0 ≤ w i) :
        (∑ i, (a i + b i) * w i) ≤ ∑ i, (2 * R) * w i :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (lp i) (nw i)
    have LA : A ≤ R := (le_max_left ..).trans (le_max_right ..)
    have LB : B ≤ R := (le_max_right ..).trans (le_max_right ..)
    dsimp only [mass, gain]; change _ ≤ R * _
    by_cases sign : 0 ≤ z
    · have repr i : u i=v i + z := by linarith [flow i]
      have q := bound v fun i => (nn i).2.1
      have add := mul_le_mul_of_nonneg_right LA sign
      simp only [repr, Fin.sum_univ_three] at ⊢; simp only [Fin.sum_univ_three] at q
      simp only [A, Fin.sum_univ_three] at add; linarith
    · have repr i : v i=u i + (-z) := by linarith [flow i]
      have q := bound u fun i => (nn i).1
      have add := mul_le_mul_of_nonneg_right LB (neg_nonneg.mpr (le_of_not_ge sign))
      simp only [repr, Fin.sum_univ_three] at ⊢; simp only [Fin.sum_univ_three] at q
      simp only [B, Fin.sum_univ_three] at add; linarith

end MathlibExt.GameTheory.StationaryDeviationCycles
