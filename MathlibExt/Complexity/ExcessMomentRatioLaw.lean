/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Successive second-to-first excess ratios recognize a bounded positive-integer loss.**
Index masses from the largest loss $N+1$ down to one. Start the deductible one below
the maximum and lower it one step at a time. The readings are the ratios of the second
excess moment to the first. A prefix sum gives the survival function and another gives
the first excess moment. The second moment accumulates consecutive first moments, by
the odd-number increments of a square. For a unit initial reading and later readings
above one, one boundary inequality and a test on each consecutive triple of readings
decide feasibility. Second differences then give the masses.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, uses expectation under a finite product law. The
inversion of a bounded lattice loss from conditional excess-moment ratios is proved here. -/
theorem excess_moment_ratio_law (N : ℕ) (R : ℕ → ℝ) (r0 : R 0 = 1)
    (gt : ∀ i < N, 1 < R (i + 1)) :
    let S := fun (u : ℕ → ℝ) i => ∑ j∈range (i+1),u j
    let D := fun (u : ℕ → ℝ) (i : ℕ) => u i-(if i=0 then 0 else u (i-1))
    let A := fun u => S (S u); let B := fun u i => 2*S (A u) i-A u i
    let a : ℕ → ℝ := Nat.rec 1 (fun i h => h*(R i+1)/(R (i+1)-1))
    let q := D (D a); let Z := D a N
    let fit := fun u => 0<u 0 ∧ (∀ i≤N,0≤u i) ∧ S u N=1 ∧ ∀ i≤N,B u i=R i*A u i
    let localOK := (1≤N → R 1≤2) ∧ ∀ i,i+2≤N →
      2≤(R (i+1)+1)/(R (i+2)-1)+(R (i+1)-1)/(R i+1)
    ((∃ u,fit u) ↔ localOK) ∧
      ∀ u,fit u ↔ (∀ i≤N,0≤q i) ∧ ∀ i≤N,u i=q i/Z := by
  intro S D A B a q Z fit localOK
  have s0 u : S u 0=u 0 := by simp [S]
  have ss u i : S u (i+1)=S u i+u (i+1) := sum_range_succ _ _
  have d0 u : D u 0=u 0 := by simp [D]
  have ds u i : D u (i+1)=u (i+1)-u i := by simp [D]
  have inverse u i : S (D u) i=u i := by
    induction i with
    | zero => rw [s0,d0]
    | succ i ih => rw [ss,ih,ds]; ring
  have raw0 : a 0=1 := rfl
  have raw i : a (i+1)=a i*(R i+1)/(R (i+1)-1) := rfl
  have q0 : q 0=1 := by change D (D a) 0=1; rw [d0,d0,raw0]
  have sumQ i : S q i=D a i := inverse _ _
  have firstQ i : A q i=a i := by
    change S (S q) i=a i; rw [show S q=D a by funext j; exact sumQ j,inverse]
  have linear u v k i (agree : ∀ j ≤ i,u j=k*v j) : S u i=k*S v i := by
    dsimp only [S]; rw [mul_sum]
    exact sum_congr rfl fun j hj => agree j (Nat.le_of_lt_succ (mem_range.mp hj))
  have forward u (h : fit u) : (∀ i≤N,0≤q i) ∧ ∀ i≤N,u i=q i/Z := by
    obtain ⟨pu,nn,unit,e⟩ := h
    have first i (hi : i≤N) : A u i=u 0*a i := by
      induction i with
      | zero => change S (S u) 0=_; rw [s0,s0,raw0,mul_one]
      | succ i ih =>
        have l := e i (by omega); have r := e (i+1) hi; dsimp only [B] at l r; rw [ss] at r
        rw [raw,←mul_div_assoc,←mul_assoc,←ih (by omega)]
        apply (eq_div_iff (sub_ne_zero.mpr (gt i (by omega)).ne')).mpr; linear_combination l-r
    have surv i (hi : i≤N) : S u i=u 0*D a i := by
      cases i with
      | zero => rw [s0,d0,raw0,mul_one]
      | succ i => have e := first (i+1) hi; change S (S u) (i+1)=_ at e; rw [ss] at e
                  rw [ds]; linear_combination e-first i (by omega)
    have mass i (hi : i≤N) : u i=u 0*q i := by
      cases i with
      | zero => rw [q0,mul_one]
      | succ i => have e := surv (i+1) hi; rw [ss] at e; change _=u 0*D (D a) (i+1)
                  rw [ds]; linear_combination e-surv i (by omega)
    have norm := surv N le_rfl; rw [unit] at norm; change 1=u 0*Z at norm
    have pz : Z≠0 := by rintro zero; rw [zero,mul_zero] at norm; norm_num at norm
    exact ⟨fun i hi => nonneg_of_mul_nonneg_right ((mass i hi) ▸ nn i hi) pu,
      fun i hi => (eq_div_iff pz).mpr (by rw [mass i hi]; linear_combination -q i*norm)⟩
  have back u (nn : ∀ i≤N,0≤q i) (eq : ∀ i≤N,u i=q i/Z) : fit u := by
    have pz : 0<Z := by
      rw [show Z=S q N from (sumQ _).symm]; apply sum_pos'
      · exact fun j hj => nn j (by simpa using hj)
      · exact ⟨0,by simp,by rw [q0]; norm_num⟩
    have rel i (hi : i≤N) : S u i=Z⁻¹*S q i :=
      linear u q _ i fun j hj => by rw [eq j (hj.trans hi),div_eq_inv_mul]
    have aa i (hi : i≤N) : A u i=Z⁻¹*a i := by
      rw [←firstQ]; exact linear _ _ _ i fun j hj => rel j (hj.trans hi)
    have bb i (hi : i≤N) : B u i=R i*A u i := by
      induction i with
      | zero => dsimp only [B]; rw [s0,r0]; ring
      | succ i ih =>
        have prev := ih (by omega); dsimp only [B] at prev ⊢; rw [ss]
        have e := (eq_div_iff (sub_ne_zero.mpr (gt i (by omega)).ne')).mp (raw i)
        rw [aa (i+1) hi]; rw [aa i (by omega)] at prev
        linear_combination prev-Z⁻¹*e
    exact ⟨by rw [eq 0 (by omega),q0]; positivity,fun i hi => eq i hi ▸ div_nonneg (nn i hi) pz.le,
      by rw [rel N le_rfl,sumQ,show D a N=Z from rfl,inv_mul_cancel₀ pz.ne'],bb⟩
  have pr i (hi : i≤N) : 0<R i := by
    cases i with
    | zero => rw [r0]; norm_num
    | succ i => linarith only [gt i (by omega)]
  have posA i (hi : i≤N) : 0<a i := by
    induction i with
    | zero => rw [raw0]; norm_num
    | succ i ih =>
      rw [raw]; exact div_pos (mul_pos (ih (by omega)) (add_pos (pr i (by omega)) one_pos))
        (sub_pos.mpr (gt i (by omega)))
  have first (hn : 1≤N) : 0≤q 1 ↔ R 1≤2 := by
    change 0≤D (D a) (0+1) ↔ _; rw [ds,ds,d0,raw,r0,raw0]
    have h := sub_pos.mpr (gt 0 (by omega)); norm_num only [Nat.reduceAdd] at *
    rw [sub_nonneg,le_sub_iff_add_le,le_div_iff₀ h]; constructor <;> intro v <;> linarith only [v]
  have step i (hi : i+2≤N) : 0≤q (i+2) ↔
      2≤(R (i+1)+1)/(R (i+2)-1)+(R (i+1)-1)/(R i+1) := by
    have p := posA (i+1) (by omega); have t := sub_pos.mpr (gt (i+1) (by omega))
    have u := add_pos (pr i (by omega)) one_pos
    have a0 := (eq_div_iff (sub_pos.mpr (gt i (by omega))).ne').mp (raw i)
    have id : q (i+2)=a (i+1)*((R (i+1)+1)/(R (i+2)-1)+(R (i+1)-1)/(R i+1)-2) := by
      change D (D a) (i+1+1)=_; rw [ds,ds,ds,raw (i+1)]; field_simp [t.ne',u.ne']
      linear_combination -(R (i+2)-1)*a0
    rw [id,mul_nonneg_iff_of_pos_left p,sub_nonneg]
  have admissible : (∀ i≤N,0≤q i) ↔ localOK := by
    refine ⟨fun h => ⟨fun hn => (first hn).mp (h _ hn),fun i hi => (step i hi).mp (h _ hi)⟩,?_⟩
    rintro ⟨one,many⟩ i hi; cases i with
    | zero => rw [q0]; norm_num
    | succ i => cases i with
      | zero => exact (first hi).mpr (one hi)
      | succ i => exact (step _ hi).mpr (many _ hi)
  exact ⟨⟨fun ⟨u,h⟩ => admissible.mp (forward u h).1,fun h =>
    ⟨fun j => q j/Z,back _ (admissible.mpr h) (fun _ _ => rfl)⟩⟩,
    fun u => ⟨forward u,fun ⟨nn,eq⟩ => back u nn eq⟩⟩

end MathlibExt.Probability
