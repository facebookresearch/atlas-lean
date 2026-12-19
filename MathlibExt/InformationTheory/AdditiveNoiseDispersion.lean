/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators

namespace InformationTheory

open Real Finset

/-- **Uniform-input information variance of a finite additive-noise channel vanishes exactly
for uniform noise on its support.**
Let a finite additive commutative group of size $m$ carry a uniform input, and let the output
be the sum of that input and independent noise with law $p$. In every input row the information
density has mean $C=\sum_z p_z\log(mp_z)$ and variance $V=\sum_z p_z(\log(mp_z)-C)^2$,
in nats squared. The same variance holds under the joint law. It is zero precisely when all
positive noise masses agree; noise symbols of mass zero make no contribution.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §22.5, Theorem 22.2 and Remarks 22.1–22.2, pp. 435–436, give the single-use
variance and uniform noise on a subset as a zero-dispersion example. This formalization computes
each finite additive row and proves the converse: zero variance forces uniformity on the
support. Theorem 22.2 takes the channel dispersion under a capacity-achieving input; since the
uniform input achieves capacity for such channels, this $V$ is that dispersion, but this
identification is not proved here. Nor is an operational normal approximation.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem additive_noise_dispersion {G : Type*} [Fintype G] [AddCommGroup G] (p : G → ℝ)
    (hp : ∀ z, 0 ≤ p z) (pn : ∑ z, p z = 1) :
    let m := (Fintype.card G : ℝ)
    let q := fun y => (∑ x, p (y - x)) / m
    let info := fun x y => log (p (y - x) / q y)
    let C := ∑ z, p z * log (m * p z)
    let V := ∑ z, p z * (log (m * p z) - C) ^ 2
    (∀ y, q y = 1 / m) ∧ (∀ x, (∑ y, p (y - x) * info x y) = C ∧
      (∑ y, p (y - x) * (info x y - C) ^ 2) = V) ∧
      (∑ x, ∑ y, p (y - x) * (info x y - C) ^ 2 / m) = V ∧
      (V = 0 ↔ ∀ z u, 0 < p z → 0 < p u → p z = p u) := by
  intro m q info C V
  have m0 : 0<m := Nat.cast_pos.mpr Fintype.card_pos
  have unif y : q y=1/m := by
    dsimp only [q]; rw [← pn]; congr 1; exact Equiv.sum_comp (Equiv.subLeft y) p
  have ii x y : info x y=log (m*p (y-x)) := by
    dsimp only [info]; rw [unif,div_div_eq_mul_div,div_one,mul_comm]
  have row x : (∑ y, p (y-x)*info x y)=C ∧ (∑ y, p (y-x)*(info x y-C)^2)=V := by
    simp_rw [ii]; constructor
    · exact Equiv.sum_comp (Equiv.subRight x) (fun z => p z*log (m*p z))
    · exact Equiv.sum_comp (Equiv.subRight x) (fun z => p z*(log (m*p z)-C)^2)
  refine ⟨unif,row,?_,?_⟩
  · simp_rw [← sum_div,(row _).2]; simp [m,m0.ne']
  · have nz : ∃ z, 0<p z := by
      by_contra! h; have := sum_nonpos (s := univ) fun z _ => h z; linarith
    obtain ⟨i,hi⟩ := nz
    have nn z := mul_nonneg (hp z) (sq_nonneg (log (m*p z)-C))
    constructor
    · intro v x y hx hy; have zero z (h : 0<p z) : log (m*p z)=C := by
        have hz := (sum_eq_zero_iff_of_nonneg (fun z _ => nn z)).mp v z (mem_univ _)
        have := (mul_eq_zero.mp hz).resolve_left h.ne'
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
      have eq := log_injOn_pos (mul_pos m0 hx) (mul_pos m0 hy) ((zero _ hx).trans (zero _ hy).symm)
      exact mul_left_cancel₀ m0.ne' eq
    · intro h; have e z : p z*log (m*p z)=p z*log (m*p i) := by
        by_cases hz : p z=0
        · simp [hz]
        · rw [h z i (lt_of_le_of_ne (hp z) (Ne.symm hz)) hi]
      have c : C=log (m*p i) := by dsimp only [C]; simp_rw [e,← sum_mul,pn,one_mul]
      apply sum_eq_zero; intro z _; by_cases hz : p z=0
      · simp [hz]
      · rw [h z i (lt_of_le_of_ne (hp z) (Ne.symm hz)) hi,c]; simp

end InformationTheory
