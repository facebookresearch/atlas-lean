/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Parallel-port weights from omitted-reverse return indicators

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37; §4.4, reverse port indices, pp. 119–120. Vadhan uses
an edge rotation to identify the reverse port. The omission probe, the recovery on parallel edges
and the singleton ambiguity are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.ReversePortOmissionMasses
open Finset

/-- **Return probability with the incoming edge's reverse port excluded.** A class of
parallel ports carries total departure mass $s$; the port just traversed in reverse has
mass $p$. Suppress that port and draw among all others in proportion to their masses.
Returning to the previous neighbor is still possible through its other parallel ports.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37; §4.4, reverse port indices, pp. 119–120. Vadhan
numbers the reverse ports of walk steps. This weighted omission measurement is defined here. -/
noncomputable def reading (s p : ℝ) := (s-p)/(1-p)

/-- **Return-only measurements identify each mass in every nonsingleton destination class.**
Fix a finite port set and its partition by neighbor. For two normalized positive models
assume all individual masses and all reference destination totals are below one. The
readings coincide exactly when the two weights agree at each port having a parallel
companion. Singleton destinations always report zero and impose no further restrictions
beyond the stipulated normalization. Algebraically normalization and positivity can be
omitted if individual masses differ from one and every reference class has mass not one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37; §4.4, reverse port indices, pp. 119–120. Vadhan
describes returning along a named reverse port. Identification within a class by separately
omitting each return port is derived here. -/
theorem fibers {I J : Type*} [Fintype I] [DecidableEq J] (tag : I → J) (p q : I → ℝ)
    (hp : ∀ i, p i ≠ 1) (hq : ∀ i, q i ≠ 1) :
    let S := fun i ↦ univ.filter (fun j ↦ tag j=tag i)
    let mass := fun (w : I → ℝ) i ↦ ∑ j ∈ S i,w j
    (∀ i,mass p i≠1) → ((∀ i,reading (mass p i) (p i)=reading (mass q i) (q i)) ↔
      ∀ i,1 < (S i).card → p i=q i) := by
  classical
  intro S mass proper
  have mem i : i∈S i := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have same i j (h : j∈S i) : S j=S i := by dsimp [S]; rw [(mem_filter.mp h).2]
  constructor
  · intro all i big
    have cross j (hj : j∈S i) :
        (p j-q j)*(1-mass p i)=(mass p i-mass q i)*(1-p j) := by
      have v :=
        (div_eq_div_iff (sub_ne_zero.mpr (hp j).symm) (sub_ne_zero.mpr (hq j).symm)).mp (all j)
      dsimp only [mass] at v ⊢; rw [same i j hj] at v; linear_combination -v
    have s := sum_congr (s₁ := S i) rfl cross
    rw [← sum_mul,← mul_sum,sum_sub_distrib,sum_sub_distrib] at s
    simp only [sum_const,nsmul_eq_mul,mul_one] at s
    change (mass p i-mass q i)*(1-mass p i)=(mass p i-mass q i)*((S i).card-mass p i) at s
    have nz : ((S i).card:ℝ)-1≠0 := (sub_pos.mpr (by exact_mod_cast big)).ne'
    have totals : mass p i=mass q i := by apply mul_right_cancel₀ nz; linear_combination -s
    apply mul_right_cancel₀ (sub_ne_zero.mpr (proper i).symm); have z := cross i (mem i)
    rw [totals,sub_self,zero_mul,← totals] at z; linear_combination z
  · intro eq i; by_cases h : 1 < (S i).card
    · have rows : mass p i=mass q i := sum_congr rfl (fun j hj ↦ eq j (by rwa [same i j hj]))
      rw [rows,eq i h]
    · have sz : (S i).card=1 := by have := card_pos.mpr ⟨i,mem i⟩; omega
      obtain ⟨j,hj⟩ := card_eq_one.mp sz; have ji : i=j := by simpa [hj] using mem i
      dsimp only [mass,reading]; rw [hj,← ji]; simp

end MathlibExt.Probability.ReversePortOmissionMasses
