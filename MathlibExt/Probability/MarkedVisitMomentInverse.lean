/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Inverting marked-state occupation moments

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions and first visits, pp. 35–37. Vadhan defines hitting times of finite
walks. The marked visit-count moments and their inversion given the stopped balance equations are
proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.MarkedVisitMomentInverse
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **A visit counted at the current state.** Charge one unit at the marked state and
nothing elsewhere, including after the trajectory has left the finite state space.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions and first visits, pp. 35–37. Vadhan defines hitting times in a finite
walk. The per-visit reward is defined here. -/
noncomputable def mark (a : I) : I → ℝ := Pi.single a 1

/-- **Hit and return probabilities from two visit moments.** Take a finite killed walk
with an inverse for its transient balance matrix and a positive marked diagonal Green entry.
Assume the usual first-step balances for hit probability and for both raw moments of the
marked visit count, including the current state. At any start of positive mean, the two
moments determine both the probability of ever hitting the mark and the continuation return
probability from the mark. Zero mean instead forces zero hit probability and zero second moment.
Only the displayed balance assumptions are needed; time spent at other sites is not counted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions and first visits, pp. 35–37. Vadhan defines finite walk transitions and
hitting times. The marked visit-count moment inverse from these balance equations is proved here.
-/
theorem invert (P G : Matrix I I ℝ) (a : I) (inv : G * (1 - P) = 1) (pos : 0 < G a a)
    (m s h : I → ℝ) (first : (1 - P) *ᵥ m = mark a)
    (second : (1 - P) *ᵥ s = (1 + 2 * (P *ᵥ m) a) • mark a) (atMark : h a = 1)
    (offMark : ∀ i, i ≠ a → h i = (P *ᵥ h) i) :
    let r := (P *ᵥ h) a
    (∀ i,m i=G i a ∧ s i=(2*G a a-1)*m i ∧ h i=m i/G a a) ∧
      (∀ i,0<m i → h i=2*(m i)^2/(s i+m i) ∧ r=(s i-m i)/(s i+m i)) ∧
        ∀ i,m i=0 → h i=0 ∧ s i=0 := by
  intro r
  have solve (v b : I → ℝ) (eq : (1-P) *ᵥ v=b) : v=G *ᵥ b := by
    rw [← eq,mulVec_mulVec,inv,one_mulVec]
  have col : G *ᵥ mark a=G.col a := mulVec_single_one G a
  have mEq := (solve m _ first).trans col
  have ma i : m i=G i a := congrFun mEq i
  have here := congrFun first a; rw [sub_mulVec,one_mulVec] at here
  change m a-(P *ᵥ m) a=(mark a) a at here; rw [show mark a a=1 by simp [mark]] at here
  have val : 1+2*(P *ᵥ m) a=2*G a a-1 := by linarith [ma a]
  have raw i : s i=(2*G a a-1)*m i := by
    have v := solve s _ second; rw [mulVec_smul,col,val,← mEq] at v; exact congrFun v i
  have eq : (1-P) *ᵥ h=(1-r) • mark a := by
    rw [sub_mulVec,one_mulVec]; funext i; by_cases z : i=a
    · subst i; simp [mark,atMark,r]
    · simp [mark,offMark i z,z]
  have hh := solve h _ eq; rw [mulVec_smul,col,← mEq] at hh
  have ha i : h i=(1-r)*m i := congrFun hh i
  have rel : (1-r)*G a a=1 := by rw [← ma,← ha,atMark]
  have hq i : h i=m i/G a a := (eq_div_iff pos.ne').mpr (by rw [ha]; linear_combination m i*rel)
  refine ⟨fun i ↦ ⟨ma i,raw i,hq i⟩,?_,?_⟩
  · intro i p; have den : s i+m i=2*G a a*m i := by rw [raw]; ring
    have nz : s i+m i≠0 := den ▸ (by positivity : 2*G a a*m i≠0)
    constructor
    · rw [hq,den]; field_simp [pos.ne',p.ne']
    · apply (eq_div_iff nz).mpr; rw [den,raw]; linear_combination -2*m i*rel
  · intro i z; simp [hq,raw,z]

end MathlibExt.Probability.MarkedVisitMomentInverse
