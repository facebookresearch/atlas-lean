/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Insert
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **Pairwise majority simulations need not agree on three types.**
For a latent type with Bernoulli success probability $t$, one raw report has positive
probability $t$ and a majority of three independent reports has probability $M(t)=3t^2-2t^3$.
Postprocessing a binary output must use the same two response probabilities for every type.
For three distinct biases between one quarter and three quarters, every two-type restriction
of the majority experiment can simulate the raw one. A common postprocessing works for all
three exactly when their sum is $3/2$. The raw report cannot simulate majority jointly on
these three types, even on that compatibility plane.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.38, p. 182, concerns Blackwell comparison of experiments.
Proved here: the pairwise-to-joint compatibility boundary for the three-vote reporter.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem three_type_majority_garbling_plane (x y z : ℝ) (xl : 1 / 4 ≤ x) (xy : x < y)
    (yz : y < z) (zu : z ≤ 3 / 4) :
    let M := fun t : ℝ => 3*t^2-2*t^3
    let sim := fun (f g : ℝ → ℝ) (S : Finset ℝ) => ∃ a∈Icc (0:ℝ) 1,∃ b∈Icc (0:ℝ) 1,
      ∀ t∈S,a+(b-a)*f t=g t
    (sim M id {x,y,z} ↔ x+y+z=3/2) ∧ ¬sim id M {x,y,z} := by
  classical
  intro M sim; let D := fun s t : ℝ => 3*(s+t)-2*(s^2+s*t+t^2)
  let K := fun s t : ℝ => s*t*(2*(s+t)-3)
  have sec s t : M s=K s t+D s t*s ∧ M t=K s t+D s t*t := by
    dsimp only [M,K,D]; constructor <;> ring
  have bounds s t (sl : 1/4≤s) (st : s<t) (tu : t≤3/4) : K s t<0 ∧ 1<K s t+D s t := by
    have sp : 0<s := by linarith only [sl]
    have tp := sp.trans st
    have su : 0<1-s := by linarith only [st,tu]
    have uu : 0<1-t := by linarith only [tu]
    have h : K s t+D s t-1=(1-s)*(1-t)*(2*(s+t)-1) := by dsimp only [K,D]; ring
    refine ⟨mul_neg_of_pos_of_neg (mul_pos sp tp) (by linarith only [st,tu]),?_⟩
    exact sub_pos.mp (h ▸ mul_pos (mul_pos su uu) (by linarith only [sl,st]))
  have inv s t (sl : 1/4≤s) (st : s<t) (tu : t≤3/4) :
      ∃ a∈Icc (0:ℝ) 1,∃ b∈Icc (0:ℝ) 1,∀ q : ℝ,M q=K s t+D s t*q → a+(b-a)*M q=q := by
    obtain ⟨neg,endpt⟩ := bounds s t sl st tu
    have pos : 0<D s t := by linarith only [neg,endpt]
    refine ⟨-K s t/D s t,⟨(div_pos (neg_pos.mpr neg) pos).le,(div_le_one pos).mpr
      (by linarith only [endpt])⟩,(1-K s t)/D s t,⟨div_nonneg (by linarith only [neg]) pos.le,
      (div_le_one pos).mpr (by linarith only [endpt])⟩,?_⟩
    intro q h; rw [h]; field_simp; ring
  have off : M z-(K x y+D x y*z)=(z-x)*(z-y)*(3-2*(x+y+z)) := by dsimp only [M,K,D]; ring
  have cp := mul_pos (sub_pos.mpr (xy.trans yz)) (sub_pos.mpr yz)
  constructor
  · constructor
    · rintro ⟨a,_,b,_,ok⟩; have hx := ok x (by simp); have hy := ok y (by simp)
      have hz := ok z (by simp); simp only [id] at hx hy hz
      have left := (sec x y).1; have right := (sec x y).2; rw [left] at hx; rw [right] at hy
      have one : (b-a)*D x y=1 := by
        apply mul_right_cancel₀ (sub_pos.mpr xy).ne'; linear_combination hy-hx
      have eq : M z=K x y+D x y*z := by
        apply mul_left_cancel₀ (left_ne_zero_of_mul (one.trans_ne one_ne_zero))
        linear_combination hz-hx-(z-x)*one
      have zero := (mul_eq_zero.mp (by simpa only [eq,sub_self] using off.symm)).resolve_left cp.ne'
      linarith only [zero]
    · intro sum; obtain ⟨a,ai,b,bi,ok⟩ := inv x y xl xy (yz.le.trans zu)
      refine ⟨a,ai,b,bi,?_⟩; intro t ht; simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl|rfl|rfl; · exact ok _ (sec _ _).1
      · exact ok _ (sec _ _).2
      · apply ok; rw [sum] at off; linarith only [off]
  · rintro ⟨a,ai,b,_,ok⟩; have hx := ok x (by simp); have hy := ok y (by simp)
    simp only [id] at hx hy; rw [(sec x y).1] at hx; rw [(sec x y).2] at hy
    have dd : b-a=D x y := by apply mul_right_cancel₀ (sub_pos.mpr xy).ne'; linear_combination hy-hx
    rw [dd] at hx; linarith only [hx,ai.1,(bounds x y xl xy (yz.le.trans zu)).1]

end InformationTheory
