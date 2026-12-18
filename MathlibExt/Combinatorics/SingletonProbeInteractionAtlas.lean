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
# Mixed insertion effects on singleton bucket counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan discusses collisions among bucket addresses. The
weighted singleton experiment and its two-setting criterion are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.SingletonProbeInteractionAtlas
open Finset

/-- **Expected singleton score after optionally inserting two named keys.** The
background load is known or unknown separately in each bucket. Insertions precede
independent thinning. A bucket with exactly one survivor contributes its own weight.
The formula uses division by $1-p$ only at interior thinning probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan discusses address collisions. This score with
weighted singleton detection is defined here. -/
noncomputable def score {I : Type*} [Fintype I] [DecidableEq I] (m : I → ℕ) (w : I → ℝ)
    (i j : I) (a b : ℕ) (p : ℝ) := ∑ k : I,
  let n := m k+(if k=i then a else 0)+(if k=j then b else 0)
  w k*((n:ℝ)*p*(1-p)^n/(1-p))

/-- **Two dilution levels distinguish collision from noncollision for any background.**
Over finitely many buckets with positive weights, form the mixed difference in total score
across the four insertion patterns. For a shared bucket its zero occurs exactly when the
thinning probability multiplied by the post-insertion load equals two. For different buckets it
always vanishes. Consequently simultaneous vanishing at two distinct interior probabilities
characterizes different addresses, even if neither weights nor existing loads are observed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan uses a table of static bucket addresses. The
mixed-insertion collision criterion and its unique blind load are derived here. -/
theorem detect {I : Type*} [Fintype I] [DecidableEq I] (m : I → ℕ) (w : I → ℝ)
    (pos : ∀ k, 0 < w k) (i j : I) (p q : ℝ) (hp : 0 < p ∧ p < 1)
    (hq : 0 < q ∧ q < 1) (ne : p ≠ q) :
    let f := score m w i j
    let D := fun t ↦ f 1 1 t-f 1 0 t-f 0 1 t+f 0 0 t
    (∀ t : ℝ,0<t → t<1 → (D t=0 ↔ i≠j ∨ t*((m i:ℝ)+2)=2)) ∧
      (D p=0 ∧ D q=0 ↔ i≠j) := by
  intro sc D
  have one t (h : 0<t) (l : t<1) : D t=0 ↔ i≠j ∨ t*((m i:ℝ)+2)=2 := by
    let f := fun k (a b : ℕ) ↦
      let n := m k+(if k=i then a else 0)+(if k=j then b else 0)
      w k*((n:ℝ)*t*(1-t)^n/(1-t))
    have sum : D t=∑ k,(f k 1 1-f k 1 0-f k 0 1+f k 0 0) := by
      dsimp only [D,sc,score,f]; rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib]
    have outside k (z : k≠i) : f k 1 1-f k 1 0-f k 0 1+f k 0 0=0 := by
      simp [f,z]
    rw [sum,sum_eq_single i (fun k _ z ↦ outside k z) (by simp)]
    by_cases z : i=j
    · subst j; simp only [ne_eq,not_true_eq_false,false_or]
      dsimp only [f]; simp only [ite_true,Nat.add_zero,Nat.cast_add,Nat.cast_one,pow_succ]
      have nz := (sub_pos.mpr l).ne'
      have id (v x n : ℝ) :
          v*((n+1+1)*t*(x*(1-t)*(1-t))/(1-t))-v*((n+1)*t*(x*(1-t))/(1-t))-
            v*((n+1)*t*(x*(1-t))/(1-t))+v*(n*t*x/(1-t))=
              v*x*t^2/(1-t)*(t*(n+2)-2) := by field_simp; ring
      rw [id]; have live : w i*(1-t)^(m i)*t^2/(1-t)≠0 :=
        div_ne_zero (mul_ne_zero (mul_ne_zero (pos i).ne' (pow_ne_zero _ nz)) (pow_ne_zero _ h.ne'))
          nz
      simp [live,sub_eq_zero]
    · have val : f i 1 1-f i 1 0-f i 0 1+f i 0 0=0 := by simp [f,z]
      simp [val,z]
  refine ⟨one,⟨?_,fun z ↦ ⟨(one _ hp.1 hp.2).mpr (.inl z),(one _ hq.1 hq.2).mpr (.inl z)⟩⟩⟩
  rintro ⟨u,v⟩ e; have a := ((one _ hp.1 hp.2).mp u).resolve_left (not_not.mpr e)
  have b := ((one _ hq.1 hq.2).mp v).resolve_left (not_not.mpr e)
  exact ne (mul_right_cancel₀ (by positivity : (m i:ℝ)+2≠0) (a.trans b.symm))

end MathlibExt.Combinatorics.SingletonProbeInteractionAtlas
