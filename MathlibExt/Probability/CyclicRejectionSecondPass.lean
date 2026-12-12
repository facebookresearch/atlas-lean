/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Two-pass calibration of cyclic rejection routing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, sampling, pp. 24–25; §2.4.2, finite transitions, pp. 35–37. Vadhan samples finite laws and
propagates them through transitions. The two-pass identifiability and stationary exception are
proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CyclicRejectionSecondPass
open Finset

/-- **Histogram after one pass of a cyclic label correction.** A label $i$ moves
to its permutation successor with probability $r_i$ and stays otherwise. Each cell therefore
loses its own moved mass and receives the moved mass of its predecessor.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, sampling, pp. 24–25; §2.4.2, finite transitions, pp. 35–37. Vadhan propagates finite laws
through a transition. The single-successor correction is defined here. -/
def advance {I : Type*} (f : Equiv.Perm I) (p r : I → ℝ) (i : I) :=
  p i-p i*r i+p (f.symm i)*r (f.symm i)

/-- **A second pass resolves the unknown circulation unless the source is stationary.**
Assume a positive normalized starting law on a finite alphabet and a known permutation with
one orbit. The same label-dependent correction is applied twice with fresh randomness. The
first histogram alone is insensitive to a constant change in moved mass around that orbit.
Agreement of both histograms forces the policies to agree unless the first law is stationary.
At stationarity all and only policies with constant moved mass give those two observations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, sampling, pp. 24–25; §2.4.2, finite transitions, pp. 35–37. Vadhan composes finite
transitions. The two-pass calibration and its precise stationary exception are proved here. -/
theorem classify {I : Type*} [Fintype I] (f : Equiv.Perm I) (o : I)
    (orbit : ∀ i, ∃ k : ℕ, (f^[k]) o = i) (p r s : I → ℝ)
    (pos : ∀ i, 0 < p i) (total : (∑ i, p i) = 1) :
    let A := advance f p r; let B := advance f p s
    (A=B ↔ ∀ i,p i*(r i-s i)=p o*(r o-s o)) ∧
      (A=B → advance f A r=advance f B s → A≠p → r=s) ∧
      ((A=p ∧ advance f A r=p) ↔ ∀ i,p i*r i=p o*r o) := by
  classical
  intro A B
  have constant (v : I → ℝ) (h : ∀ i,v (f i)=v i) i : v i=v o := by
    obtain ⟨k,rfl⟩ := orbit i; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',h,ih]
  have pass (q u v : I → ℝ) : advance f q u=advance f q v ↔
      ∀ i,q i*(u i-v i)=q o*(u o-v o) := by
    constructor
    · intro same; apply constant (fun i ↦ q i*(u i-v i)); intro i
      have eq := congrFun same (f i); simp only [advance,Equiv.symm_apply_apply] at eq
      linear_combination -eq
    · intro same; funext i; have eq := (same i).trans (same (f.symm i)).symm
      dsimp only [advance]; linear_combination -eq
  refine ⟨pass p r s,?_,?_⟩
  · intro first second moved; rw [← first] at second
    have c := (pass p r s).mp first; have e := (pass A r s).mp second
    let C := p o*(r o-s o); let E := A o*(r o-s o)
    have rel i : A i*C=p i*E := by
      change A i*(p o*(r o-s o))=p i*(A o*(r o-s o)); rw [← c i,← e i]; ring
    have perm : (∑ i,p (f.symm i)*r (f.symm i))=∑ i,p i*r i :=
      f.symm.sum_comp (fun i ↦ p i*r i)
    have norm : (∑ i,A i)=1 := by
      simp only [A,advance,sum_add_distrib,sum_sub_distrib,perm,total]; ring
    have ce := sum_congr (s₁ := univ) rfl (fun i _ ↦ rel i)
    simp only [← sum_mul,norm,total,one_mul] at ce
    by_cases zero : C=0
    · funext i; have z : p i*(r i-s i)=0 := (c i).trans zero
      exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (pos i).ne')
    · exfalso; apply moved; funext i; apply mul_right_cancel₀ zero; rw [rel,ce]
  · have stay : advance f p (fun _ ↦ 0)=p := by funext i; simp [advance]
    have eq := pass p r (fun _ ↦ 0); rw [stay] at eq; simp only [sub_zero] at eq
    constructor
    · intro h; exact eq.mp h.1
    · intro h; have first : A=p := eq.mpr h; exact ⟨first,by rw [first]; exact first⟩

end MathlibExt.Probability.CyclicRejectionSecondPass
