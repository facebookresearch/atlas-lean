/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **A one-reading window offset recovers directional cross-covariances.**
For two jointly stationary centered streams let $c_j$ be the cross-covariance with the
second stream shifted forward by $j$ steps. For each window length observe the cross-product
mean of equal-length sums, then that of sums where only the second window extends one step.
The equal-window curve identifies exactly the sum of the positive and negative lags at each
distance. Adding the staggered curve identifies both directions separately. No assumption
that the individual streams are reversible or have matching temporal profiles is needed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660 (linear observations and quadratic moments).
Proved here: inverse window differences and a complete characterization of equal observations.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem asymmetric_window_lag_tomography (c d : ℤ → ℝ) :
    let K := fun (v : ℤ → ℝ) (m n : ℕ) => ∑ i ∈ range m,∑ j ∈ range n,v ((j:ℤ)-i)
    let S := fun v n => K v n n
    let H := fun v n => K v n (n+1)-S v n
    (∀ j : ℕ,H c (j+1)-H c j=c (j+1:ℕ)) ∧
      (∀ j : ℕ,S c (j+2)-2*S c (j+1)+S c j=c (j+1:ℕ)+c (-(j+1:ℕ):ℤ)) ∧
      ((∀ n,S c n=S d n) ↔ c 0=d 0 ∧ ∀ j : ℕ,c (j+1:ℕ)+c (-(j+1:ℕ):ℤ)=
        d (j+1:ℕ)+d (-(j+1:ℕ):ℤ)) ∧ ((∀ n,S c n=S d n ∧ H c n=H d n) ↔ c=d) := by
  intro K S H
  have border (v : ℤ → ℝ) n : H v n=∑ i ∈ range n,v ((i:ℤ)+1) := by
    dsimp only [H,S,K]
    simp_rw [sum_range_succ (n:=n) (f:=fun j : ℕ => v ((j:ℤ)-_)),
      sum_add_distrib,add_sub_cancel_left]
    rw [←sum_range_reflect (f:=fun i : ℕ => v ((n:ℤ)-i))]; apply sum_congr rfl
    intro i hi; congr 1; have bound := mem_range.mp hi; omega
  have one (v : ℤ → ℝ) n : H v (n+1)-H v n=v (n+1:ℕ) := by
    rw [border,border,sum_range_succ]; push_cast; ring
  have step (v : ℤ → ℝ) n : S v (n+1)-S v n=v 0+H v n+H (fun z => v (-z)) n := by
    have right : S v (n+1)=K v n (n+1)+∑ j ∈ range (n+1),v ((j:ℤ)-n) := by apply sum_range_succ
    rw [right,sum_range_succ (f:=fun j : ℕ => v ((j:ℤ)-n)),sub_self];
    have rev : (∑ j ∈ range n,v ((j:ℤ)-n))=H (fun z => v (-z)) n := by
      rw [border (fun z => v (-z)) n,←sum_range_reflect (f:=fun j : ℕ => v ((j:ℤ)-n))]
      apply sum_congr rfl
      intro j hj; congr 1; have bound := mem_range.mp hj; omega
    rw [rev]; dsimp only [H]; ring
  have two (v : ℤ → ℝ) n : S v (n+2)-2*S v (n+1)+S v n=v (n+1:ℕ)+v (-(n+1:ℕ):ℤ) := by
    linarith only [step v (n+1),step v n,one v n,one (fun z => v (-z)) n]
  have small (v : ℤ → ℝ) : S v 0=0 ∧ S v 1=v 0 := by simp [S,K]
  have equivalence : (∀ n,S c n=S d n) ↔ c 0=d 0 ∧ ∀ j : ℕ,c (j+1:ℕ)+c (-(j+1:ℕ):ℤ)=
      d (j+1:ℕ)+d (-(j+1:ℕ):ℤ) := by
    constructor
    · intro h; refine ⟨(small c).2.symm.trans ((h 1).trans (small d).2),?_⟩; intro j
      rw [←two c,←two d,h,h,h]
    · rintro ⟨z,p⟩ n
      have pairs k : S c k=S d k ∧ S c (k+1)=S d (k+1) := by
        induction k with
        | zero => simp [small,z]
        | succ k ih => exact ⟨ih.2,by linarith only [ih.1,ih.2,two c k,two d k,p k]⟩
      exact (pairs n).1
  refine ⟨one c,two c,equivalence,⟨?_,?_⟩⟩
  · intro obs; obtain ⟨z,p⟩ := equivalence.mp (fun n => (obs n).1)
    have pos n : c (n+1:ℕ)=d (n+1:ℕ) := by rw [←one c,←one d,(obs _).2,(obs _).2]
    funext j; cases j with
    | ofNat n => cases n with
      | zero => exact z
      | succ n => exact pos n
    | negSucc n => have eq := p n; rw [pos n] at eq; exact add_left_cancel eq
  · rintro rfl n; exact ⟨rfl,rfl⟩

end InformationTheory
