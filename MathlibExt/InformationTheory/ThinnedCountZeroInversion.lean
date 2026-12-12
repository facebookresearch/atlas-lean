/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

private def thin (q : ℝ) (F : ℕ → ℝ) (n : ℕ) : ℕ → ℝ :=
  Nat.rec F (fun _ G s => (1-q)*G s+q*G (s+1)) n

private lemma boundary (q : ℝ) (F G : ℕ → ℝ) (n s : ℕ)
    (agree : ∀ j < n, F (s + j) = G (s + j)) :
    thin q F n s-thin q G n s=q^n*(F (s+n)-G (s+n)) := by
  induction n generalizing s with
  | zero => simp [thin]
  | succ n ih =>
    have a := ih s (fun j hj => agree j (by omega))
    have b := ih (s+1) (fun j hj => by
      rw [show s+1+j=s+(j+1) by omega]; exact agree (j+1) (by omega))
    rw [agree n (by omega),sub_self,mul_zero] at a
    change ((1-q)*thin q F n s+q*thin q F n (s+1)) -
      ((1-q)*thin q G n s+q*thin q G n (s+1)) = _
    rw [pow_succ]; rw [show s+(n+1)=s+1+n by omega]
    linear_combination (1-q)*a+q*b

/-- **Recovering zero counts after independent thinning has a sharp variance threshold.**
Each of $n$ items is independently observed with probability $q\in(0,1)$. The only real
function of the observed count that is unbiased for the indicator of $n=0$ at every
possible count is $y\mapsto (-(1-q)/q)^y$. For $n>0$ its squared risk is
$((1-q)/q)^n$. Thus it grows geometrically with the hidden count below half retention,
remains one at half retention, and decays geometrically above half retention.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.10(a), p. 665 (divergence risk of empirical frequencies).
Proved here: the zero-count inversion, uniqueness, and its exact squared risk.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem thinned_count_zero_inversion (q : ℝ) (hq : q ∈ Set.Ioo 0 1) :
    let E := fun n (F : ℕ → ℝ) => Nat.rec F
      (fun _ G s => (1-q)*G s+q*G (s+1)) n 0
    let t := (1-q)/q
    let f := fun y : ℕ => (-t)^y
    (∀ n : ℕ,E n f=if n=0 then 1 else 0) ∧
      (∀ g : ℕ → ℝ,(∀ n,E n g=if n=0 then 1 else 0) → g=f) ∧
      (∀ n : ℕ,E (n+1) (fun y => (f y)^2)=t^(n+1)) ∧
      (∀ n : ℕ, (E (n+1) (fun y => (f y)^2)>1 ↔ q<1/2)) := by
  intro E t f
  have pgf (r : ℝ) (n s : ℕ) : thin q (fun y => r^y) n s = r^s*(1-q+q*r)^n := by
    induction n generalizing s with
    | zero => simp [thin]
    | succ n ih =>
      change (1-q)*thin q _ n s+q*thin q _ n (s+1)=_; rw [ih,ih]; simp only [pow_succ]; ring
  have ind (n : ℕ) : E n f=if n=0 then 1 else 0 := by
    change thin q (fun y => (-t)^y) n 0=_; rw [pgf]
    have z : 1-q+q*(-t)=0 := by dsimp [t]; field_simp [hq.1.ne']; ring
    rw [z]; cases n <;> simp
  have pos : 0<t := div_pos (sub_pos.mpr hq.2) hq.1
  have risk (n : ℕ) : E (n+1) (fun y => (f y)^2)=t^(n+1) := by
    have e : (fun y => (f y)^2) = fun y : ℕ => (t^2)^y := by
      funext y; dsimp only [f]; rw [←pow_mul, Nat.mul_comm, pow_mul,neg_sq]
    rw [e]; change thin q _ (n+1) 0=_; rw [pgf,pow_zero,one_mul]
    congr 1; dsimp [t]; field_simp [hq.1.ne']; ring
  refine ⟨ind,?_,risk,?_⟩
  · intro g unbiased; funext n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      have z := boundary q g f n 0 (by simpa using ih)
      change E n g-E n f=_ at z; rw [unbiased,ind,sub_self] at z
      simpa only [Nat.zero_add,sub_eq_zero] using
        (mul_eq_zero.mp z.symm).resolve_left (pow_ne_zero n hq.1.ne')
  · intro n; rw [risk]; constructor
    · intro gt; by_contra bad; have le : t≤1 := (div_le_one hq.1).mpr (by linarith)
      exact (not_lt_of_ge (pow_le_one₀ pos.le le)) gt
    · intro lt; exact one_lt_pow₀ ((one_lt_div hq.1).mpr (by linarith)) (by omega)

end InformationTheory
