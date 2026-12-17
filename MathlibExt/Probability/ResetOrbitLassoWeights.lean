/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Stationary weights of a restarted eventual cycle

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition matrices, pp. 35–36. Vadhan evolves finite graph walks. Here a
deterministic successor orbit and a positive restart probability give a finite lasso formula; a
general spectral PageRank law is not assumed.
-/

@[expose] public section
namespace MathlibExt.Probability.ResetOrbitLassoWeights

/-- **Discounted reward on a finite orbit segment.** Read $n$ entries of the given
score sequence, beginning at index $s$. A continuation factor $q$ is incurred for each
additional transition. No periodicity is needed to evaluate a segment.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition matrices, pp. 35–36. Vadhan uses transition rows to evolve finite
walks. This segment score describes deterministic steps between restarts. -/
noncomputable def block (q : ℝ) (v : ℕ → ℝ) (s : ℕ) : ℕ → ℝ
  | 0 => 0
  | n+1 => block q v s n+q^n*v (s+n)

/-- **Stationary reward on a transient prefix followed by a cycle.**
At every step restart at the given initial vertex with probability $1-q$, where $0\le q<1$,
otherwise follow the successor. Suppose the supplied orbit returns after a positive cycle length
to the vertex at the end of the prefix. Weight the prefix once and the following cycle by its
geometric multiplier. This gives a normalized positive stationary reward functional. Neither the
prefix nor the cycle must be shortest, and the formula includes immediate resetting at $q=0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition matrices, pp. 35–36. The source describes ordinary walk updates.
The finite sum and cycle multiplier below solve a different walk with a deterministic reset
destination. -/
theorem stationary {I : Type*} (x : ℕ → I) (step : I → I) (s l : ℕ) (hl : 0 < l)
    (orbit : ∀ n, x (n + 1) = step (x n)) (cycle : x (s + l) = x s)
    (q : ℝ) (hq : 0 ≤ q) (less : q < 1) :
    let A := fun f : I → ℝ ↦ (1-q)*(block q (f ∘ x) 0 s+
      q^s*block q (f ∘ x) s l/(1-q^l))
    A (fun _ ↦ 1)=1 ∧ (∀ f,(∀ i,0 ≤ f i) → 0 ≤ A f) ∧
      ∀ f,A f=(1-q)*f (x 0)+q*A (f ∘ step) := by
  intro A
  have d : 0 < 1-q^l := sub_pos.mpr (pow_lt_one₀ hq less (by omega))
  have tel (v : ℕ → ℝ) (i n : ℕ) : block q v i n-q*block q (fun t ↦ v (t+1)) i n=
      v i-q^n*v (i+n) := by
    induction n with
    | zero => simp [block]
    | succ n ih => simp only [block,pow_succ,Nat.add_succ]; linarith only [ih]
  have id f : A f=(1-q)*f (x 0)+q*A (f ∘ step) := by
    have e := tel (f ∘ x) 0 s; have c := tel (f ∘ x) s l
    simp only [Function.comp_apply,Nat.zero_add,orbit,cycle] at e c
    have E : block q (f ∘ x) 0 s=q*block q ((f ∘ step) ∘ x) 0 s+(f (x 0)-q^s*f (x s)) := by
      change _-q*block q ((f ∘ step) ∘ x) 0 s=_ at e; linarith only [e]
    have C : block q (f ∘ x) s l=q*block q ((f ∘ step) ∘ x) s l+(1-q^l)*f (x s) := by
      change _-q*block q ((f ∘ step) ∘ x) s l=_ at c; linarith only [c]
    dsimp only [A]; rw [E,C]; field_simp [d.ne']; ring
  refine ⟨?_,?_,id⟩
  · have h := id (fun _ ↦ (1:ℝ)); change A (fun _ ↦ 1)=(1-q)*1+q*A (fun _ ↦ 1) at h
    have z : (1-q)*(A (fun _ ↦ 1)-1)=0 := by linarith only [h]
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_pos.mpr less).ne')
  · intro f pos; have b (i n : ℕ) : 0 ≤ block q (f ∘ x) i n := by
      induction n with
      | zero => exact le_rfl
      | succ n ih => exact add_nonneg ih (mul_nonneg (pow_nonneg hq _) (pos _))
    exact mul_nonneg (sub_nonneg.mpr less.le) (add_nonneg (b _ _)
      (div_nonneg (mul_nonneg (pow_nonneg hq _) (b _ _)) d.le))

end MathlibExt.Probability.ResetOrbitLassoWeights
