/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.ProbabilisticTimeBoundedKolmogorovComplexity

/-! # Probabilistic time-bounded Kolmogorov complexity: consumer shapes and axioms -/

@[expose] public section

open Cslib.ProbabilisticTimeBoundedKolmogorovComplexityWanted

variable (U : List Bool → List Bool → List Bool → ℕ → Option (List Bool))

-- The three laws, in the stated form.
example (t : ℕ) (x y : List Bool) :
    (probabilisticTimeBoundedKolmogorovComplexity U).1.1 t x y = sInf {n : ℕ∞ | ∃ k : ℕ,
      n = (k : ℕ∞) ∧ 3 * publicRandomSuccessCount U t k x y ≥ 2 * 2 ^ t} :=
  (probabilisticTimeBoundedKolmogorovComplexity U).2.1 t x y

example (t : ℕ) (x : List Bool) :
    (probabilisticTimeBoundedKolmogorovComplexity U).1.2.1 t x =
      (probabilisticTimeBoundedKolmogorovComplexity U).1.1 t x [] :=
  (probabilisticTimeBoundedKolmogorovComplexity U).2.2.1 t x

example (t : ℕ → ℕ) (x : List Bool) :
    (probabilisticTimeBoundedKolmogorovComplexity U).1.2.2 t x =
      (probabilisticTimeBoundedKolmogorovComplexity U).1.2.1 (t x.length) x :=
  (probabilisticTimeBoundedKolmogorovComplexity U).2.2.2 t x

-- An interface that prints `x` whatever it runs: the empty program succeeds on every random
-- string, so the complexity is `0`.
example (x y : List Bool) (t : ℕ) :
    (probabilisticTimeBoundedKolmogorovComplexity fun _ _ _ _ => some x).1.1 t x y = 0 := by
  have hcount : publicRandomSuccessCount (fun _ _ _ _ => some x) t 0 x y = 2 ^ t := by
    simp [publicRandomSuccessCount]
  rw [(probabilisticTimeBoundedKolmogorovComplexity _).2.1]
  refine le_antisymm (sInf_le ⟨0, by simp, ?_⟩) (zero_le)
  rw [hcount]
  exact Nat.mul_le_mul_right _ (by decide)

-- An interface that prints only from programs of length `1`: the least feasible bound is `1`.
example (x y : List Bool) (t : ℕ) :
    (probabilisticTimeBoundedKolmogorovComplexity
      fun p _ _ _ => if p.length = 1 then some x else none).1.1 t x y = 1 := by
  have h0 : publicRandomSuccessCount
      (fun p _ _ _ => if p.length = 1 then some x else none) t 0 x y = 0 := by
    simp [publicRandomSuccessCount]
  have h1 : publicRandomSuccessCount
      (fun p _ _ _ => if p.length = 1 then some x else none) t 1 x y = 2 ^ t := by
    have : ∃ p : List Bool, p.length ≤ 1 ∧ p.length = 1 := ⟨[true], by simp, rfl⟩
    simp [publicRandomSuccessCount, this]
  rw [(probabilisticTimeBoundedKolmogorovComplexity _).2.1]
  refine le_antisymm (sInf_le ⟨1, by simp, ?_⟩) (le_sInf ?_)
  · rw [h1]
    exact Nat.mul_le_mul_right _ (by decide)
  · rintro _ ⟨k, rfl, hk⟩
    cases k with
    | zero =>
      rw [h0] at hk
      simp at hk
    | succ k => exact_mod_cast Nat.succ_pos k

-- An interface that prints nothing: no random string succeeds, so the complexity is infinite.
example (x y : List Bool) (t : ℕ) :
    (probabilisticTimeBoundedKolmogorovComplexity fun _ _ _ _ => none).1.1 t x y = ⊤ := by
  rw [(probabilisticTimeBoundedKolmogorovComplexity _).2.1, sInf_eq_top]
  rintro _ ⟨k, rfl, hk⟩
  simp [publicRandomSuccessCount] at hk

#print axioms probabilisticTimeBoundedKolmogorovComplexity

end
