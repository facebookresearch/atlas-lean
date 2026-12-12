/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.CechComplex.Basic
public import MathlibExt.RingTheory.CechComplex.RegularSequence

/-!
# Tests for the Čech complex

Čech signs on small sets, the degree-zero criterion on a module where a variable
acts as zero, and a linear nonzerodivisor on a polynomial ring.
-/

@[expose] public section

namespace MathlibExtTest.RingTheory.CechComplex

open MathlibExt.RingTheory.CechComplex MvPolynomial

-- Signs count the smaller elements: `0` and `1` are below `3` in `{0, 1, 3}`.
example : sign 3 ({0, 1, 3} : Finset ℕ) = 1 := by decide

example : sign 1 ({0, 1, 3} : Finset ℕ) = -1 := by decide

-- Removing a smaller element flips the sign.
example : sign 3 (({0, 1, 3} : Finset ℕ).erase 0) = -sign 3 ({0, 1, 3} : Finset ℕ) := by
  rw [sign_erase (by decide)]
  rfl

-- If one of the elements acts as zero on a nonzero module, the Čech cohomology in degree `0`
-- does not vanish.
example : ¬ IsCechAcyclicAt (fun _ : Fin 1 => (0 : ℚ)) ℚ 0 := fun h =>
  one_ne_zero (h.eq_zero_of_forall_smul_eq_zero (n := (1 : ℚ)) fun _ => zero_smul ℚ 1)

-- On a polynomial ring in two variables, some linear form is a nonzerodivisor.
example : ∃ ℓ : MvPolynomial (Fin 2) ℚ,
    ℓ.IsHomogeneous 1 ∧ IsSMulRegular (MvPolynomial (Fin 2) ℚ) ℓ :=
  exists_isSMulRegular_isHomogeneous_one fun n hn => by
    simpa [X_ne_zero] using hn 0

-- With the vanishing hypothesis for no degree, the empty list is a regular sequence.
example (N : Type) [AddCommGroup N] [Module (MvPolynomial (Fin 2) ℚ) N]
    [Module.Finite (MvPolynomial (Fin 2) ℚ) N] :
    ∃ ℓ : List (MvPolynomial (Fin 2) ℚ), ℓ.length = 0 ∧ (∀ f ∈ ℓ, f.IsHomogeneous 1) ∧
      RingTheory.Sequence.IsWeaklyRegular N ℓ :=
  exists_isWeaklyRegular_of_isCechAcyclicAt (fun v : Fin 2 => X v)
    (fun v => Ideal.subset_span ⟨v, rfl⟩) 0 N fun _ h => absurd h (Nat.not_lt_zero _)

end MathlibExtTest.RingTheory.CechComplex
