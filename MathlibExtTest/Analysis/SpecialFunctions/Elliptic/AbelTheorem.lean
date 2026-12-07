/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Elliptic.AbelTheorem

@[expose] public section

namespace MathlibExtTest.Analysis.SpecialFunctions.Elliptic.AbelTheorem

open PeriodPair

-- The formal divisor `[p] + [-p] - 2[0]`: the divisor of `℘ - ℘(p)` when `p ∉ Λ`; when `p ∈ Λ` it
-- cancels to zero.
example (L : PeriodPair) (p : ℂ) :
    ∃ f : ℂ → ℂ, L.IsEllipticFunction f ∧ ∀ z, meromorphicOrderAt f z =
      ((Nat.card {i // z - ![p, -p] i ∈ L.lattice} : ℤ) -
        Nat.card {i // z - ![0, 0] i ∈ L.lattice} : ℤ) :=
  exists_isEllipticFunction_meromorphicOrderAt_eq L _ _ (by simp [Fin.sum_univ_two])

-- The same formal divisor as a finitely supported function on the torus.
example (L : PeriodPair) (p : ℂ ⧸ L.lattice) :
    ∃ f : ℂ → ℂ, L.IsEllipticFunction f ∧ ∀ z, meromorphicOrderAt f z =
      (Finsupp.single p 1 + Finsupp.single (-p) 1 - Finsupp.single 0 2 : ℂ ⧸ L.lattice →₀ ℤ)
        (Submodule.Quotient.mk z) := by
  refine exists_isEllipticFunction_meromorphicOrderAt_eq_divisor L _ ?_ ?_
  · rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), Finsupp.sum_add_index' (fun _ => rfl)
      (fun _ _ _ => rfl)]
    simp
  · rw [Finsupp.sum_sub_index (h := fun p n => n • p) (fun _ _ _ => sub_smul _ _ _),
      Finsupp.sum_add_index' (h := fun (p : ℂ ⧸ L.lattice) (n : ℤ) => n • p)
        (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
    simp

-- Points that already sum to a lattice vector need not sum to `0`: here `ω₁ + 0 - 0 = ω₁`.
example (L : PeriodPair) :
    ∃ f : ℂ → ℂ, L.IsEllipticFunction f ∧ ∀ z, meromorphicOrderAt f z =
      ((Nat.card {i // z - ![L.ω₁] i ∈ L.lattice} : ℤ) -
        Nat.card {i // z - ![0] i ∈ L.lattice} : ℤ) :=
  exists_isEllipticFunction_meromorphicOrderAt_eq L _ _ (by simpa using L.ω₁_mem_lattice)

-- The zero divisor is the divisor of an elliptic function.
example (L : PeriodPair) :
    ∃ f : ℂ → ℂ, L.IsEllipticFunction f ∧ ∀ z, meromorphicOrderAt f z = 0 := by
  obtain ⟨f, hf, h⟩ := exists_isEllipticFunction_meromorphicOrderAt_eq_divisor L 0 (by simp)
    (by simp)
  exact ⟨f, hf, fun z => by simpa using h z⟩

-- Necessity: an elliptic function whose divisor is `[p] + [q] - [r] - [s]`, with multiplicities
-- counted as in `hord` and no other zeros or poles, satisfies `p + q - r - s ∈ Λ`.
example (L : PeriodPair) (f : ℂ → ℂ) (hf : L.IsEllipticFunction f) (p q r s : ℂ)
    (hord : ∀ z, meromorphicOrderAt f z =
      ((Nat.card {i // z - ![p, q] i ∈ L.lattice} : ℤ) -
        Nat.card {j // z - ![r, s] j ∈ L.lattice} : ℤ)) :
    p + q - (r + s) ∈ L.lattice := by
  simpa [Fin.sum_univ_two] using hf.sum_sub_sum_mem_lattice_of_meromorphicOrderAt_eq _ _ hord

-- Necessity, degree: there is no elliptic function with a single simple pole and no zeros.
example (L : PeriodPair) (f : ℂ → ℂ) (hf : L.IsEllipticFunction f) (r : ℂ) :
    ¬ ∀ z, meromorphicOrderAt f z =
      ((Nat.card {i : Fin 0 // z - ![] i ∈ L.lattice} : ℤ) -
        Nat.card {j // z - ![r] j ∈ L.lattice} : ℤ) := fun hord => by
  simpa using hf.card_eq_card_of_meromorphicOrderAt_eq _ _ hord

-- The full statement for divisors: `[p] - [q]` is principal if and only if `p = q` in `ℂ ⧸ Λ`.
example (L : PeriodPair) (p q : ℂ ⧸ L.lattice) :
    (∃ f : ℂ → ℂ, L.IsEllipticFunction f ∧ ∀ z, meromorphicOrderAt f z =
      (Finsupp.single p 1 - Finsupp.single q 1 : ℂ ⧸ L.lattice →₀ ℤ) (Submodule.Quotient.mk z)) ↔
      p = q := by
  rw [exists_isEllipticFunction_meromorphicOrderAt_eq_divisor_iff,
    Finsupp.sum_sub_index (h := fun p n => n • p) (fun _ _ _ => sub_smul _ _ _),
    Finsupp.sum_sub_index (fun _ _ _ => rfl)]
  simp [sub_eq_zero]

end MathlibExtTest.Analysis.SpecialFunctions.Elliptic.AbelTheorem
