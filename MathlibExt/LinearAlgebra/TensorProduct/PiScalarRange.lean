/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Coeff

/-!
# The image of the native tensor comparison on products of the scalar module

The native map `piScalarRightHom` sends `m ⊗ f` to the family `f i • m`.
Its image consists exactly of families contained in the span of a single
finite subset of the module. A finite-span presentation constructs a
tensor preimage, even when the index type is infinite.

Finite generation therefore gives surjectivity of this map. For the
polynomial module over a nontrivial commutative semiring, the countable
family `X^n` has no such finite-span bound, so the map is not surjective.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct BigOperators

universe u v w

namespace TensorProduct

section FamilyRange

variable (R : Type u) [CommSemiring R] (M : Type v) [AddCommMonoid M] [Module R M]
    (ι : Type w)

local notation "q" => piScalarRightHom R R M ι

/-- Every image family lies in the span of one finite subset of the original module. -/
theorem piScalarRightHom_uniform_span (x : M ⊗[R] (ι → R)) :
    ∃ s : Finset M, ∀ i, q x i ∈ Submodule.span R (s : Set M) := by
  classical
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · refine ⟨∅, fun i => ?_⟩
    simpa only [map_zero, Pi.zero_apply] using
      (Submodule.zero_mem (Submodule.span R ((∅ : Finset M) : Set M)))
  · intro m f
    have hm : m ∈ Submodule.span R (({m} : Finset M) : Set M) :=
      Submodule.subset_span (by simp)
    exact ⟨{m}, fun i => by
      simpa only [piScalarRightHom_tmul] using
        Submodule.smul_mem (Submodule.span R (({m} : Finset M) : Set M)) (f i) hm⟩
  · intro x y hx hy
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    have hS : Submodule.span R (s : Set M) ≤
        Submodule.span R ((s ∪ t : Finset M) : Set M) :=
      Submodule.span_mono (by
        intro m hm
        exact Finset.mem_union.mpr (Or.inl hm))
    have hT : Submodule.span R (t : Set M) ≤
        Submodule.span R ((s ∪ t : Finset M) : Set M) :=
      Submodule.span_mono (by
        intro m hm
        exact Finset.mem_union.mpr (Or.inr hm))
    refine ⟨s ∪ t, fun i => ?_⟩
    simpa only [map_add, Pi.add_apply] using
      Submodule.add_mem (Submodule.span R ((s ∪ t : Finset M) : Set M))
        (hS (hs i)) (hT (ht i))

/-- A family is in the image exactly when one finite subset spans all its coordinates. -/
theorem piScalarRightHom_mem_range_iff (f : ι → M) :
    f ∈ LinearMap.range q ↔
      ∃ s : Finset M, ∀ i, f i ∈ Submodule.span R (s : Set M) := by
  classical
  constructor
  · rintro ⟨x, rfl⟩
    exact piScalarRightHom_uniform_span R M ι x
  · rintro ⟨s, hs⟩
    let a (i : ι) : s → R := Classical.choose
      ((Submodule.mem_span_finset' (R := R) (s := s) (x := f i)).1 (hs i))
    have ha (i : ι) : ∑ m : s, a i m • (m : M) = f i := Classical.choose_spec
      ((Submodule.mem_span_finset' (R := R) (s := s) (x := f i)).1 (hs i))
    let x : M ⊗[R] (ι → R) := ∑ m : s, (m : M) ⊗ₜ[R] (fun i => a i m)
    refine ⟨x, ?_⟩
    funext i
    simpa only [x, map_sum, Finset.sum_apply, piScalarRightHom_tmul] using ha i

/-- Finite generation suffices for surjectivity of the native scalar-product comparison. -/
theorem piScalarRightHom_surjective_of_finite [Module.Finite R M] :
    Function.Surjective q := by
  classical
  intro f
  apply (piScalarRightHom_mem_range_iff R M ι f).2
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  refine ⟨s, fun i => ?_⟩
  simpa only [hs] using (show f i ∈ (⊤ : Submodule R M) from trivial)

end FamilyRange

section Polynomial

variable (R : Type u) [CommSemiring R] [Nontrivial R]

/-- Polynomial tensoring fails to cover the actual countable family of all powers of `X`. -/
theorem polynomial_piScalarRightHom_not_surjective :
    ¬ Function.Surjective (piScalarRightHom R R (Polynomial R) ℕ) := by
  classical
  intro h
  obtain ⟨s, hs⟩ := (piScalarRightHom_mem_range_iff R (Polynomial R) ℕ
    (fun n => Polynomial.X ^ n)).1 (h (fun n => Polynomial.X ^ n))
  let N := s.sup (fun p => p.natDegree) + 1
  have hspan : Submodule.span R (s : Set (Polynomial R)) ≤
      LinearMap.ker (Polynomial.lcoeff R N) := by
    apply Submodule.span_le.2
    intro p hp
    change p.coeff N = 0
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun p : Polynomial R => p.natDegree) hp)
  have hz := hspan (hs N)
  change (Polynomial.X ^ N : Polynomial R).coeff N = 0 at hz
  rw [Polynomial.coeff_X_pow_self] at hz
  exact one_ne_zero hz

end Polynomial

end TensorProduct
