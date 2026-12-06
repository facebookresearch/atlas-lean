/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.FreeMonoid.StableSubmonoid

/-! # Tests for stability and basis factorization in free monoids -/

namespace FreeMonoid

-- Every word belongs to the full submonoid, so every overlap is resolved.
example : IsSubmonoidBasis (⊤ : Submonoid (FreeMonoid Bool)) (submonoidAtoms ⊤) := by
  apply IsStableSubmonoid.isSubmonoidBasis_atoms
  intro _ v _ _ _ _ _
  exact Submonoid.mem_top v

-- The empty word is not a generator, whereas a one-letter word is indecomposable.
example : (1 : FreeMonoid Bool) ∉ submonoidAtoms (⊤ : Submonoid (FreeMonoid Bool)) :=
  fun h => h.2.1 rfl

private theorem no_empty_word {α : Type*} {u : FreeMonoid α} (h : u ≠ 1) : u.toList ≠ [] :=
  fun he => h (toListEquiv.injective he)

example : of true ∈ submonoidAtoms (⊤ : Submonoid (FreeMonoid Bool)) := by
  refine ⟨Submonoid.mem_top _, of_ne_one _, ?_⟩
  intro u v _ _ hnu hnv e
  have h := congrArg (fun w : FreeMonoid Bool => w.toList.length) e
  simp only [toList_mul, List.length_append, toList_of, List.length_cons, List.length_nil] at h
  have hu := List.length_pos_iff.mpr (no_empty_word hnu)
  have hv := List.length_pos_iff.mpr (no_empty_word hnv)
  omega

-- The empty word and the words of length at least two are closed under concatenation.
private def nonsingleton : Submonoid (FreeMonoid Unit) where
  carrier := {w | w.toList.length ≠ 1}
  one_mem' := by change (1 : FreeMonoid Unit).toList.length ≠ 1; decide
  mul_mem' := by
    intro u v hu hv
    change u.toList.length ≠ 1 at hu
    change v.toList.length ≠ 1 at hv
    change (u * v).toList.length ≠ 1
    rw [toList_mul, List.length_append]
    omega

-- With u = aa, v = a and w = aa the four outside words belong, but the middle does not.
example : ¬IsFreeSubmonoid nonsingleton := by
  intro hf
  have stable := (isFreeSubmonoid_iff_isStableSubmonoid nonsingleton).mp hf
  let u := ofList [(), ()]
  let v := of ()
  have hu : u ∈ nonsingleton := show u.toList.length ≠ 1 from by decide +kernel
  have hvu : v * u ∈ nonsingleton := show (v * u).toList.length ≠ 1 from by decide +kernel
  have huv : u * v ∈ nonsingleton := show (u * v).toList.length ≠ 1 from by decide +kernel
  have hv : v ∉ nonsingleton := show ¬(v.toList.length ≠ 1) from by decide +kernel
  exact hv (stable hu hvu huv hu)

private theorem atom_of_two_or_three {w : FreeMonoid Unit}
    (h₂ : 2 ≤ w.toList.length) (h₃ : w.toList.length ≤ 3) : w ∈ submonoidAtoms nonsingleton := by
  refine ⟨show w.toList.length ≠ 1 from by omega, ?_, ?_⟩
  · intro e
    rw [e, toList_one, List.length_nil] at h₂
    omega
  · intro u v hu hv hnu hnv e
    change u.toList.length ≠ 1 at hu
    change v.toList.length ≠ 1 at hv
    have hu₀ := List.length_pos_iff.mpr (no_empty_word hnu)
    have hv₀ := List.length_pos_iff.mpr (no_empty_word hnv)
    have h := congrArg (fun z : FreeMonoid Unit => z.toList.length) e
    simp only [toList_mul, List.length_append] at h
    omega

-- Two actual different lists of indecomposables give the same six-letter word.
example : ¬Function.Injective (@basisProduct Unit (submonoidAtoms nonsingleton)) := by
  intro h
  let a : submonoidAtoms nonsingleton := ⟨ofList [(), ()], atom_of_two_or_three (by decide)
    (by decide)⟩
  let b : submonoidAtoms nonsingleton := ⟨ofList [(), (), ()], atom_of_two_or_three (by decide)
    (by decide)⟩
  have e : basisProduct [a, a, a] = basisProduct [b, b] := rfl
  have impossible : (3 : ℕ) = 2 := congrArg List.length (h e)
  omega

end FreeMonoid
