/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# Finite right-coset decomposition of a congruence-group double coset
-/

open scoped Pointwise

namespace CongruenceSubgroup

/-- For a group `Γ` of positive level `N` and a rational invertible matrix `α` with
positive determinant, `Γα = Γ ∩ α⁻¹Γα` has finite index in `Γ`. Every disjoint
right-coset decomposition `Γ = ⋃ i, Γα βᵢ` has finitely many indices and induces
`Γ α Γ = ⋃ i, Γ α βᵢ`, with the same representatives and pairwise disjoint right cosets.
The embedding `e` places integral special-linear matrices in the rational general
linear group; `H` is the embedded `Γ`, and `K` is `Γα` in the integral group.

Source: J. S. Milne, *Modular Functions and Modular Forms*, version 1.31 (2017),
Chapter I, §5, Lemmas 5.29–5.30, p. 80,
[course notes](https://www.jmilne.org/math/CourseNotes/MF.pdf). -/
public theorem_wanted finiteIndex_inter_conj_and_doubleCoset_decomposition
    (N : ℕ) (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (α : Matrix.GeneralLinearGroup (Fin 2) ℚ)
    (hN : 0 < N) (hΓ1 : Gamma1 N ≤ Γ) (hΓ0 : Γ ≤ Gamma0 N)
    (hα : 0 < (Matrix.GeneralLinearGroup.det α : ℚ)) :
    let e := Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℚ
    let H := Γ.map e
    let K := Γ ⊓ H.comap ((MulAut.conj α).toMonoidHom.comp e)
    K.IsFiniteRelIndex Γ ∧
      ∀ (I : Type*) (β : I → Γ),
        (hcover : (Γ : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) =
          ⋃ i, MulOpposite.op (β i : Matrix.SpecialLinearGroup (Fin 2) ℤ) •
            (K : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ))) →
        (hdisjoint : Pairwise fun i j =>
          Disjoint
            (MulOpposite.op (β i : Matrix.SpecialLinearGroup (Fin 2) ℤ) •
              (K : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)))
            (MulOpposite.op (β j : Matrix.SpecialLinearGroup (Fin 2) ℤ) •
              (K : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)))) →
        Finite I ∧
          DoubleCoset.doubleCoset α (H : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ)) H =
            ⋃ i, MulOpposite.op (α * e (β i)) •
              (H : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ)) ∧
          Pairwise fun i j =>
            Disjoint
              (MulOpposite.op (α * e (β i)) •
                (H : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ)))
              (MulOpposite.op (α * e (β j)) •
                (H : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ)))

end CongruenceSubgroup
