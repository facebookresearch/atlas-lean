/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.DirectSum.Module

/-!
# Diagonalizability by geometric and algebraic multiplicities

When the characteristic polynomial splits, its root multiplicities add to the dimension.
Equality with the dimensions of the individual eigenspaces makes their independent sum fill
the whole space.

## Main results

- `LinearMap.exists_diagonal_basis_iff_finrank_eigenspace`: an operator whose characteristic
  polynomial splits has a diagonal matrix in some basis exactly when every eigenvalue has equal
  geometric and algebraic multiplicities.
-/

public section

open Module

namespace LinearMap

/-- **Diagonalizability by multiplicities.** Let $T$ be an endomorphism of a finite-dimensional
vector space over a field, with characteristic polynomial split over that field. A basis in
which the matrix of $T$ is diagonal exists if and only if, for every eigenvalue $\lambda$, the
dimension of $\ker(T-\lambda I)$ is the multiplicity of $\lambda$ in the characteristic polynomial.

Over the complex numbers, the criterion that every generalized eigenvector be an eigenvector
is posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., §8A, Exercise 15
(p. 307).
Over $\mathbb C$, §8B, 8.23 and 8.26 (pp. 310–311) identify the generalized eigenspace
dimensions as the exponents in the characteristic polynomial. The root-multiplicity criterion
over an arbitrary field where the characteristic polynomial splits, including dimension zero,
is proved here.

See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 4, §2.5.
-/
theorem exists_diagonal_basis_iff_finrank_eigenspace {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (hf : f.charpoly.Splits) :
    (∃ (b : Basis (Fin (finrank K V)) K V) (d : Fin (finrank K V) → K),
      LinearMap.toMatrix b b f = Matrix.diagonal d) ↔
      ∀ μ, f.HasEigenvalue μ → finrank K (f.eigenspace μ) = f.charpoly.rootMultiplicity μ := by
  classical
  constructor
  · rintro ⟨b, d, hd⟩ μ _
    have he : f = (Matrix.diagonal d).toLin b b := by rw [← hd, Matrix.toLin_toMatrix]
    rw [← f.finrank_maxGenEigenspace_eq μ, he, Matrix.maxGenEigenspace_toLin_diagonal_eq_eigenspace]
  · intro hdim
    let S := f.charpoly.roots.toFinset
    let E := fun i : S ↦ f.eigenspace (i : K)
    have hsum : ∑ i : S, finrank K (E i) = finrank K V := by
      calc ∑ i : S, finrank K (E i) = ∑ i : S, f.charpoly.rootMultiplicity (i : K) := by
             apply Finset.sum_congr rfl
             intro i _
             exact hdim i ((f.hasEigenvalue_iff_isRoot_charpoly _).mpr
               (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp i.property)))
           _ = f.charpoly.roots.card := by
             simp only [← Polynomial.count_roots]
             rw [← Finset.sum_subtype S (fun _ ↦ Iff.rfl) (fun i ↦ f.charpoly.roots.count i)]
             exact Multiset.toFinset_sum_count_eq _
           _ = _ := hf.natDegree_eq_card_roots.symm.trans f.charpoly_natDegree
    have hinj : Function.Injective (DirectSum.coeLinearMap E) :=
      (f.eigenspaces_iSupIndep.comp (Subtype.val_injective (p := (· ∈ S)))).dfinsupp_lsum_injective
    let _ := FiniteDimensional.of_injective (DirectSum.coeLinearMap E) hinj
    have hi : DirectSum.IsInternal E := ⟨hinj, (injective_iff_surjective_of_finrank_eq_finrank
      ((Module.finrank_directSum K (fun i : S ↦ E i)).trans hsum)).mp hinj⟩
    let b := hi.collectedBasis (fun i ↦ Module.finBasis K (E i))
    let e : (Σ i : S, Fin (finrank K (E i))) ≃ Fin (finrank K V) :=
      Fintype.equivOfCardEq (by simpa using hsum)
    let μ := fun j ↦ ((e.symm j).1 : K)
    have hact (j) : f (b.reindex e j) = μ j • b.reindex e j :=
      Module.End.mem_eigenspace_iff.mp (by
        rw [Basis.reindex_apply]
        exact hi.collectedBasis_mem _ (e.symm j))
    refine ⟨b.reindex e, μ, ?_⟩
    ext i j
    rw [LinearMap.toMatrix_apply, hact, map_smul, Basis.repr_self]
    by_cases h : i = j <;> simp [h]

end LinearMap
