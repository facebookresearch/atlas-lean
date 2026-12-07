/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Cheminformatics.CoulombMatrix
public import MathlibExt.Analysis.InnerProductSpace.HoffmanWielandt
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

namespace WantedExt.Chemistry.EigenspectrumDistanceWanted

open Domains.Chemistry.Cheminformatics.CoulombMatrix
open scoped BigOperators

/-- The real Coulomb eigenvalues with multiplicity, in decreasing signed order. -/
noncomputable def signedSpectrum {n : ℕ} (Z : Fin n → ℝ)
    (R : Fin n → EuclideanSpace ℝ (Fin 3)) : Fin n → ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr (coulombMatrix_isSymm Z R))).eigenvalues
      finrank_euclideanSpace_fin

/-- Decreasing magnitude, with decreasing signed value for equal magnitudes. -/
def IsMagnitudeOrdered {n : ℕ} (ε : Fin n → ℝ) : Prop :=
  Antitone (fun i ↦ |ε i|) ∧
    ∀ i j, i ≤ j → |ε i| = |ε j| → ε j ≤ ε i

/-- Stable magnitude sorting preserves the signed order of equal-magnitude eigenvalues. -/
noncomputable def eigenspectrum {n : ℕ} (Z : Fin n → ℝ)
    (R : Fin n → EuclideanSpace ℝ (Fin 3)) : Fin n → ℝ :=
  signedSpectrum Z R ∘ Tuple.sortDesc (fun i ↦ |signedSpectrum Z R i|)

/-- Extend a spectrum with trailing zeros, without sorting the padding. -/
def paddedSpectrum {n : ℕ} (ε : Fin n → ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  if h : i.val < n then ε (i.castLT h) else 0

/-- Euclidean distance between the spectra padded to the larger nucleus count. -/
noncomputable def eigenspectrumDistance {n m : ℕ} (Z : Fin n → ℝ)
    (R : Fin n → EuclideanSpace ℝ (Fin 3)) (W : Fin m → ℝ)
    (S : Fin m → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (∑ i : Fin (max n m),
    |paddedSpectrum (eigenspectrum Z R) (max n m) i -
      paddedSpectrum (eigenspectrum W S) (max n m) i| ^ 2)

/-- The magnitude-ordered, multiplicity-preserving Coulomb eigenspectrum gives a well-defined
pseudometric after trailing-zero padding. The prescribed ordering is unique among permutations
of the eigenvalue tuple. Distance is nonnegative, vanishes on the diagonal, is symmetric and
satisfies the triangle inequality, and vanishes exactly for equal padded spectra. Relabelling
atoms and applying independent Euclidean isometries preserve the distance. These algebraic laws
also hold for the total Coulomb formula, without positive charges or collision-free positions.

For fixed nucleus counts, the spectrum and distance are jointly continuous in charges and
positions at positive-charge, collision-free configurations with pairwise distinct eigenvalue
magnitudes. They are also jointly continuous when the Coulomb matrix of each molecule is
positive definite, without a separation assumption, including repeated positive eigenvalues.
A positive-charge, collision-free configuration with a nonzero opposite-sign eigenvalue pair
of equal magnitude exists where both the spectrum and the distance to that configuration are
discontinuous as positions vary. Equal spectra do not imply molecular identity.

For example, three equal charges with common diagonal `a > 0` and off-diagonal entries
`3a/2, a/√2, a/√2` have eigenvalues `3a, a/2, -a/2`; varying the two equal off-diagonal
entries through `a/√2` swaps the final magnitude-ordered coordinates.

Source: M. Rupp, A. Tkatchenko, K.-R. Müller and O. A. von Lilienfeld,
*Fast and Accurate Modeling of Molecular Atomization Energies with Machine Learning*,
Phys. Rev. Lett. 108 (2012), 058301, paragraph after Eq. (1),
https://doi.org/10.1103/PhysRevLett.108.058301; https://arxiv.org/abs/1109.2618v1.
The signed tie rule is an additional convention. The continuity conditions and opposite-sign
crossing correct the unconditional continuity assertion in criterion (iv) of the source. -/
theorem_wanted eigenspectrum_distance :
    (∀ (n : ℕ) (Z : Fin n → ℝ) (R : Fin n → EuclideanSpace ℝ (Fin 3)),
      IsMagnitudeOrdered (eigenspectrum Z R) ∧
      (∀ μ : ℝ, (Finset.univ.filter (fun i ↦ eigenspectrum Z R i = μ)).card =
        Module.finrank ℝ (Module.End.eigenspace (coulombMatrix Z R).toEuclideanLin μ)) ∧
      (∀ σ : Equiv.Perm (Fin n), IsMagnitudeOrdered (signedSpectrum Z R ∘ σ) →
        signedSpectrum Z R ∘ σ = eigenspectrum Z R)) ∧
    (∀ (n m : ℕ) (Z : Fin n → ℝ) (R : Fin n → EuclideanSpace ℝ (Fin 3))
      (W : Fin m → ℝ) (S : Fin m → EuclideanSpace ℝ (Fin 3)),
      0 ≤ eigenspectrumDistance Z R W S) ∧
    (∀ (n : ℕ) (Z : Fin n → ℝ) (R : Fin n → EuclideanSpace ℝ (Fin 3)),
      eigenspectrumDistance Z R Z R = 0) ∧
    (∀ (n m : ℕ) (Z : Fin n → ℝ) (R : Fin n → EuclideanSpace ℝ (Fin 3))
      (W : Fin m → ℝ) (S : Fin m → EuclideanSpace ℝ (Fin 3)),
      eigenspectrumDistance Z R W S = eigenspectrumDistance W S Z R) ∧
    (∀ (n m k : ℕ) (Z : Fin n → ℝ) (R : Fin n → EuclideanSpace ℝ (Fin 3))
      (W : Fin m → ℝ) (S : Fin m → EuclideanSpace ℝ (Fin 3))
      (V : Fin k → ℝ) (T : Fin k → EuclideanSpace ℝ (Fin 3)),
      eigenspectrumDistance Z R V T ≤
        eigenspectrumDistance Z R W S + eigenspectrumDistance W S V T) ∧
    (∀ (n m : ℕ) (Z : Fin n → ℝ) (R : Fin n → EuclideanSpace ℝ (Fin 3))
      (W : Fin m → ℝ) (S : Fin m → EuclideanSpace ℝ (Fin 3)),
      eigenspectrumDistance Z R W S = 0 ↔
        paddedSpectrum (eigenspectrum Z R) (max n m) =
          paddedSpectrum (eigenspectrum W S) (max n m)) ∧
    (∀ (n m : ℕ) (Z : Fin n → ℝ) (R : Fin n → EuclideanSpace ℝ (Fin 3))
      (W : Fin m → ℝ) (S : Fin m → EuclideanSpace ℝ (Fin 3))
      (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)),
      eigenspectrumDistance (Z ∘ σ) (R ∘ σ) (W ∘ τ) (S ∘ τ) =
        eigenspectrumDistance Z R W S) ∧
    (∀ (n m : ℕ) (Z : Fin n → ℝ) (R : Fin n → EuclideanSpace ℝ (Fin 3))
      (W : Fin m → ℝ) (S : Fin m → EuclideanSpace ℝ (Fin 3))
      (f g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      Isometry f → Isometry g →
        eigenspectrumDistance Z (f ∘ R) W (g ∘ S) = eigenspectrumDistance Z R W S) ∧
    (∀ (n : ℕ) (Z : Fin n → ℝ) (R : Fin n → EuclideanSpace ℝ (Fin 3)),
      (∀ i, 0 < Z i) → Function.Injective R →
      Function.Injective (fun i ↦ |eigenspectrum Z R i|) →
        ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → EuclideanSpace ℝ (Fin 3)) ↦
          eigenspectrum p.1 p.2) (Z, R)) ∧
    (∀ (n m : ℕ) (Z : Fin n → ℝ) (R : Fin n → EuclideanSpace ℝ (Fin 3))
      (W : Fin m → ℝ) (S : Fin m → EuclideanSpace ℝ (Fin 3)),
      (∀ i, 0 < Z i) → (∀ j, 0 < W j) → Function.Injective R → Function.Injective S →
      Function.Injective (fun i ↦ |eigenspectrum Z R i|) →
      Function.Injective (fun j ↦ |eigenspectrum W S j|) →
        ContinuousAt (fun p : ((Fin n → ℝ) × (Fin n → EuclideanSpace ℝ (Fin 3))) ×
          ((Fin m → ℝ) × (Fin m → EuclideanSpace ℝ (Fin 3))) ↦
          eigenspectrumDistance p.1.1 p.1.2 p.2.1 p.2.2) ((Z, R), (W, S))) ∧
    (∀ (n : ℕ) (Z : Fin n → ℝ) (R : Fin n → EuclideanSpace ℝ (Fin 3)),
      (∀ i, 0 < Z i) → Function.Injective R → (coulombMatrix Z R).PosDef →
        ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → EuclideanSpace ℝ (Fin 3)) ↦
          eigenspectrum p.1 p.2) (Z, R)) ∧
    (∀ (n m : ℕ) (Z : Fin n → ℝ) (R : Fin n → EuclideanSpace ℝ (Fin 3))
      (W : Fin m → ℝ) (S : Fin m → EuclideanSpace ℝ (Fin 3)),
      (∀ i, 0 < Z i) → (∀ j, 0 < W j) → Function.Injective R → Function.Injective S →
      (coulombMatrix Z R).PosDef → (coulombMatrix W S).PosDef →
        ContinuousAt (fun p : ((Fin n → ℝ) × (Fin n → EuclideanSpace ℝ (Fin 3))) ×
          ((Fin m → ℝ) × (Fin m → EuclideanSpace ℝ (Fin 3))) ↦
          eigenspectrumDistance p.1.1 p.1.2 p.2.1 p.2.2) ((Z, R), (W, S))) ∧
    (∃ (n : ℕ) (Z : Fin n → ℝ) (R : Fin n → EuclideanSpace ℝ (Fin 3)),
      (∀ i, 0 < Z i) ∧ Function.Injective R ∧
      (∃ i j : Fin n, eigenspectrum Z R i ≠ 0 ∧
        eigenspectrum Z R j = -eigenspectrum Z R i) ∧
      ¬ContinuousAt (fun P : Fin n → EuclideanSpace ℝ (Fin 3) ↦ eigenspectrum Z P) R ∧
      ¬ContinuousAt (fun P : Fin n → EuclideanSpace ℝ (Fin 3) ↦
        eigenspectrumDistance Z P Z R) R)

end WantedExt.Chemistry.EigenspectrumDistanceWanted
