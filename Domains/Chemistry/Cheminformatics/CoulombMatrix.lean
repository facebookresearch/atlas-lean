/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Coulomb matrix of a molecule

In atomic units, nuclei with charges `Z` and positions `R` have diagonal entries
`(1 / 2) * (Z i) ^ (12 / 5 : ℝ)` (an empirical free-atom energy fit), and distinct labels
have entry `Z i * Z j / dist (R i) (R j)` (pairwise nuclear repulsion). The physical domain
is a finite family in Euclidean three-space with `∀ i, 0 < Z i` and `Function.Injective R`.
There every entry is positive, the diagonal determines the charges, and the off-diagonal
entries then determine every pairwise distance. No reconstruction of coordinates is asserted.

The same formulas define a total real matrix in any metric space, including at collisions
(where Lean's division by zero gives zero) and for nonpositive charges. Symmetry, invariance
under isometries (including translations, rotations, and reflections in Euclidean space), and
simultaneous permutation of rows and columns hold even for this extension. Padding with dummy
labels of charge zero preserves the original block and adds only zero rows and columns.

Source: M. Rupp, A. Tkatchenko, K.-R. Müller, and O. A. von Lilienfeld,
*Fast and Accurate Modeling of Molecular Atomization Energies with Machine Learning*, Eq. (1),
[Phys. Rev. Lett. 108, 058301 (2012)](https://doi.org/10.1103/PhysRevLett.108.058301).
-/

@[expose] public section

namespace Domains.Chemistry.Cheminformatics.CoulombMatrix

variable {ι E F : Type*} [DecidableEq ι]

/-- For real charges `Z` and positions `R` in a metric space, return the matrix with diagonal
`(1 / 2) * (Z i) ^ (12 / 5 : ℝ)` and off-diagonal `Z i * Z j / dist (R i) (R j)`.
For finite nuclei in Euclidean three-space with `∀ i, 0 < Z i` and `Function.Injective R`,
these are the empirical diagonal fit and pairwise repulsions. No such hypotheses are required
for the total extension: in particular, distinct labels at the same position have entry zero. -/
noncomputable def coulombMatrix [MetricSpace E] (Z : ι → ℝ) (R : ι → E) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) * (Z i) ^ (12 / 5 : ℝ)
    else Z i * Z j / dist (R i) (R j)

section Metric

variable [MetricSpace E] (Z : ι → ℝ) (R : ι → E)

/-- For any label `i`, the diagonal entry is half its charge to the power `12/5`, independent
of position. This holds for the total formula, without positive charges or distinct sites. -/
@[simp] theorem coulombMatrix_diag (i : ι) :
    coulombMatrix Z R i i = (1 / 2 : ℝ) * (Z i) ^ (12 / 5 : ℝ) := by
  simp [coulombMatrix]

/-- For `i ≠ j`, the entry is the charge product divided by the distance. This total identity
requires neither positive charges nor distinct sites; at coincident sites its value is zero. -/
theorem coulombMatrix_offDiag {i j : ι} (h : i ≠ j) :
    coulombMatrix Z R i j = Z i * Z j / dist (R i) (R j) := by
  simp [coulombMatrix, h]

/-- For arbitrary real charges and sites in a metric space, the total matrix is symmetric,
including outside the physical domain of positive charges and distinct sites. -/
theorem coulombMatrix_isSymm : (coulombMatrix Z R).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  by_cases h : i = j
  · subst j; rfl
  · rw [coulombMatrix_offDiag Z R (Ne.symm h), coulombMatrix_offDiag Z R h, mul_comm, dist_comm]

/-- If `∀ i, 0 < Z i` and `Function.Injective R`, then every entry is strictly positive.
Unlike symmetry, this physical conclusion does not hold for the unrestricted total matrix. -/
theorem coulombMatrix_pos (hZ : ∀ i, 0 < Z i) (hR : Function.Injective R) (i j : ι) :
    0 < coulombMatrix Z R i j := by
  by_cases h : i = j
  · subst j
    rw [coulombMatrix_diag]
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (hZ i) _)
  · rw [coulombMatrix_offDiag Z R h]
    exact div_pos (mul_pos (hZ i) (hZ j)) (dist_pos.mpr (hR.ne h))

/-- For arbitrary charges and sites and any isometry `f` between metric spaces, applying `f` to
all sites leaves the total matrix unchanged. Neither positivity nor injectivity of `R` is needed;
in Euclidean three-space this includes rotations and reflections of physical configurations. -/
theorem coulombMatrix_isometry [MetricSpace F] {f : E → F} (hf : Isometry f) :
    coulombMatrix Z (f ∘ R) = coulombMatrix Z R := by
  ext i j
  simp only [coulombMatrix, Matrix.of_apply, Function.comp_apply, hf.dist_eq]

/-- For any permutation `σ`, replacing the charge and site at `i` by those at `σ i` selects
row `σ i` and column `σ j` at entry `(i,j)`. This holds for the total formula, without
positivity, distinct sites, or even finiteness of the label type. -/
theorem coulombMatrix_relabel (σ : Equiv.Perm ι) :
    coulombMatrix (Z ∘ σ) (R ∘ σ) = (coulombMatrix Z R).submatrix σ σ := by
  ext i j
  simp only [coulombMatrix, Matrix.of_apply, Matrix.submatrix_apply, Function.comp_apply,
    EmbeddingLike.apply_eq_iff_eq]

/-- For finitely many labels and a permutation `σ`, the matrix of the relabelled data is
`P * M * P.transpose`, where `P` has its unit in row `i` at column `σ i`. This conjugation law
holds for the total formula, not only for positive charges and distinct physical sites. -/
theorem coulombMatrix_relabel_conj [Fintype ι] (σ : Equiv.Perm ι) :
    let P : Matrix ι ι ℝ := σ.toPEquiv.toMatrix
    coulombMatrix (Z ∘ σ) (R ∘ σ) = P * coulombMatrix Z R * P.transpose := by
  dsimp only
  rw [coulombMatrix_relabel, ← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

/-- On the nonnegative real charges, the empirical diagonal fit `z ↦ (1/2) * z^(12/5)` is
strictly increasing. This includes all positive physical charges; no monotonicity is asserted
for the total real-power formula on negative charges. No position data enter this fit. -/
theorem diagonalFit_strictMonoOn :
    StrictMonoOn (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ (12 / 5 : ℝ)) (Set.Ici 0) := by
  intro x hx y _ hxy
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx hxy (by norm_num)) (by norm_num)

/-- For a second charge function `W` and sites `S` in any metric space, the diagonal entries at
`i` agree exactly when the charges do, provided `0 ≤ Z i` and `0 ≤ W i`. This includes the
physical positive regime; neither distinct sites nor signs at other labels are required. -/
theorem coulombMatrix_diag_eq_iff [MetricSpace F] (W : ι → ℝ) (S : ι → F) (i : ι)
    (hZ : 0 ≤ Z i) (hW : 0 ≤ W i) :
    coulombMatrix Z R i i = coulombMatrix W S i i ↔ Z i = W i := by
  rw [coulombMatrix_diag, coulombMatrix_diag]
  exact diagonalFit_strictMonoOn.injOn.eq_iff hZ hW

/-- For distinct labels with nonzero charges, their distance is their charge product divided by
that off-diagonal entry. This recovers a physical separation for positive charges at distinct
sites; even at a collision it holds for the total formula, with both sides zero. -/
theorem dist_eq_div_coulombMatrix {i j : ι} (h : i ≠ j) (hi : Z i ≠ 0) (hj : Z j ≠ 0) :
    dist (R i) (R j) = Z i * Z j / coulombMatrix Z R i j := by
  rw [coulombMatrix_offDiag Z R h, div_div_cancel₀ (mul_ne_zero hi hj)]

/-- If `Z` and `W` are everywhere positive and `R` and `S` take values in metric spaces, their
labelled matrices are equal exactly when the charges and all pairwise distances agree. Physical
sites are injective; for the total extension this characterization remains true at collisions.
It says nothing about choosing coordinates or extending a distance correspondence to an isometry. -/
theorem coulombMatrix_eq_iff [MetricSpace F] (W : ι → ℝ) (S : ι → F)
    (hZ : ∀ i, 0 < Z i) (hW : ∀ i, 0 < W i) :
    coulombMatrix Z R = coulombMatrix W S ↔
      Z = W ∧ ∀ i j, dist (R i) (R j) = dist (S i) (S j) := by
  constructor
  · intro hM
    have hZW : Z = W := funext fun i ↦
      (coulombMatrix_diag_eq_iff Z R W S i (hZ i).le (hW i).le).mp (congrArg (· i i) hM)
    subst W
    refine ⟨rfl, fun i j ↦ ?_⟩
    by_cases h : i = j
    · subst j; simp
    · rw [dist_eq_div_coulombMatrix Z R h (hZ i).ne' (hZ j).ne', hM,
        ← dist_eq_div_coulombMatrix Z S h (hZ i).ne' (hZ j).ne']
  · rintro ⟨rfl, hdist⟩
    ext i j
    simp only [coulombMatrix, Matrix.of_apply, hdist]

/-- Add any family of dummy labels `κ`, all of charge zero and at arbitrary sites `D`. The total
matrix on `ι ⊕ κ` has the original matrix in the real-atom block and zeros in the other three
blocks. The original charges and sites need not be physical; the dummies themselves are not
positive-charge nuclei. -/
theorem coulombMatrix_zeroPad {κ : Type*} [DecidableEq κ] (D : κ → E) :
    coulombMatrix (Sum.elim Z (fun _ : κ ↦ 0)) (Sum.elim R D) =
      Matrix.fromBlocks (coulombMatrix Z R) 0 0 0 := by
  ext i j
  cases i <;> cases j <;>
    simp [coulombMatrix, Matrix.fromBlocks, Real.zero_rpow (by norm_num : (12 / 5 : ℝ) ≠ 0)]

end Metric

/-- For positions in a normed additive commutative group and any vector `v`, translating all
positions by `v` leaves the matrix unchanged. No positivity or injectivity hypotheses are needed
for this identity of the total formula, which applies in particular to physical nuclei in ℝ³. -/
theorem coulombMatrix_translate [NormedAddCommGroup E] (Z : ι → ℝ) (R : ι → E) (v : E) :
    coulombMatrix Z (fun i ↦ R i + v) = coulombMatrix Z R :=
  coulombMatrix_isometry Z R (isometry_add_right v)

end Domains.Chemistry.Cheminformatics.CoulombMatrix
