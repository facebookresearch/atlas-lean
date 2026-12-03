/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Linarith

/-!
# The tensor GSVD and its angular distance

A pair of arrays shares its column indices, not necessarily its row indices. Each matricization
has its own pair of thin left frames and one common right factor. The core is computed from the
arrays by a change of coordinates; it is not supplied as part of the factorization data.

Source: P. Sankaranarayanan, T. E. Schomay, K. A. Aiello and O. Alter, PLoS ONE 10 (2015),
article e0121396, Mathematical Method: Tensor GSVD, equations (1)–(6) and Theorem 1,
<https://doi.org/10.1371/journal.pone.0121396>.
-/

@[expose] public section

namespace TensorGSVD

open Matrix
open scoped Kronecker NNReal

noncomputable section

/-- A matrix GSVD in the unit-column convention. The labeling is free: it may be chosen in
order of decreasing ratios. Only the two left factors are required to be isometries. -/
structure MatrixPair {K H J : Type*} [Fintype K] [Fintype H] [Fintype J] [DecidableEq J]
    (A : Matrix K J ℝ) (B : Matrix H J ℝ) where
  left₁ : Matrix K J ℝ
  left₂ : Matrix H J ℝ
  right : (Matrix J J ℝ)ˣ
  σ₁ : J → ℝ
  σ₂ : J → ℝ
  gram₁ : left₁ᵀ * left₁ = 1
  gram₂ : left₂ᵀ * left₂ = 1
  normalized : ∀ j, ∑ i, (right.val i j) ^ 2 = 1
  pos₁ : ∀ j, 0 < σ₁ j
  pos₂ : ∀ j, 0 < σ₂ j
  decomp₁ : A = left₁ * diagonal σ₁ * right.valᵀ
  decomp₂ : B = left₂ * diagonal σ₂ * right.valᵀ

private theorem rank_factor {K J : Type*} [Fintype K] [Fintype J] [DecidableEq J]
    (U : Matrix K J ℝ) (hU : Uᵀ * U = 1) (s : J → ℝ) (hp : ∀ j, 0 < s j)
    (V : (Matrix J J ℝ)ˣ) : (U * diagonal s * V.valᵀ).rank = Fintype.card J := by
  have hd : IsUnit (diagonal s).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (hp i).ne'
  have hv : IsUnit V.valᵀ.det := by
    rw [Matrix.det_transpose]
    exact V.isUnit.map Matrix.detMonoidHom
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hv, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hd]
  refine le_antisymm U.rank_le_card_width ?_
  simpa only [hU, Matrix.rank_one] using Matrix.rank_mul_le_right Uᵀ U

/-- A normalized positive thin GSVD forces both input matrices to have full column rank;
the rank condition is a consequence for witnesses, not an extra field of a witness. -/
theorem MatrixPair.full_rank {K H J : Type*} [Fintype K] [Fintype H] [Fintype J] [DecidableEq J]
    {A : Matrix K J ℝ} {B : Matrix H J ℝ} (g : MatrixPair A B) :
    A.rank = Fintype.card J ∧ B.rank = Fintype.card J :=
  ⟨(congrArg Matrix.rank g.decomp₁).trans (rank_factor _ g.gram₁ _ g.pos₁ _),
    (congrArg Matrix.rank g.decomp₂).trans (rank_factor _ g.gram₂ _ g.pos₂ _)⟩

/-- Center the polar angle of the finite ratio `r` at equal weights. -/
def ratioAngle (r : ℝ) : ℝ := Real.arctan r - Real.pi / 4

/-- Angular distance of signed core entries. A vanishing denominator has no finite ratio. -/
def coreAngle (s t : ℝ) : Option ℝ := if t = 0 then none else some (ratioAngle (s / t))

/-- The open angular interval is sharp for positive, finite ratios. -/
theorem ratioAngle_mem {r : ℝ} (hr : 0 < r) :
    -(Real.pi / 4) < ratioAngle r ∧ ratioAngle r < Real.pi / 4 := by
  unfold ratioAngle
  constructor <;> linarith [Real.arctan_pos.mpr hr, Real.arctan_lt_pi_div_two r]

/-- Equal weights are exactly the zero of the centered angle. -/
theorem ratioAngle_eq_zero_iff (r : ℝ) : ratioAngle r = 0 ↔ r = 1 :=
  sub_eq_zero.trans Real.arctan_eq_pi_div_four

/-- Exchanging two positive weights reverses the sign, not the magnitude. -/
theorem ratioAngle_inv {r : ℝ} (hr : 0 < r) : ratioAngle r⁻¹ = -ratioAngle r := by
  unfold ratioAngle
  rw [Real.arctan_inv_of_pos hr]
  ring

/-- The uncentered angle gives the sine-to-cosine ratio, not a requirement that the two
individual weights are sine and cosine in the unit-column normalization. -/
theorem tan_ratioAngle_add (r : ℝ) : Real.tan (ratioAngle r + Real.pi / 4) = r := by
  simp [ratioAngle]

/-- The upper endpoint is approached as the finite ratio grows without bound. -/
theorem ratioAngle_tendsto_atTop : Filter.Tendsto ratioAngle Filter.atTop (nhds (Real.pi / 4)) := by
  have h : Filter.Tendsto Real.arctan Filter.atTop (nhds (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  unfold ratioAngle
  convert h.sub_const (Real.pi / 4) using 2
  ring

/-- On the closed nonnegative quadrant, extend the angle to either axis but not to the origin.
This boundary convention for weights does not assign an angle to a zero pair of core entries. -/
def weightAngle (s t : ℝ≥0) : Option ℝ :=
  if t = 0 then (if s = 0 then none else some (Real.pi / 4))
  else some (ratioAngle ((s : ℝ) / t))

/-- The two one-zero cases have opposite endpoint angles. -/
theorem weightAngle_axes {s : ℝ≥0} (hs : s ≠ 0) :
    weightAngle s 0 = some (Real.pi / 4) ∧ weightAngle 0 s = some (-(Real.pi / 4)) := by
  simp [weightAngle, hs, ratioAngle]

/-- Contract an unfolded array on the left with the transpose of the thin row-mode frame,
and on the right with a change of coordinates in the matched modes. -/
def contract {K J I : Type*} [Fintype K] [Fintype J] (U : Matrix K J ℝ)
    (D : Matrix K J ℝ) (T : Matrix J I ℝ) : Matrix J I ℝ := Uᵀ * D * T

private theorem contract_eq {K J I : Type*} [Fintype K] [Fintype J] [DecidableEq J]
    {U D : Matrix K J ℝ} {s : J → ℝ} {V : Matrix J J ℝ}
    (hU : Uᵀ * U = 1) (hD : D = U * diagonal s * Vᵀ) (T : Matrix J I ℝ) :
    contract U D T = diagonal s * (Vᵀ * T) := by
  rw [contract, hD, ← Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul,
    Matrix.mul_assoc]

/-- Both contracted rows are multiples of the same row after *any* common right change of
coordinates. This is the row-mode comparison in equation (6), independent of tensor order. -/
theorem MatrixPair.contract_entries {K H J I : Type*} [Fintype K] [Fintype H] [Fintype J]
    [DecidableEq J] {A : Matrix K J ℝ} {B : Matrix H J ℝ} (g : MatrixPair A B)
    (T : Matrix J I ℝ) (a : J) (p : I) :
    contract g.left₁ A T a p = g.σ₁ a * (g.right.valᵀ * T) a p ∧
    contract g.left₂ B T a p = g.σ₂ a * (g.right.valᵀ * T) a p := by
  rw [contract_eq g.gram₁ g.decomp₁, contract_eq g.gram₂ g.decomp₂,
    Matrix.diagonal_mul, Matrix.diagonal_mul]
  exact ⟨rfl, rfl⟩

/-- The common-zero mask, the nonzero entry ratio and the tensor angle (Theorem 1).
At a common zero the angle is absent, rather than the angle of Lean's totalized `0 / 0`. -/
theorem MatrixPair.contract_angles {K H J I : Type*} [Fintype K] [Fintype H] [Fintype J]
    [DecidableEq J] {A : Matrix K J ℝ} {B : Matrix H J ℝ} (g : MatrixPair A B)
    (T : Matrix J I ℝ) (a : J) (p : I) :
    let x := contract g.left₁ A T a p
    let y := contract g.left₂ B T a p
    (x = 0 ↔ y = 0) ∧ (y ≠ 0 → x / y = g.σ₁ a / g.σ₂ a) ∧
      coreAngle x y = if y = 0 then none else some (ratioAngle (g.σ₁ a / g.σ₂ a)) := by
  obtain ⟨h₁, h₂⟩ := g.contract_entries T a p
  dsimp only
  rw [h₁, h₂]
  by_cases hz : (g.right.valᵀ * T) a p = 0
  · simp [hz, coreAngle]
  · simp [hz, (g.pos₁ a).ne', (g.pos₂ a).ne', coreAngle, mul_div_mul_right _ _ hz]

/-- Third-order arrays indexed by one row and two matched coordinates. -/
abbrev Array₃ (K X Y : Type*) := K → X → Y → ℝ

/-- Row-preserving unfolding: `K` rows and `X × Y` columns. -/
def rowMode {K X Y : Type*} (D : Array₃ K X Y) : Matrix K (X × Y) ℝ :=
  Matrix.of fun k p => D k p.1 p.2

/-- First column-mode unfolding: `(K × Y)` rows and `X` columns. -/
def xMode {K X Y : Type*} (D : Array₃ K X Y) : Matrix (K × Y) X ℝ :=
  Matrix.of fun p x => D p.1 x p.2

/-- Second column-mode unfolding: `(K × X)` rows and `Y` columns. -/
def yMode {K X Y : Type*} (D : Array₃ K X Y) : Matrix (K × X) Y ℝ :=
  Matrix.of fun p y => D p.1 p.2 y

/-- Three simultaneous GSVDs, all tied to the entries of the same pair of arrays. -/
structure Pair {K H X Y : Type*} [Fintype K] [Fintype H] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (A : Array₃ K X Y) (B : Array₃ H X Y) where
  row : MatrixPair (rowMode A) (rowMode B)
  x : MatrixPair (xMode A) (xMode B)
  y : MatrixPair (yMode A) (yMode B)

section Coordinates

variable {K H X Y : Type*} [Fintype K] [Fintype H] [Fintype X] [Fintype Y]
variable [DecidableEq X] [DecidableEq Y] {A : Array₃ K X Y} {B : Array₃ H X Y}

/-- Inverse transpose in each matched column mode. The transpose alone is not the inverse
change of coordinates for nonorthogonal columns. -/
def analysisMap (V : (Matrix X X ℝ)ˣ) (W : (Matrix Y Y ℝ)ˣ) : Matrix (X × Y) (X × Y) ℝ :=
  V.invᵀ ⊗ₖ W.invᵀ

/-- The two column coordinate changes cancel against the primal synthesis factors. -/
theorem analysisMap_mul_synthesis (V : (Matrix X X ℝ)ˣ) (W : (Matrix Y Y ℝ)ˣ) :
    analysisMap V W * (V.valᵀ ⊗ₖ W.valᵀ) = 1 := by
  rw [analysisMap, ← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul, ← Matrix.transpose_mul]
  simp

/-- Row unfolding of the first core, computed from the first input tensor. -/
def Pair.core₁ (g : Pair A B) : Matrix (X × Y) (X × Y) ℝ :=
  contract g.row.left₁ (rowMode A) (analysisMap g.x.right g.y.right)

/-- Row unfolding of the second core, computed independently from the second input. -/
def Pair.core₂ (g : Pair A B) : Matrix (X × Y) (X × Y) ℝ :=
  contract g.row.left₂ (rowMode B) (analysisMap g.x.right g.y.right)

/-- Tensor angular distance equals the row-mode angular distance exactly off the common zeros.
The two core entries may both be negative. -/
theorem Pair.core_angles (g : Pair A B) (a : X × Y) (b : X) (c : Y) :
    (g.core₁ a (b, c) = 0 ↔ g.core₂ a (b, c) = 0) ∧
    (g.core₂ a (b, c) ≠ 0 → g.core₁ a (b, c) / g.core₂ a (b, c) = g.row.σ₁ a / g.row.σ₂ a) ∧
    coreAngle (g.core₁ a (b, c)) (g.core₂ a (b, c)) =
      if g.core₂ a (b, c) = 0 then none else some (ratioAngle (g.row.σ₁ a / g.row.σ₂ a)) :=
  g.row.contract_angles _ a (b, c)

/-- On a nonzero coordinate the core ratio is positive and its centered angle lies strictly
between the two exclusive limits, even when the individual core entries are negative. -/
theorem Pair.core_angle_bounds (g : Pair A B) (a : X × Y) (p : X × Y) (h : g.core₂ a p ≠ 0) :
    0 < g.core₁ a p / g.core₂ a p ∧
      |ratioAngle (g.core₁ a p / g.core₂ a p)| < Real.pi / 4 := by
  rw [((g.core_angles a p.1 p.2).2.1 h)]
  have hr := div_pos (g.row.pos₁ a) (g.row.pos₂ a)
  exact ⟨hr, abs_lt.mpr (ratioAngle_mem hr)⟩

private theorem reconstruct_one {U D : Matrix K (X × Y) ℝ} {s : X × Y → ℝ}
    {V : Matrix (X × Y) (X × Y) ℝ} (F : (Matrix X X ℝ)ˣ) (G : (Matrix Y Y ℝ)ˣ)
    (hU : Uᵀ * U = 1) (hD : D = U * diagonal s * Vᵀ) :
    D = U * contract U D (analysisMap F G) * (F.valᵀ ⊗ₖ G.valᵀ) := by
  rw [contract_eq hU hD]
  simpa only [Matrix.mul_assoc, analysisMap_mul_synthesis, Matrix.mul_one] using hD

/-- A row-mode decomposition synthesizes both tensors from the computed cores, using the
primal column factors. No square inverse of the rectangular left frame is needed. -/
theorem Pair.reconstruct (g : Pair A B) :
    rowMode A = g.row.left₁ * g.core₁ * (g.x.right.valᵀ ⊗ₖ g.y.right.valᵀ) ∧
    rowMode B = g.row.left₂ * g.core₂ * (g.x.right.valᵀ ⊗ₖ g.y.right.valᵀ) :=
  ⟨reconstruct_one _ _ g.row.gram₁ g.row.decomp₁, reconstruct_one _ _ g.row.gram₂ g.row.decomp₂⟩

omit [Fintype K] [DecidableEq X] [DecidableEq Y] in
/-- Entrywise, synthesis is a sum of outer products, with independent indices in each mode. -/
theorem synthesis_apply (U : Matrix K (X × Y) ℝ) (R : Matrix (X × Y) (X × Y) ℝ)
    (V : Matrix X X ℝ) (W : Matrix Y Y ℝ) (k : K) (x : X) (y : Y) :
    (U * R * (Vᵀ ⊗ₖ Wᵀ)) k (x, y) =
      ∑ a, ∑ b, ∑ c, U k a * R a (b, c) * (V x b * W y c) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum, Matrix.kronecker_apply,
    Matrix.transpose_apply, mul_assoc]

/-- The within-array significance is the squared core entry divided by total squared core
mass. Its domain excludes a zero denominator. -/
def significance {I J : Type*} [Fintype I] [Fintype J] (R : Matrix I J ℝ)
    (_h : (∑ i, ∑ j, R i j ^ 2) ≠ 0) (a : I) (p : J) : ℝ :=
  R a p ^ 2 / (∑ i, ∑ j, R i j ^ 2)

/-- The shares of nonzero total squared mass sum to one. -/
theorem sum_significance {I J : Type*} [Fintype I] [Fintype J] (R : Matrix I J ℝ)
    (h : (∑ i, ∑ j, R i j ^ 2) ≠ 0) : ∑ a, ∑ p, significance R h a p = 1 := by
  simpa only [significance, div_eq_mul_inv, ← Finset.sum_mul] using div_self h

/-- With just one matched coordinate, the column and row matricizations are the same matrix.
Using the same GSVD in both roles produces the ordinary diagonal core. -/
theorem MatrixPair.orderTwo {K H J : Type*} [Fintype K] [Fintype H] [Fintype J] [DecidableEq J]
    {A : Matrix K J ℝ} {B : Matrix H J ℝ} (g : MatrixPair A B) :
    contract g.left₁ A g.right.invᵀ = diagonal g.σ₁ ∧
    contract g.left₂ B g.right.invᵀ = diagonal g.σ₂ := by
  rw [contract_eq g.gram₁ g.decomp₁, contract_eq g.gram₂ g.decomp₂, ← Matrix.transpose_mul]
  simp

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The tensor with identity row unfolding. Its matched-mode Gramians are not identity in
both modes: one counts `Y`, the other `X`. -/
def identityArray : Array₃ (X × Y) X Y := fun p x y => (1 : Matrix (X × Y) _ ℝ) p (x, y)

omit [Fintype X] [Fintype Y] in
theorem rowMode_identityArray : rowMode (identityArray (X := X) (Y := Y)) = 1 := rfl

/-- The two matched-mode unfoldings of the identity reference have scalar Gramians. -/
theorem identityArray_grams :
    let D := identityArray (X := X) (Y := Y)
    (xMode D)ᵀ * xMode D = (Fintype.card Y : ℝ) • (1 : Matrix X X ℝ) ∧
    (yMode D)ᵀ * yMode D = (Fintype.card X : ℝ) • (1 : Matrix Y Y ℝ) := by
  constructor
  · ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.mul_apply, Fintype.sum_prod_type, xMode, identityArray, Matrix.one_apply,
        Prod.mk.injEq, ite_and]
    · simp [Matrix.mul_apply, Fintype.sum_prod_type, xMode, identityArray, Matrix.one_apply,
        Prod.mk.injEq, h, Ne.symm h, ite_and]
  · ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.mul_apply, Fintype.sum_prod_type, yMode, identityArray, Matrix.one_apply,
        Prod.mk.injEq, ite_and]
    · simp [Matrix.mul_apply, Fintype.sum_prod_type, yMode, identityArray, Matrix.one_apply,
        Prod.mk.injEq, h, Ne.symm h, ite_and]

private theorem gram_factor {K J : Type*} [Fintype K] [Fintype J] [DecidableEq J]
    {D U : Matrix K J ℝ} {V : Matrix J J ℝ} {s : J → ℝ} (hU : Uᵀ * U = 1)
    (hD : D = U * diagonal s * Vᵀ) :
    Dᵀ * D = V * diagonal (fun i => s i ^ 2) * Vᵀ := by
  rw [hD, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal s) (diagonal s), Matrix.diagonal_mul_diagonal, pow_two]

/-- An isotropic reference Gramian forces even the common right basis to be orthonormal.
Unit column norms remove the remaining diagonal scaling. -/
theorem MatrixPair.right_gram_of_scalar {K H J : Type*} [Fintype K] [Fintype H] [Fintype J]
    [DecidableEq J] {A : Matrix K J ℝ} {B : Matrix H J ℝ} (g : MatrixPair A B)
    {c : ℝ} (h : Aᵀ * A = c • (1 : Matrix J J ℝ)) : g.right.valᵀ * g.right.val = 1 := by
  have hd := (gram_factor g.gram₁ g.decomp₁).symm.trans h
  have he := congrArg (fun Z : Matrix J J ℝ => g.right.inv * Z * g.right.val) hd
  simp only [← Matrix.mul_assoc, g.right.inv_val, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul] at he
  rw [Matrix.mul_assoc] at he
  ext i j
  by_cases hij : i = j
  · subst j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← sq] using
      g.normalized i
  · have e := congrFun (congrFun he i) j
    rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero] at e
    exact ((mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 (g.pos₁ i).ne')).trans
      (Matrix.one_apply_ne hij).symm

private theorem singular_frames {K H J : Type*} [Fintype K] [Fintype H] [Fintype J] [DecidableEq J]
    {A : Matrix K J ℝ} {B : Matrix H J ℝ} (g : MatrixPair A B)
    (hV : g.right.valᵀ * g.right.val = 1) :
    (B * Bᵀ) * g.left₂ = g.left₂ * diagonal (fun i => g.σ₂ i ^ 2) ∧
    (Bᵀ * B) * g.right.val = g.right.val * diagonal (fun i => g.σ₂ i ^ 2) := by
  constructor
  · conv_lhs => lhs; rw [show B * Bᵀ = _ from congrArg (fun D : Matrix H J ℝ => D * Dᵀ) g.decomp₂]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose]
    simp only [Matrix.mul_assoc, g.gram₂, Matrix.mul_one, ← Matrix.mul_assoc g.right.valᵀ,
      hV, Matrix.one_mul, Matrix.diagonal_mul_diagonal, pow_two]
  · rw [gram_factor g.gram₂ g.decomp₂, Matrix.mul_assoc _ g.right.valᵀ, hV, Matrix.mul_one]

/-- Relative to the identity row unfolding, the second decomposition is a thin HOSVD, up to
ordering, signs and choices within repeated singular subspaces. Its row frame diagonalizes the
left Gramian; its two orthonormal matched-mode frames diagonalize the right Gramians. Together
with `Pair.reconstruct` this gives the HOSVD of the original tensor, not just of one unfolding. -/
theorem Pair.identity_hosvd {A : Array₃ (X × Y) X Y} {B : Array₃ H X Y}
    (hI : rowMode A = 1) (g : Pair A B) :
    g.x.right.valᵀ * g.x.right.val = 1 ∧ g.y.right.valᵀ * g.y.right.val = 1 ∧
    (rowMode B * (rowMode B)ᵀ) * g.row.left₂ =
      g.row.left₂ * diagonal (fun a => g.row.σ₂ a ^ 2) ∧
    ((xMode B)ᵀ * xMode B) * g.x.right.val = g.x.right.val * diagonal (fun b => g.x.σ₂ b ^ 2) ∧
    ((yMode B)ᵀ * yMode B) * g.y.right.val = g.y.right.val * diagonal (fun c => g.y.σ₂ c ^ 2) := by
  have he : A = identityArray := by
    funext k x y
    exact congrFun (congrFun hI k) (x, y)
  subst A
  obtain ⟨hx, hy⟩ := identityArray_grams (X := X) (Y := Y)
  have hr := g.row.right_gram_of_scalar (c := 1) (by rw [hI]; simp)
  have hX := g.x.right_gram_of_scalar hx
  have hY := g.y.right_gram_of_scalar hy
  exact ⟨hX, hY, (singular_frames g.row hr).1, (singular_frames g.x hX).2,
    (singular_frames g.y hY).2⟩

end Coordinates

section TwoModes

variable {K H J : Type*} [Fintype K] [Fintype H] [Fintype J] [DecidableEq J]
variable {A : Matrix K J ℝ} {B : Matrix H J ℝ}

/-- Adjoin a singleton last mode. The tensor coordinate change is then the matrix GSVD's
coordinate change (using the same basis for its one nontrivial matched mode). -/
theorem MatrixPair.singleton_mode_core (g : MatrixPair A B) (a b : J) :
    let lift (D : Matrix K J ℝ) : Array₃ K J Unit := fun k x _ => D k x
    let frame : Matrix K (J × Unit) ℝ := of fun k i => g.left₁ k i.1
    contract frame (rowMode (lift A)) (analysisMap g.right (1 : (Matrix Unit Unit ℝ)ˣ))
      (a, ()) (b, ()) = diagonal g.σ₁ a b := by
  have h := congrFun (congrFun g.orderTwo.1 a) b
  simpa [contract, analysisMap, Matrix.mul_apply, rowMode, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Function.swap] using h

end TwoModes

section Modes

variable {I : Type*} [Fintype I] [DecidableEq I] {d : I → ℕ}

/-- Matricization preserving matched mode `i`. The row is the original row index together
with all matched indices except `i`. Reassembling a tuple inserts the column index at `i`. -/
def columnMode {K : Type*} (D : Matrix K ((j : I) → Fin (d j)) ℝ) (i : I) :
    Matrix (K × ((j : {j // j ≠ i}) → Fin (d j.1))) (Fin (d i)) ℝ :=
  Matrix.of fun p b => D p.1 ((Equiv.piSplitAt i (fun j => Fin (d j))).symm (b, p.2))

/-- A tensor GSVD for any finite family of matched modes. Its row and column factors come
from matricizations of the original arrays, not from independent abstract matrices. -/
structure MultiPair {K H : Type*} [Fintype K] [Fintype H]
    (A : Matrix K ((j : I) → Fin (d j)) ℝ) (B : Matrix H ((j : I) → Fin (d j)) ℝ) where
  row : MatrixPair A B
  col : ∀ i, MatrixPair (columnMode A i) (columnMode B i)

/-- Product change of basis on a tuple of matched indices. -/
def modeProduct (F : (i : I) → Matrix (Fin (d i)) (Fin (d i)) ℝ) :
    Matrix ((j : I) → Fin (d j)) ((j : I) → Fin (d j)) ℝ :=
  Matrix.of fun a b => ∏ i, F i (a i) (b i)

private theorem modeProduct_mul (F G : (i : I) → Matrix (Fin (d i)) (Fin (d i)) ℝ) :
    modeProduct F * modeProduct G = modeProduct (fun i => F i * G i) := by
  classical
  ext a b
  simp only [modeProduct, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i j => F i (a i) j * G i j (b i)).symm

omit [DecidableEq I] in
private theorem modeProduct_one : modeProduct (fun i => (1 : Matrix (Fin (d i)) _ ℝ)) = 1 := by
  classical
  ext a b
  by_cases h : a = b
  · subst b
    simp [modeProduct]
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := not_forall.mp fun e => h (funext e)
    rw [Matrix.one_apply_ne h, modeProduct, Matrix.of_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

variable {K H : Type*} [Fintype K] [Fintype H]
variable {A : Matrix K ((j : I) → Fin (d j)) ℝ} {B : Matrix H ((j : I) → Fin (d j)) ℝ}

/-- The coordinate change on all matched indices uses the inverse transpose in every mode. -/
def MultiPair.analysis (g : MultiPair A B) := modeProduct fun i => (g.col i).right.invᵀ

/-- Product of the primal synthesis factors, transposed in the row unfolding. -/
def MultiPair.synthesis (g : MultiPair A B) := modeProduct fun i => (g.col i).right.valᵀ

/-- Applying the matched-mode synthesis after analysis cancels in every finite order. -/
theorem MultiPair.analysis_mul_synthesis (g : MultiPair A B) : g.analysis * g.synthesis = 1 := by
  unfold analysis synthesis
  rw [modeProduct_mul]
  simpa [← Matrix.transpose_mul] using (modeProduct_one (d := d))

/-- Reconstruction in arbitrary finite order, with cores computed by contracting the inputs. -/
theorem MultiPair.reconstruct (g : MultiPair A B) :
    A = g.row.left₁ * contract g.row.left₁ A g.analysis * g.synthesis ∧
    B = g.row.left₂ * contract g.row.left₂ B g.analysis * g.synthesis := by
  rw [contract_eq g.row.gram₁ g.row.decomp₁, contract_eq g.row.gram₂ g.row.decomp₂]
  simpa only [Matrix.mul_assoc, g.analysis_mul_synthesis, Matrix.mul_one] using
    And.intro g.row.decomp₁ g.row.decomp₂

/-- The row angle also describes all defined core angles in every finite order. -/
theorem MultiPair.core_angles (g : MultiPair A B) (a p : (j : I) → Fin (d j)) :
    let u := contract g.row.left₁ A g.analysis a p
    let v := contract g.row.left₂ B g.analysis a p
    (u = 0 ↔ v = 0) ∧ (v ≠ 0 → u / v = g.row.σ₁ a / g.row.σ₂ a) ∧
      coreAngle u v = if v = 0 then none else some (ratioAngle (g.row.σ₁ a / g.row.σ₂ a)) :=
  g.row.contract_angles _ a p

end Modes

section OneMatchedMode

/-- Reindex the two left frames separately and their shared column basis together. -/
def pullPair {K H J K' H' J' : Type*} [Fintype K] [Fintype H] [Fintype J] [DecidableEq J]
    [Fintype K'] [Fintype H'] [Fintype J'] [DecidableEq J'] {A : Matrix K J ℝ} {B : Matrix H J ℝ}
    (g : MatrixPair A B) (k : K' ≃ K) (h : H' ≃ H) (e : J' ≃ J) :
    MatrixPair (A.submatrix k e) (B.submatrix h e) where
  left₁ := g.left₁.submatrix k e
  left₂ := g.left₂.submatrix h e
  right := Units.map (Matrix.reindexRingEquiv ℝ e.symm).toMonoidHom g.right
  σ₁ := g.σ₁ ∘ e
  σ₂ := g.σ₂ ∘ e
  gram₁ := by
    change g.left₁ᵀ.submatrix e k * g.left₁.submatrix k e = 1
    rw [Matrix.submatrix_mul_equiv, g.gram₁, Matrix.submatrix_one_equiv]
  gram₂ := by
    change g.left₂ᵀ.submatrix e h * g.left₂.submatrix h e = 1
    rw [Matrix.submatrix_mul_equiv, g.gram₂, Matrix.submatrix_one_equiv]
  normalized j := (e.sum_comp fun i => g.right.val i (e j) ^ 2).trans (g.normalized (e j))
  pos₁ j := g.pos₁ (e j)
  pos₂ j := g.pos₂ (e j)
  decomp₁ := by
    change A.submatrix k e = _ * _ * g.right.valᵀ.submatrix e e
    rw [← Matrix.submatrix_diagonal_equiv, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, ← g.decomp₁]
  decomp₂ := by
    change B.submatrix h e = _ * _ * g.right.valᵀ.submatrix e e
    rw [← Matrix.submatrix_diagonal_equiv, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, ← g.decomp₂]

variable {n : ℕ} {K H : Type*} [Fintype K] [Fintype H]

/-- Regard a matrix as an order-two array in the finite-family representation. -/
def singleMode {L : Type*} (D : Matrix L (Fin n) ℝ) : Matrix L (Unit → Fin n) ℝ :=
  of fun k a => D k (a ())

/-- The rows of the unique column-mode unfolding carry no other matched coordinates. -/
def singleRow (L : Type*) (n : ℕ) :
    (L × ({i : Unit // i ≠ ()} → Fin n)) ≃ L where
  toFun p := p.1
  invFun k := (k, fun j => False.elim (j.2 (Subsingleton.elim _ _)))
  left_inv p := by
    refine Prod.ext ?_ ?_
    · rfl
    funext j
    exact False.elim (j.2 (Subsingleton.elim _ _))
  right_inv _ := rfl

variable {A : Matrix K (Fin n) ℝ} {B : Matrix H (Fin n) ℝ}

/-- Choose compatible factors for a pair of second-order tensors. The sole matched-mode GSVD
and the row GSVD are both transported from the *same* matrix GSVD. An arbitrary `MultiPair`
need not make this choice, in particular in a repeated-ratio block. -/
def MatrixPair.toMultiPair (g : MatrixPair A B) :
    MultiPair (d := fun _ : Unit => n) (singleMode A) (singleMode B) where
  row := pullPair g (Equiv.refl K) (Equiv.refl H) (Equiv.funUnique Unit (Fin n))
  col i := by
    cases i
    exact pullPair g (singleRow K n) (singleRow H n) (Equiv.refl (Fin n))

/-- For compatible one-mode factors the analysis map is the inverse transpose of the
row GSVD's own right factor, after reindexing its one-component tuples. -/
theorem MatrixPair.toMultiPair_analysis (g : MatrixPair A B) :
    g.toMultiPair.analysis = g.toMultiPair.row.right.invᵀ := by
  ext i j
  change (∏ _k : Unit, _) = _
  rw [Fintype.prod_unique]
  rfl

/-- The two computed cores of the compatible order-two tensor decomposition are precisely
the two ordinary diagonal matrices, with the one-component tuples as labels. -/
theorem MatrixPair.toMultiPair_cores (g : MatrixPair A B) :
    let m := g.toMultiPair
    contract m.row.left₁ (singleMode A) m.analysis = diagonal (fun a => g.σ₁ (a ())) ∧
    contract m.row.left₂ (singleMode B) m.analysis = diagonal (fun a => g.σ₂ (a ())) := by
  dsimp only
  rw [g.toMultiPair_analysis]
  exact g.toMultiPair.row.orderTwo

end OneMatchedMode

end

end TensorGSVD
