/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.ZMod.Basic

/-!
# Parallel-line steady states of the anisotropic interaction model

Coordinate lemmas for the stress directions, forces, torus displacement and line
constellation, oddness of the forces, wrapping properties and the steady-state proof.

Source: B. Düring, C. Gottschlich, S. Huckemann, L. M. Kreusser and C.-B. Schönlieb, "An Anisotropic
Interaction Model for Simulating Fingerprints", arXiv:1711.07417 (2017), Section 1 (particle model
and forces), Section 2 (force coefficients, general setting), Section 3.1 (Proposition 3.1),
https://doi.org/10.48550/arXiv.1711.07417.
-/

@[expose] public section

namespace WantedExt.Biology.AnisotropicParallelLinesWanted

/-- Direction of smallest stress of the spatially homogeneous tensor field: `s = (0, 1)`. -/
noncomputable def sVec : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]

/-- Direction of largest stress of the spatially homogeneous tensor field: `l = (1, 0)`. -/
noncomputable def lVec : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]

/-- Action of the spatially homogeneous stress tensor field
`T = χ s ⊗ s + l ⊗ l`, with `s = (0, 1)` and `l = (1, 0)`, on a displacement vector.
Düring, Gottschlich, Huckemann, Kreusser and Schönlieb (arXiv:1711.07417, eq. (1.4)) take
`χ ∈ [0, 1]`; here `χ` is any real number. -/
noncomputable def anisoTensor (χ : ℝ) (d : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (χ * inner ℝ sVec d) • sVec + (inner ℝ lVec d) • lVec

/-- Kücken–Champod interaction force `F(d, T) = fR(‖d‖) d + fA(‖d‖) T d`, the sum of the
repulsion force `FR(d) = fR(‖d‖) d` and the attraction force `FA(d, T) = fA(‖d‖) T d`, where
`T = χ s ⊗ s + l ⊗ l` is the stress tensor of `anisoTensor` with parameter `χ`, `s = (0, 1)`
and `l = (1, 0)`. Düring, Gottschlich, Huckemann, Kreusser and Schönlieb (arXiv:1711.07417,
eq. (1.4)) take `χ ∈ [0, 1]`; here `χ` is any real number. -/
noncomputable def kuckenChampodForce (fR fA : ℝ → ℝ) (χ : ℝ)
    (d : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  fR ‖d‖ • d + fA ‖d‖ • anisoTensor χ d

/-- Directional (bio-inspired) interaction force
`F(d, T) = fs(‖d‖) (s ⬝ d) s + fl(‖d‖) (l ⬝ d) l`, with separate radial coefficients
along `s = (0, 1)` and `l = (1, 0)`. -/
noncomputable def directionalForce (fs fl : ℝ → ℝ)
    (d : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (fs ‖d‖ * inner ℝ sVec d) • sVec + (fl ‖d‖ * inner ℝ lVec d) • lVec

/-- Minimum-image displacement on the unit torus: each coordinate `t` of `d` is wrapped to
`[-1/2, 1/2)` via `t - round t`, so interactions see the periodic displacement of two
particles on `𝕋²` rather than the raw difference of their representatives. -/
noncomputable def torusDisp (d : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    (fun i => (EuclideanSpace.equiv (Fin 2) ℝ) d i -
      (round ((EuclideanSpace.equiv (Fin 2) ℝ) d i) : ℝ))

/-- A configuration `x` of `N` particles on the unit torus is a steady state of the particle
model for the force `F` when the interaction velocity vanishes at every particle, that is
`∑ k ≠ j, F (torusDisp (x j - x k)) = 0` for all `j` (the `1 / N` prefactor is nonzero).
Positions are representatives in `[0, 1)²`, and each pairwise interaction uses the periodic
minimum-image displacement `torusDisp`, as the source's cancellation argument requires. -/
noncomputable def IsSteadyState {N : ℕ}
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ j, ∑ k ∈ Finset.univ.erase j, F (torusDisp (x j - x k)) = 0

/-- The constellation of `n` parallel equidistant vertical lines at spacing `1 / n`, each
carrying `m` uniformly spaced particles: particle `j` sits at
`((j - j % m) / (n * m), (j % m) / m)`, so line `q` holds the particles with
`j / m = q` at second coordinates `r / m` for `r = 0, …, m - 1`. -/
noncomputable def lineConfig (n m : ℕ) : Fin (n * m) → EuclideanSpace ℝ (Fin 2) :=
  fun j => (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![((j.val - j.val % m : ℕ) : ℝ) / ((n * m : ℕ) : ℝ),
      ((j.val % m : ℕ) : ℝ) / (m : ℝ)]

-- Helpers below (private)

/-- Inner product with `sVec` extracts the second coordinate. -/
private theorem inner_sVec_eq (d : EuclideanSpace ℝ (Fin 2)) : inner ℝ sVec d = d 1 := by
  simp [sVec, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]

/-- Inner product with `lVec` extracts the first coordinate. -/
private theorem inner_lVec_eq (d : EuclideanSpace ℝ (Fin 2)) : inner ℝ lVec d = d 0 := by
  simp [lVec, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]

/-- First coordinate of the stress tensor action is the first coordinate. -/
private theorem anisoTensor_coord0 (χ : ℝ) (d : EuclideanSpace ℝ (Fin 2)) :
    anisoTensor χ d 0 = d 0 := by
  simp only [anisoTensor, inner_sVec_eq, inner_lVec_eq]
  simp [sVec, lVec]

/-- Second coordinate of the stress tensor action scales by `χ`. -/
private theorem anisoTensor_coord1 (χ : ℝ) (d : EuclideanSpace ℝ (Fin 2)) :
    anisoTensor χ d 1 = χ * d 1 := by
  simp only [anisoTensor, inner_sVec_eq, inner_lVec_eq]
  simp [sVec, lVec]

/-- First coordinate of the Kücken–Champod force. -/
private theorem kc_coord0 (fR fA : ℝ → ℝ) (χ : ℝ) (d : EuclideanSpace ℝ (Fin 2)) :
    kuckenChampodForce fR fA χ d 0 = fR ‖d‖ * d 0 + fA ‖d‖ * d 0 := by
  simp only [kuckenChampodForce]
  simp [anisoTensor_coord0]

/-- Second coordinate of the Kücken–Champod force. -/
private theorem kc_coord1 (fR fA : ℝ → ℝ) (χ : ℝ) (d : EuclideanSpace ℝ (Fin 2)) :
    kuckenChampodForce fR fA χ d 1 = fR ‖d‖ * d 1 + fA ‖d‖ * (χ * d 1) := by
  simp only [kuckenChampodForce]
  simp [anisoTensor_coord1]

/-- First coordinate of the directional force. -/
private theorem dir_coord0 (fs fl : ℝ → ℝ) (d : EuclideanSpace ℝ (Fin 2)) :
    directionalForce fs fl d 0 = fl ‖d‖ * d 0 := by
  simp only [directionalForce, inner_sVec_eq, inner_lVec_eq]
  simp [sVec, lVec]

/-- Second coordinate of the directional force. -/
private theorem dir_coord1 (fs fl : ℝ → ℝ) (d : EuclideanSpace ℝ (Fin 2)) :
    directionalForce fs fl d 1 = fs ‖d‖ * d 1 := by
  simp only [directionalForce, inner_sVec_eq, inner_lVec_eq]
  simp [sVec, lVec]

/-- First coordinate of the line constellation. -/
private theorem lineConfig_coord0 (n m : ℕ) (j : Fin (n * m)) :
    lineConfig n m j 0 = ((j.val - j.val % m : ℕ) : ℝ) / ((n * m : ℕ) : ℝ) := by
  simp [lineConfig]

/-- Second coordinate of the line constellation. -/
private theorem lineConfig_coord1 (n m : ℕ) (j : Fin (n * m)) :
    lineConfig n m j 1 = ((j.val % m : ℕ) : ℝ) / (m : ℝ) := by
  simp [lineConfig]

/-- Each coordinate is bounded by the norm. -/
private theorem abs_coord_le_norm (d : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |d i| ≤ ‖d‖ := by
  have hsq : d i ^ 2 ≤ ‖d‖ ^ 2 := by
    have h := EuclideanSpace.real_norm_sq_eq d
    have hle : d i ^ 2 ≤ ∑ j, d.ofLp j ^ 2 := by
      apply Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simpa using hle.trans_eq h.symm
  have hnn : (0 : ℝ) ≤ ‖d‖ := norm_nonneg _
  have h2 : |d i| ^ 2 ≤ ‖d‖ ^ 2 := by simpa [sq_abs] using hsq
  have := abs_le_of_sq_le_sq h2 hnn
  simpa [abs_abs] using this

/-- Wrapping is invariant under integer shifts. -/
private theorem wrap_add_int (t : ℝ) (k : ℤ) :
    (t + (k : ℝ)) - ((round (t + (k : ℝ)) : ℤ) : ℝ) = t - ((round t : ℤ) : ℝ) := by
  rw [round_add_intCast, Int.cast_add]
  ring

/-- Negation of a wrapped coordinate away from `-1/2`. -/
private theorem wrap_neg_of_ne (t : ℝ) (h : t - ((round t : ℤ) : ℝ) ≠ -(1 / 2 : ℝ)) :
    (-t) - ((round (-t) : ℤ) : ℝ) = -((t - ((round t : ℤ) : ℝ))) := by
  have hr : round t = ⌊t + 1 / 2⌋ := round_eq t
  have hr2 : round (-t) = ⌊-t + 1 / 2⌋ := round_eq (-t)
  have hle : ((⌊t + 1 / 2⌋ : ℤ) : ℝ) ≤ t + 1 / 2 := Int.floor_le _
  have hlt : t + 1 / 2 < ((⌊t + 1 / 2⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have hne : t + 1 / 2 ≠ ((⌊t + 1 / 2⌋ : ℤ) : ℝ) := by
    intro heq
    apply h
    rw [hr]
    linarith
  have hlt' : ((⌊t + 1 / 2⌋ : ℤ) : ℝ) < t + 1 / 2 := lt_of_le_of_ne' hle hne
  have hfloor : ⌊-t + 1 / 2⌋ = -⌊t + 1 / 2⌋ := by
    rw [Int.floor_eq_iff]
    constructor
    · have : ((-⌊t + 1 / 2⌋ : ℤ) : ℝ) = -((⌊t + 1 / 2⌋ : ℤ) : ℝ) := by simp
      rw [this]
      linarith
    · have : ((-⌊t + 1 / 2⌋ : ℤ) : ℝ) + 1 = -((⌊t + 1 / 2⌋ : ℤ) : ℝ) + 1 := by simp
      rw [this]
      linarith
  rw [hr2, hfloor, hr]
  simp
  ring

/-- Negation fixes the boundary value `-1/2`. -/
private theorem wrap_neg_half (t : ℝ) (h : t - ((round t : ℤ) : ℝ) = -(1 / 2 : ℝ)) :
    (-t) - ((round (-t) : ℤ) : ℝ) = -(1 / 2 : ℝ) := by
  have hr : round t = ⌊t + 1 / 2⌋ := round_eq t
  have heq : t + 1 / 2 = ((round t : ℤ) : ℝ) := by linarith
  have hr2 : round (-t) = ⌊-t + 1 / 2⌋ := round_eq (-t)
  have hval : -t + 1 / 2 = ((-round t + 1 : ℤ) : ℝ) := by
    have : ((-round t + 1 : ℤ) : ℝ) = -((round t : ℤ) : ℝ) + 1 := by simp
    rw [this]
    linarith
  have hfloor : ⌊-t + 1 / 2⌋ = -round t + 1 := by
    rw [hval, Int.floor_intCast]
  rw [hr2, hfloor]
  have : (((-round t + 1 : ℤ)) : ℝ) = -((round t : ℤ) : ℝ) + 1 := by simp
  rw [this]
  linarith

/-- The Kücken–Champod force is odd. -/
private theorem kc_neg (fR fA : ℝ → ℝ) (χ : ℝ) (d : EuclideanSpace ℝ (Fin 2)) :
    kuckenChampodForce fR fA χ (-d) = -kuckenChampodForce fR fA χ d := by
  ext i
  fin_cases i
  · simp [kc_coord0, norm_neg]
    ring
  · simp [kc_coord1, norm_neg]
    ring

/-- The directional force is odd. -/
private theorem dir_neg (fs fl : ℝ → ℝ) (d : EuclideanSpace ℝ (Fin 2)) :
    directionalForce fs fl (-d) = -directionalForce fs fl d := by
  ext i
  fin_cases i
  · simp [dir_coord0, norm_neg]
  · simp [dir_coord1, norm_neg]

/-- A coordinate of `-1/2` forces the norm to reach `1/2`. -/
private theorem half_coord_le_norm (d : EuclideanSpace ℝ (Fin 2)) (i : Fin 2)
    (h : d i = -(1 / 2 : ℝ)) : (1 / 2 : ℝ) ≤ ‖d‖ := by
  have hle := abs_coord_le_norm d i
  rw [h] at hle
  simp at hle
  linarith

/-- Line index of a particle: `j.val / m`. -/
private def lineIdx (m : ℕ) {N : ℕ} (j : Fin N) : ℕ := j.val / m

/-- Position along the line: `j.val % m`. -/
private def posIdx (m : ℕ) {N : ℕ} (j : Fin N) : ℕ := j.val % m

/-- Mirrored line index in `ZMod n` through `j`. -/
private noncomputable def mirrorQ (n m : ℕ) (j k : Fin (n * m)) : ZMod n :=
  2 * ((lineIdx m j : ℕ) : ZMod n) - ((lineIdx m k : ℕ) : ZMod n)

/-- Mirrored position index in `ZMod m` through `j`. -/
private noncomputable def mirrorR (n m : ℕ) (j k : Fin (n * m)) : ZMod m :=
  2 * ((posIdx m j : ℕ) : ZMod m) - ((posIdx m k : ℕ) : ZMod m)

/-- Line index is below `n`. -/
private theorem lineIdx_lt (n m : ℕ) (hm : 1 ≤ m) (k : Fin (n * m)) :
    lineIdx m k < n := by
  have hm0 : 0 < m := by omega
  have hk : k.val < n * m := k.isLt
  have h : k.val / m < n ↔ k.val < n * m := Nat.div_lt_iff_lt_mul hm0
  exact h.mpr hk

/-- Position index is below `m`. -/
private theorem posIdx_lt (m : ℕ) (hm : 1 ≤ m) {N : ℕ} (k : Fin N) :
    posIdx m k < m :=
  Nat.mod_lt _ (by omega)

/-- Reconstruction of the value from line and position indices. -/
private theorem val_eq_line_pos (m : ℕ) {N : ℕ} (k : Fin N) :
    lineIdx m k * m + posIdx m k = k.val := by
  have h := Nat.div_add_mod k.val m
  simp only [lineIdx, posIdx]
  rw [mul_comm]
  exact h

/-- Mirrored value is below `n * m`. -/
private theorem mirror_val_lt (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (j k : Fin (n * m)) : (mirrorQ n m j k).val * m + (mirrorR n m j k).val < n * m := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  have hQ : (mirrorQ n m j k).val < n := ZMod.val_lt _
  have hR : (mirrorR n m j k).val < m := ZMod.val_lt _
  have h1 : (mirrorQ n m j k).val * m + (mirrorR n m j k).val
      < (mirrorQ n m j k).val * m + m := Nat.add_lt_add_left hR _
  have h2 : (mirrorQ n m j k).val * m + m = ((mirrorQ n m j k).val + 1) * m := by ring
  have h3 : (mirrorQ n m j k).val + 1 ≤ n := Nat.succ_le_of_lt hQ
  have h4 : ((mirrorQ n m j k).val + 1) * m ≤ n * m := Nat.mul_le_mul_right _ h3
  omega

/-- The mirror of `k` through `j` as a particle index. -/
private noncomputable def mirrorFin (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (j k : Fin (n * m)) : Fin (n * m) :=
  ⟨(mirrorQ n m j k).val * m + (mirrorR n m j k).val, mirror_val_lt n m hn hm j k⟩

/-- Value of the mirror. -/
private theorem mirrorFin_val (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (j k : Fin (n * m)) :
    (mirrorFin n m hn hm j k).val
      = (mirrorQ n m j k).val * m + (mirrorR n m j k).val := rfl

/-- Line index of the mirror is the mirrored line index. -/
private theorem lineIdx_mirror (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (j k : Fin (n * m)) : lineIdx m (mirrorFin n m hn hm j k) = (mirrorQ n m j k).val := by
  have : NeZero m := ⟨by omega⟩
  have hR : (mirrorR n m j k).val < m := ZMod.val_lt _
  have hm0 : 0 < m := by omega
  simp only [lineIdx, mirrorFin_val]
  have h1 : (mirrorQ n m j k).val * m + (mirrorR n m j k).val
      = (mirrorR n m j k).val + (mirrorQ n m j k).val * m := by ring
  rw [h1, Nat.add_mul_div_right _ _ hm0, Nat.div_eq_of_lt hR, Nat.zero_add]

/-- Position index of the mirror is the mirrored position index. -/
private theorem posIdx_mirror (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (j k : Fin (n * m)) : posIdx m (mirrorFin n m hn hm j k) = (mirrorR n m j k).val := by
  have : NeZero m := ⟨by omega⟩
  have hR : (mirrorR n m j k).val < m := ZMod.val_lt _
  simp only [posIdx, mirrorFin_val]
  have h1 : (mirrorQ n m j k).val * m + (mirrorR n m j k).val
      = (mirrorR n m j k).val + (mirrorQ n m j k).val * m := by ring
  rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hR]

/-- Mirror is an involution on line indices. -/
private theorem mirrorQ_involutive (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (j k : Fin (n * m)) :
    mirrorQ n m j (mirrorFin n m hn hm j k) = ((lineIdx m k : ℕ) : ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  simp only [mirrorQ, lineIdx_mirror]
  rw [ZMod.natCast_zmod_val]
  ring

/-- Mirror is an involution on position indices. -/
private theorem mirrorR_involutive (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (j k : Fin (n * m)) :
    mirrorR n m j (mirrorFin n m hn hm j k) = ((posIdx m k : ℕ) : ZMod m) := by
  have : NeZero m := ⟨by omega⟩
  simp only [mirrorR, posIdx_mirror]
  rw [ZMod.natCast_zmod_val]
  ring

/-- Mirror is an involution. -/
private theorem mirrorFin_involutive (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (j k : Fin (n * m)) :
    mirrorFin n m hn hm j (mirrorFin n m hn hm j k) = k := by
  have hQ : (mirrorQ n m j (mirrorFin n m hn hm j k)).val = lineIdx m k := by
    rw [mirrorQ_involutive n m hn hm j k]
    exact ZMod.val_natCast_of_lt (lineIdx_lt n m hm k)
  have hR : (mirrorR n m j (mirrorFin n m hn hm j k)).val = posIdx m k := by
    rw [mirrorR_involutive n m hn hm j k]
    exact ZMod.val_natCast_of_lt (posIdx_lt m hm k)
  have hval : (mirrorFin n m hn hm j (mirrorFin n m hn hm j k)).val = k.val := by
    simp only [mirrorFin_val, hQ, hR]
    exact val_eq_line_pos m k
  exact Fin.ext hval

/-- Mirror fixes its center. -/
private theorem mirrorFin_fixed (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (j : Fin (n * m)) : mirrorFin n m hn hm j j = j := by
  have hQ : (mirrorQ n m j j).val = lineIdx m j := by
    have h : mirrorQ n m j j = ((lineIdx m j : ℕ) : ZMod n) := by
      simp [mirrorQ]
      ring
    rw [h]
    exact ZMod.val_natCast_of_lt (lineIdx_lt n m hm j)
  have hR : (mirrorR n m j j).val = posIdx m j := by
    have h : mirrorR n m j j = ((posIdx m j : ℕ) : ZMod m) := by
      simp [mirrorR]
      ring
    rw [h]
    exact ZMod.val_natCast_of_lt (posIdx_lt m hm j)
  have hval : (mirrorFin n m hn hm j j).val = j.val := by
    simp only [mirrorFin_val, hQ, hR]
    exact val_eq_line_pos m j
  exact Fin.ext hval

/-- Subtracting the remainder leaves the multiple of the divisor. -/
private theorem sub_mod_eq_mul_div (a b : ℕ) : a - a % b = b * (a / b) := by
  have h := Nat.div_add_mod a b
  have hle : a % b ≤ a := Nat.mod_le a b
  have hsub := Nat.sub_add_cancel hle
  have hadd : a - a % b + a % b = b * (a / b) + a % b := by
    rw [hsub]
    exact h.symm
  exact Nat.add_right_cancel hadd

/-- Simplified first coordinate of the line constellation. -/
private theorem lineConfig_simpl0 (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (j : Fin (n * m)) : lineConfig n m j 0 = ((lineIdx m j : ℕ) : ℝ) / (n : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnm0 : ((n * m : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  rw [lineConfig_coord0]
  have hsub : j.val - j.val % m = m * (j.val / m) := sub_mod_eq_mul_div _ _
  rw [hsub]
  simp only [lineIdx]
  push_cast
  field_simp

/-- Simplified second coordinate of the line constellation. -/
private theorem lineConfig_simpl1 (n m : ℕ) (j : Fin (n * m)) :
    lineConfig n m j 1 = ((posIdx m j : ℕ) : ℝ) / (m : ℝ) := by
  rw [lineConfig_coord1]
  rfl

/-- The mirrored line index satisfies the reflection equation in `ZMod n`. -/
private theorem mirrorQ_cast_eq (n m : ℕ) (hn : 1 ≤ n)
    (j k : Fin (n * m)) :
    (((mirrorQ n m j k).val : ℕ) : ZMod n)
      = 2 * ((lineIdx m j : ℕ) : ZMod n) - ((lineIdx m k : ℕ) : ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  exact ZMod.natCast_zmod_val _

/-- The mirrored position index satisfies the reflection equation in `ZMod m`. -/
private theorem mirrorR_cast_eq (n m : ℕ) (hm : 1 ≤ m)
    (j k : Fin (n * m)) :
    (((mirrorR n m j k).val : ℕ) : ZMod m)
      = 2 * ((posIdx m j : ℕ) : ZMod m) - ((posIdx m k : ℕ) : ZMod m) := by
  have : NeZero m := ⟨by omega⟩
  exact ZMod.natCast_zmod_val _

/-- Divisibility for the line reflection. -/
private theorem mirrorQ_dvd (n m : ℕ) (hn : 1 ≤ n)
    (j k : Fin (n * m)) :
    (n : ℤ) ∣ 2 * ((lineIdx m j : ℕ) : ℤ) - ((lineIdx m k : ℕ) : ℤ)
      - (((mirrorQ n m j k).val : ℕ) : ℤ) := by
  have hQ := mirrorQ_cast_eq n m hn j k
  let a : ℤ := 2 * ((lineIdx m j : ℕ) : ℤ) - ((lineIdx m k : ℕ) : ℤ)
    - (((mirrorQ n m j k).val : ℕ) : ℤ)
  have h0 : (a : ZMod n) = 0 := by
    simp only [a]
    push_cast
    linear_combination -hQ
  have hdvd : (n : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a n).mp h0
  simpa [a] using hdvd

/-- Divisibility for the position reflection. -/
private theorem mirrorR_dvd (n m : ℕ) (hm : 1 ≤ m)
    (j k : Fin (n * m)) :
    (m : ℤ) ∣ 2 * ((posIdx m j : ℕ) : ℤ) - ((posIdx m k : ℕ) : ℤ)
      - (((mirrorR n m j k).val : ℕ) : ℤ) := by
  have hR := mirrorR_cast_eq n m hm j k
  let b : ℤ := 2 * ((posIdx m j : ℕ) : ℤ) - ((posIdx m k : ℕ) : ℤ)
    - (((mirrorR n m j k).val : ℕ) : ℤ)
  have h0 : (b : ZMod m) = 0 := by
    simp only [b]
    push_cast
    linear_combination -hR
  have hdvd : (m : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b m).mp h0
  simpa [b] using hdvd

/-- The mirrored first raw displacement differs from the negated one by an integer. -/
private theorem mirrorQ_shift (n m : ℕ) (hn : 1 ≤ n)
    (j k : Fin (n * m)) :
    ∃ t : ℤ, (((lineIdx m j : ℕ) : ℝ) / (n : ℝ) - (((mirrorQ n m j k).val : ℕ) : ℝ) / (n : ℝ))
      = -(((lineIdx m j : ℕ) : ℝ) / (n : ℝ) - ((lineIdx m k : ℕ) : ℝ) / (n : ℝ)) + (t : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨t, ht⟩ := mirrorQ_dvd n m hn j k
  refine ⟨t, ?_⟩
  have hcast : (2 * ((lineIdx m j : ℕ) : ℝ) - ((lineIdx m k : ℕ) : ℝ)
      - (((mirrorQ n m j k).val : ℕ) : ℝ)) = (n : ℝ) * (t : ℝ) := by
    have h : 2 * ((lineIdx m j : ℕ) : ℤ) - ((lineIdx m k : ℕ) : ℤ)
        - (((mirrorQ n m j k).val : ℕ) : ℤ) = (n : ℤ) * t := ht
    have hc := congrArg (Int.cast : ℤ → ℝ) h
    push_cast at hc
    linarith
  field_simp
  linarith

/-- The mirrored second raw displacement differs from the negated one by an integer. -/
private theorem mirrorR_shift (n m : ℕ) (hm : 1 ≤ m)
    (j k : Fin (n * m)) :
    ∃ t : ℤ, (((posIdx m j : ℕ) : ℝ) / (m : ℝ) - (((mirrorR n m j k).val : ℕ) : ℝ) / (m : ℝ))
      = -(((posIdx m j : ℕ) : ℝ) / (m : ℝ) - ((posIdx m k : ℕ) : ℝ) / (m : ℝ)) + (t : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨t, ht⟩ := mirrorR_dvd n m hm j k
  refine ⟨t, ?_⟩
  have hcast : (2 * ((posIdx m j : ℕ) : ℝ) - ((posIdx m k : ℕ) : ℝ)
      - (((mirrorR n m j k).val : ℕ) : ℝ)) = (m : ℝ) * (t : ℝ) := by
    have h : 2 * ((posIdx m j : ℕ) : ℤ) - ((posIdx m k : ℕ) : ℤ)
        - (((mirrorR n m j k).val : ℕ) : ℤ) = (m : ℤ) * t := ht
    have hc := congrArg (Int.cast : ℤ → ℝ) h
    push_cast at hc
    linarith
  field_simp
  linarith

/-- First raw coordinate difference. -/
private theorem diff_coord0 (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (j k : Fin (n * m)) :
    (lineConfig n m j - lineConfig n m k) 0
      = ((lineIdx m j : ℕ) : ℝ) / (n : ℝ) - ((lineIdx m k : ℕ) : ℝ) / (n : ℝ) := by
  have h0j := lineConfig_simpl0 n m hn hm j
  have h0k := lineConfig_simpl0 n m hn hm k
  calc (lineConfig n m j - lineConfig n m k) 0
      = lineConfig n m j 0 - lineConfig n m k 0 := rfl
    _ = ((lineIdx m j : ℕ) : ℝ) / (n : ℝ) - ((lineIdx m k : ℕ) : ℝ) / (n : ℝ) := by
        rw [h0j, h0k]

/-- Second raw coordinate difference. -/
private theorem diff_coord1 (n m : ℕ) (j k : Fin (n * m)) :
    (lineConfig n m j - lineConfig n m k) 1
      = ((posIdx m j : ℕ) : ℝ) / (m : ℝ) - ((posIdx m k : ℕ) : ℝ) / (m : ℝ) := by
  have h1j := lineConfig_simpl1 n m j
  have h1k := lineConfig_simpl1 n m k
  calc (lineConfig n m j - lineConfig n m k) 1
      = lineConfig n m j 1 - lineConfig n m k 1 := rfl
    _ = ((posIdx m j : ℕ) : ℝ) / (m : ℝ) - ((posIdx m k : ℕ) : ℝ) / (m : ℝ) := by
        rw [h1j, h1k]

/-- First raw coordinate difference to the mirror. -/
private theorem mirror_diff_coord0 (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (j k : Fin (n * m)) :
    (lineConfig n m j - lineConfig n m (mirrorFin n m hn hm j k)) 0
      = ((lineIdx m j : ℕ) : ℝ) / (n : ℝ) - (((mirrorQ n m j k).val : ℕ) : ℝ) / (n : ℝ) := by
  have h0j := lineConfig_simpl0 n m hn hm j
  have h0k := lineConfig_simpl0 n m hn hm (mirrorFin n m hn hm j k)
  rw [lineIdx_mirror n m hn hm j k] at h0k
  calc (lineConfig n m j - lineConfig n m (mirrorFin n m hn hm j k)) 0
      = lineConfig n m j 0 - lineConfig n m (mirrorFin n m hn hm j k) 0 := rfl
    _ = ((lineIdx m j : ℕ) : ℝ) / (n : ℝ) - (((mirrorQ n m j k).val : ℕ) : ℝ) / (n : ℝ) := by
        rw [h0j, h0k]

/-- Second raw coordinate difference to the mirror. -/
private theorem mirror_diff_coord1 (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (j k : Fin (n * m)) :
    (lineConfig n m j - lineConfig n m (mirrorFin n m hn hm j k)) 1
      = ((posIdx m j : ℕ) : ℝ) / (m : ℝ) - (((mirrorR n m j k).val : ℕ) : ℝ) / (m : ℝ) := by
  have h1j := lineConfig_simpl1 n m j
  have h1k := lineConfig_simpl1 n m (mirrorFin n m hn hm j k)
  rw [posIdx_mirror n m hn hm j k] at h1k
  calc (lineConfig n m j - lineConfig n m (mirrorFin n m hn hm j k)) 1
      = lineConfig n m j 1 - lineConfig n m (mirrorFin n m hn hm j k) 1 := rfl
    _ = ((posIdx m j : ℕ) : ℝ) / (m : ℝ) - (((mirrorR n m j k).val : ℕ) : ℝ) / (m : ℝ) := by
        rw [h1j, h1k]

/-- Wrapped first mirror displacement equals the wrapped negated displacement. -/
private theorem mirror_wrap0_eq (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (j k : Fin (n * m)) :
    torusDisp (lineConfig n m j - lineConfig n m (mirrorFin n m hn hm j k)) 0
      = (-((lineConfig n m j - lineConfig n m k) 0))
        - ((round (-((lineConfig n m j - lineConfig n m k) 0)) : ℤ) : ℝ) := by
  have hraw := diff_coord0 n m hn hm j k
  have hraw' := mirror_diff_coord0 n m hn hm j k
  obtain ⟨t, ht⟩ := mirrorQ_shift n m hn j k
  have hwrap : torusDisp (lineConfig n m j - lineConfig n m (mirrorFin n m hn hm j k)) 0
      = ((lineConfig n m j - lineConfig n m (mirrorFin n m hn hm j k)) 0)
        - ((round ((lineConfig n m j - lineConfig n m (mirrorFin n m hn hm j k)) 0) : ℤ) : ℝ) := rfl
  rw [hwrap, hraw']
  have heq : ((lineIdx m j : ℕ) : ℝ) / (n : ℝ) - (((mirrorQ n m j k).val : ℕ) : ℝ) / (n : ℝ)
      = (-(((lineIdx m j : ℕ) : ℝ) / (n : ℝ) - ((lineIdx m k : ℕ) : ℝ) / (n : ℝ))) + (t : ℝ) := ht
  rw [heq, wrap_add_int, ← hraw]

/-- Wrapped second mirror displacement equals the wrapped negated displacement. -/
private theorem mirror_wrap1_eq (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (j k : Fin (n * m)) :
    torusDisp (lineConfig n m j - lineConfig n m (mirrorFin n m hn hm j k)) 1
      = (-((lineConfig n m j - lineConfig n m k) 1))
        - ((round (-((lineConfig n m j - lineConfig n m k) 1)) : ℤ) : ℝ) := by
  have hraw := diff_coord1 n m j k
  have hraw' := mirror_diff_coord1 n m hn hm j k
  obtain ⟨t, ht⟩ := mirrorR_shift n m hm j k
  have hwrap : torusDisp (lineConfig n m j - lineConfig n m (mirrorFin n m hn hm j k)) 1
      = ((lineConfig n m j - lineConfig n m (mirrorFin n m hn hm j k)) 1)
        - ((round ((lineConfig n m j - lineConfig n m (mirrorFin n m hn hm j k)) 1) : ℤ) : ℝ) := rfl
  rw [hwrap, hraw']
  have heq : ((posIdx m j : ℕ) : ℝ) / (m : ℝ) - (((mirrorR n m j k).val : ℕ) : ℝ) / (m : ℝ)
      = (-(((posIdx m j : ℕ) : ℝ) / (m : ℝ) - ((posIdx m k : ℕ) : ℝ) / (m : ℝ))) + (t : ℝ) := ht
  rw [heq, wrap_add_int, ← hraw]

/-- First wrapped displacement vanishes only for equal line indices. -/
private theorem wrap0_zero_eq (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (j k : Fin (n * m))
    (h : torusDisp (lineConfig n m j - lineConfig n m k) 0 = 0) :
    lineIdx m j = lineIdx m k := by
  have hraw := diff_coord0 n m hn hm j k
  have hwrap : torusDisp (lineConfig n m j - lineConfig n m k) 0
      = ((lineConfig n m j - lineConfig n m k) 0)
        - ((round ((lineConfig n m j - lineConfig n m k) 0) : ℤ) : ℝ) := rfl
  rw [hwrap] at h
  have hint : (lineConfig n m j - lineConfig n m k) 0
      = ((round ((lineConfig n m j - lineConfig n m k) 0) : ℤ) : ℝ) := by linarith
  have hQj : ((lineIdx m j : ℕ) : ℝ) < (n : ℝ) :=
    Nat.cast_lt.mpr (lineIdx_lt n m hm j)
  have hQk : ((lineIdx m k : ℕ) : ℝ) < (n : ℝ) :=
    Nat.cast_lt.mpr (lineIdx_lt n m hm k)
  have hQj0 : (0 : ℝ) ≤ ((lineIdx m j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hQk0 : (0 : ℝ) ≤ ((lineIdx m k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbound : |((lineIdx m j : ℕ) : ℝ) / (n : ℝ) - ((lineIdx m k : ℕ) : ℝ) / (n : ℝ)| < 1 := by
    have hsub : ((lineIdx m j : ℕ) : ℝ) / (n : ℝ) - ((lineIdx m k : ℕ) : ℝ) / (n : ℝ)
        = (((lineIdx m j : ℕ) : ℝ) - ((lineIdx m k : ℕ) : ℝ)) / (n : ℝ) := by
      rw [sub_div]
    rw [hsub]
    have habs : |(((lineIdx m j : ℕ) : ℝ) - ((lineIdx m k : ℕ) : ℝ)) / (n : ℝ)|
        = |((lineIdx m j : ℕ) : ℝ) - ((lineIdx m k : ℕ) : ℝ)| / (n : ℝ) := by
      rw [abs_div, abs_of_pos hn0]
    rw [habs]
    have hdiff : |((lineIdx m j : ℕ) : ℝ) - ((lineIdx m k : ℕ) : ℝ)| < (n : ℝ) := by
      rw [abs_lt]
      constructor <;> linarith
    have := (div_lt_one hn0).mpr hdiff
    simpa using this
  have ht0 : round ((lineConfig n m j - lineConfig n m k) 0) = 0 := by
    have habs : |(round ((lineConfig n m j - lineConfig n m k) 0) : ℝ)| < 1 := by
      rw [← hint, hraw]
      exact hbound
    have hlt : (-1 : ℝ) < ((round ((lineConfig n m j - lineConfig n m k) 0) : ℤ) : ℝ)
        ∧ ((round ((lineConfig n m j - lineConfig n m k) 0) : ℤ) : ℝ) < 1 := abs_lt.mp habs
    have h1 : (-1 : ℤ) < round ((lineConfig n m j - lineConfig n m k) 0)
        ∧ round ((lineConfig n m j - lineConfig n m k) 0) < 1 := by
      constructor
      · have := hlt.1
        have hcast : ((-1 : ℤ) : ℝ) = (-1 : ℝ) := by simp
        rw [← hcast] at this
        exact Int.cast_lt.mp this
      · have := hlt.2
        have hcast : ((1 : ℤ) : ℝ) = (1 : ℝ) := by simp
        rw [← hcast] at this
        exact Int.cast_lt.mp this
    omega
  have hraw0 : ((lineIdx m j : ℕ) : ℝ) / (n : ℝ) - ((lineIdx m k : ℕ) : ℝ) / (n : ℝ) = 0 := by
    rw [← hraw, hint, ht0]
    simp
  have hn0' : (n : ℝ) ≠ 0 := ne_of_gt hn0
  have heq : ((lineIdx m j : ℕ) : ℝ) = ((lineIdx m k : ℕ) : ℝ) := by
    have h := sub_eq_zero.mp hraw0
    have h2 : ((lineIdx m j : ℕ) : ℝ) / (n : ℝ) = ((lineIdx m k : ℕ) : ℝ) / (n : ℝ) := h
    field_simp at h2
    linarith
  exact Nat.cast_inj.mp heq

/-- Second wrapped displacement vanishes only for equal position indices. -/
private theorem wrap1_zero_eq (n m : ℕ) (hm : 1 ≤ m)
    (j k : Fin (n * m))
    (h : torusDisp (lineConfig n m j - lineConfig n m k) 1 = 0) :
    posIdx m j = posIdx m k := by
  have hraw := diff_coord1 n m j k
  have hwrap : torusDisp (lineConfig n m j - lineConfig n m k) 1
      = ((lineConfig n m j - lineConfig n m k) 1)
        - ((round ((lineConfig n m j - lineConfig n m k) 1) : ℤ) : ℝ) := rfl
  rw [hwrap] at h
  have hint : (lineConfig n m j - lineConfig n m k) 1
      = ((round ((lineConfig n m j - lineConfig n m k) 1) : ℤ) : ℝ) := by linarith
  have hRj : ((posIdx m j : ℕ) : ℝ) < (m : ℝ) :=
    Nat.cast_lt.mpr (posIdx_lt m hm j)
  have hRk : ((posIdx m k : ℕ) : ℝ) < (m : ℝ) :=
    Nat.cast_lt.mpr (posIdx_lt m hm k)
  have hRj0 : (0 : ℝ) ≤ ((posIdx m j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hRk0 : (0 : ℝ) ≤ ((posIdx m k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbound : |((posIdx m j : ℕ) : ℝ) / (m : ℝ) - ((posIdx m k : ℕ) : ℝ) / (m : ℝ)| < 1 := by
    have hsub : ((posIdx m j : ℕ) : ℝ) / (m : ℝ) - ((posIdx m k : ℕ) : ℝ) / (m : ℝ)
        = (((posIdx m j : ℕ) : ℝ) - ((posIdx m k : ℕ) : ℝ)) / (m : ℝ) := by
      rw [sub_div]
    rw [hsub]
    have habs : |(((posIdx m j : ℕ) : ℝ) - ((posIdx m k : ℕ) : ℝ)) / (m : ℝ)|
        = |((posIdx m j : ℕ) : ℝ) - ((posIdx m k : ℕ) : ℝ)| / (m : ℝ) := by
      rw [abs_div, abs_of_pos hm0]
    rw [habs]
    have hdiff : |((posIdx m j : ℕ) : ℝ) - ((posIdx m k : ℕ) : ℝ)| < (m : ℝ) := by
      rw [abs_lt]
      constructor <;> linarith
    have := (div_lt_one hm0).mpr hdiff
    simpa using this
  have ht0 : round ((lineConfig n m j - lineConfig n m k) 1) = 0 := by
    have habs : |(round ((lineConfig n m j - lineConfig n m k) 1) : ℝ)| < 1 := by
      rw [← hint, hraw]
      exact hbound
    have hlt : (-1 : ℝ) < ((round ((lineConfig n m j - lineConfig n m k) 1) : ℤ) : ℝ)
        ∧ ((round ((lineConfig n m j - lineConfig n m k) 1) : ℤ) : ℝ) < 1 := abs_lt.mp habs
    have h1 : (-1 : ℤ) < round ((lineConfig n m j - lineConfig n m k) 1)
        ∧ round ((lineConfig n m j - lineConfig n m k) 1) < 1 := by
      constructor
      · have := hlt.1
        have hcast : ((-1 : ℤ) : ℝ) = (-1 : ℝ) := by simp
        rw [← hcast] at this
        exact Int.cast_lt.mp this
      · have := hlt.2
        have hcast : ((1 : ℤ) : ℝ) = (1 : ℝ) := by simp
        rw [← hcast] at this
        exact Int.cast_lt.mp this
    omega
  have hraw0 : ((posIdx m j : ℕ) : ℝ) / (m : ℝ) - ((posIdx m k : ℕ) : ℝ) / (m : ℝ) = 0 := by
    rw [← hraw, hint, ht0]
    simp
  have hm0' : (m : ℝ) ≠ 0 := ne_of_gt hm0
  have heq : ((posIdx m j : ℕ) : ℝ) = ((posIdx m k : ℕ) : ℝ) := by
    have h := sub_eq_zero.mp hraw0
    have h2 : ((posIdx m j : ℕ) : ℝ) / (m : ℝ) = ((posIdx m k : ℕ) : ℝ) / (m : ℝ) := h
    field_simp at h2
    linarith
  exact Nat.cast_inj.mp heq

/-- For `1 ≤ n` and `1 ≤ m`, an odd force that vanishes whenever `1 / 2 ≤ ‖d‖` has
`lineConfig n m` as a steady state. -/
private theorem steady_of_odd_range (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h_odd : ∀ d, F (-d) = -F d)
    (h_range : ∀ d, (1 / 2 : ℝ) ≤ ‖d‖ → F d = 0) :
    IsSteadyState F (lineConfig n m) := by
  intro j
  let s := Finset.univ.erase j
  let f : Fin (n * m) → EuclideanSpace ℝ (Fin 2) :=
    fun k => F (torusDisp (lineConfig n m j - lineConfig n m k))
  have h_pair : ∀ k (_ : k ∈ s), f k + f (mirrorFin n m hn hm j k) = 0 := by
    intro k _
    simp only [f]
    set d := torusDisp (lineConfig n m j - lineConfig n m k) with hd
    set d' := torusDisp (lineConfig n m j - lineConfig n m (mirrorFin n m hn hm j k)) with hd'
    have hw0 := mirror_wrap0_eq n m hn hm j k
    have hw1 := mirror_wrap1_eq n m hn hm j k
    by_cases h0 : d 0 = -(1 / 2 : ℝ)
    · have hFd : F d = 0 := h_range d (half_coord_le_norm d 0 h0)
      have hd'0 : d' 0 = -(1 / 2 : ℝ) := by
        rw [hd', hw0]
        have hraw0 : (lineConfig n m j - lineConfig n m k) 0
            - ((round ((lineConfig n m j - lineConfig n m k) 0) : ℤ) : ℝ) = -(1 / 2 : ℝ) := h0
        exact wrap_neg_half _ hraw0
      have hFd' : F d' = 0 := h_range d' (half_coord_le_norm d' 0 hd'0)
      rw [hFd, hFd']
      simp
    · by_cases h1 : d 1 = -(1 / 2 : ℝ)
      · have hFd : F d = 0 := h_range d (half_coord_le_norm d 1 h1)
        have hd'1 : d' 1 = -(1 / 2 : ℝ) := by
          rw [hd', hw1]
          have hraw1 : (lineConfig n m j - lineConfig n m k) 1
              - ((round ((lineConfig n m j - lineConfig n m k) 1) : ℤ) : ℝ) = -(1 / 2 : ℝ) := h1
          exact wrap_neg_half _ hraw1
        have hFd' : F d' = 0 := h_range d' (half_coord_le_norm d' 1 hd'1)
        rw [hFd, hFd']
        simp
      · have hneg : d' = -d := by
          ext i
          fin_cases i
          · simp only [Fin.mk_zero]
            have hne : (lineConfig n m j - lineConfig n m k) 0
                - ((round ((lineConfig n m j - lineConfig n m k) 0) : ℤ) : ℝ) ≠ -(1 / 2 : ℝ) := h0
            have h := wrap_neg_of_ne _ hne
            rw [hd', hw0]
            have hd0 : d 0 = (lineConfig n m j - lineConfig n m k) 0
                - ((round ((lineConfig n m j - lineConfig n m k) 0) : ℤ) : ℝ) := rfl
            rw [h, ← hd0]
            rfl
          · simp only [Fin.mk_one]
            have hne : (lineConfig n m j - lineConfig n m k) 1
                - ((round ((lineConfig n m j - lineConfig n m k) 1) : ℤ) : ℝ) ≠ -(1 / 2 : ℝ) := h1
            have h := wrap_neg_of_ne _ hne
            rw [hd', hw1]
            have hd1 : d 1 = (lineConfig n m j - lineConfig n m k) 1
                - ((round ((lineConfig n m j - lineConfig n m k) 1) : ℤ) : ℝ) := rfl
            rw [h, ← hd1]
            rfl
        rw [hneg, h_odd]
        simp
  have h_ne : ∀ k (hk : k ∈ s), f k ≠ 0 → mirrorFin n m hn hm j k ≠ k := by
    intro k hk hFk hmk
    simp only [f] at hFk
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hdeq : torusDisp (lineConfig n m j - lineConfig n m (mirrorFin n m hn hm j k))
        = torusDisp (lineConfig n m j - lineConfig n m k) := by
      rw [hmk]
    have hw0 := mirror_wrap0_eq n m hn hm j k
    have hw1 := mirror_wrap1_eq n m hn hm j k
    have h0_or : torusDisp (lineConfig n m j - lineConfig n m k) 0 = -(1 / 2 : ℝ)
        ∨ torusDisp (lineConfig n m j - lineConfig n m k) 0 = 0 := by
      by_cases h0 : torusDisp (lineConfig n m j - lineConfig n m k) 0 = -(1 / 2 : ℝ)
      · exact Or.inl h0
      · have hne : (lineConfig n m j - lineConfig n m k) 0
            - ((round ((lineConfig n m j - lineConfig n m k) 0) : ℤ) : ℝ) ≠ -(1 / 2 : ℝ) := h0
        have hneg := wrap_neg_of_ne _ hne
        have hwrap : torusDisp (lineConfig n m j - lineConfig n m (mirrorFin n m hn hm j k)) 0
            = -torusDisp (lineConfig n m j - lineConfig n m k) 0 := by
          rw [hw0]
          have hd0 : torusDisp (lineConfig n m j - lineConfig n m k) 0
              = (lineConfig n m j - lineConfig n m k) 0
              - ((round ((lineConfig n m j - lineConfig n m k) 0) : ℤ) : ℝ) := rfl
          rw [hneg, ← hd0]
        rw [hdeq] at hwrap
        have : torusDisp (lineConfig n m j - lineConfig n m k) 0
            = -torusDisp (lineConfig n m j - lineConfig n m k) 0 := hwrap
        have hzero : torusDisp (lineConfig n m j - lineConfig n m k) 0 = 0 := by linarith
        exact Or.inr hzero
    have h1_or : torusDisp (lineConfig n m j - lineConfig n m k) 1 = -(1 / 2 : ℝ)
        ∨ torusDisp (lineConfig n m j - lineConfig n m k) 1 = 0 := by
      by_cases h1 : torusDisp (lineConfig n m j - lineConfig n m k) 1 = -(1 / 2 : ℝ)
      · exact Or.inl h1
      · have hne : (lineConfig n m j - lineConfig n m k) 1
            - ((round ((lineConfig n m j - lineConfig n m k) 1) : ℤ) : ℝ) ≠ -(1 / 2 : ℝ) := h1
        have hneg := wrap_neg_of_ne _ hne
        have hwrap : torusDisp (lineConfig n m j - lineConfig n m (mirrorFin n m hn hm j k)) 1
            = -torusDisp (lineConfig n m j - lineConfig n m k) 1 := by
          rw [hw1]
          have hd1 : torusDisp (lineConfig n m j - lineConfig n m k) 1
              = (lineConfig n m j - lineConfig n m k) 1
              - ((round ((lineConfig n m j - lineConfig n m k) 1) : ℤ) : ℝ) := rfl
          rw [hneg, ← hd1]
        rw [hdeq] at hwrap
        have : torusDisp (lineConfig n m j - lineConfig n m k) 1
            = -torusDisp (lineConfig n m j - lineConfig n m k) 1 := hwrap
        have hzero : torusDisp (lineConfig n m j - lineConfig n m k) 1 = 0 := by linarith
        exact Or.inr hzero
    rcases h0_or with h0half | h0zero
    · exact hFk (h_range _ (half_coord_le_norm _ 0 h0half))
    · rcases h1_or with h1half | h1zero
      · exact hFk (h_range _ (half_coord_le_norm _ 1 h1half))
      · have hQ := wrap0_zero_eq n m hn hm j k h0zero
        have hR := wrap1_zero_eq n m hm j k h1zero
        have hval : k.val = j.val := by
          have hk_eq := val_eq_line_pos m k
          have hj_eq := val_eq_line_pos m j
          rw [← hk_eq, ← hQ, ← hR, hj_eq]
        exact hkj (Fin.ext hval)
  have g_mem : ∀ k (hk : k ∈ s), mirrorFin n m hn hm j k ∈ s := by
    intro k hk
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    simp only [s]
    rw [Finset.mem_erase]
    constructor
    · intro hmj
      have hkk : mirrorFin n m hn hm j (mirrorFin n m hn hm j k) = k :=
        mirrorFin_involutive n m hn hm j k
      rw [hmj] at hkk
      have hfix : mirrorFin n m hn hm j j = j := mirrorFin_fixed n m hn hm j
      rw [hfix] at hkk
      exact hkj hkk.symm
    · exact Finset.mem_univ _
  have h_inv : ∀ k (hk : k ∈ s),
      mirrorFin n m hn hm j (mirrorFin n m hn hm j k) = k := fun k _ =>
    mirrorFin_involutive n m hn hm j k
  have hsum := Finset.sum_involution (fun k _ => mirrorFin n m hn hm j k)
    h_pair h_ne g_mem h_inv
  simpa [s, f, IsSteadyState] using hsum

/-- **Parallel-line steady states of the anisotropic interaction model
(Düring–Gottschlich–Huckemann–Kreusser–Schönlieb, arXiv:1711.07417, Section 3.1,
Proposition 3.1).**
On the unit torus with the spatially homogeneous stress tensor field given by `s = (0, 1)`
and `l = (1, 0)`, let `n ≥ 1` (so the line spacing `d = 1 / n` lies in `(0, 1]`) and let the
number of particles be `N = n * m` with `m ≥ 1` (so `N / n = m ∈ ℕ`). Then the `n` parallel
equidistant vertical lines at spacing `d`, each carrying `m = N / n` uniformly spaced
particles (`lineConfig`), form a steady state of the particle model for either force family:
the Kücken–Champod force (`kuckenChampodForce`, with `χ ∈ [0, 1]`) and the directional
bio-inspired force (`directionalForce`). Pairwise interactions use the periodic minimum-image
displacement `torusDisp`, as the source's proof (periodic boundary conditions) requires. The
finite-range hypotheses `hKC` and `hDir` are the source's standing finite-range assumption
(2.8) of Section 2.3 (both forces vanish for `‖d‖ ≥ 1 / 2`), which Proposition 3.1 inherits and
its proof uses together with the oddness of the forces.

Source: B. Düring, C. Gottschlich, S. Huckemann, L. M. Kreusser and C.-B. Schönlieb, "An Anisotropic
Interaction Model for Simulating Fingerprints", arXiv:1711.07417 (2017), Section 1 (particle model
and forces), Section 2 (force coefficients, general setting), Section 3.1 (Proposition 3.1),
https://doi.org/10.48550/arXiv.1711.07417. -/
public theorem parallelLines_steadyState (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (fR fA fs fl : ℝ → ℝ) (χ : ℝ) (hχ₀ : 0 ≤ χ) (hχ₁ : χ ≤ 1)
    (hKC : ∀ d : EuclideanSpace ℝ (Fin 2), 1 / 2 ≤ ‖d‖ →
      kuckenChampodForce fR fA χ d = 0)
    (hDir : ∀ d : EuclideanSpace ℝ (Fin 2), 1 / 2 ≤ ‖d‖ →
      directionalForce fs fl d = 0) :
    IsSteadyState (kuckenChampodForce fR fA χ) (lineConfig n m) ∧
    IsSteadyState (directionalForce fs fl) (lineConfig n m)
    := by
  have _ : 0 ≤ χ := hχ₀
  have _ : χ ≤ 1 := hχ₁
  constructor
  · exact steady_of_odd_range n m hn hm _ (kc_neg fR fA χ) hKC
  · exact steady_of_odd_range n m hn hm _ (dir_neg fs fl) hDir

end WantedExt.Biology.AnisotropicParallelLinesWanted
