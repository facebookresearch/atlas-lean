/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Basis.Submodule
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import MathlibExt.Combinatorics.Coding.GolayCode

/-!
# The Leech lattice

The Leech lattice `Λ₂₄` is an even unimodular lattice in `ℝ²⁴` with no vectors of squared norm
`2`. Following Conway and Sloane (*Sphere Packings, Lattices and Groups*, Ch. 4, §11), a vector
`x / √8` with `x ∈ ℤ²⁴` lies in `Λ₂₄` when, for some integer `m`,

* every coordinate `xᵢ` is congruent to `m` modulo `2`;
* the coordinates `i` with `(xᵢ - m) / 2` odd form the support of a word of the extended binary
  Golay code `𝒢₂₄` (equivalently, for each residue class modulo `4`, the coordinates of `x` in
  that class form the support of a Golay codeword);
* `∑ᵢ xᵢ ≡ 4m (mod 8)`.

`leechIntegral` is this set of integer vectors `x`, a `ℤ`-submodule of `ℤ²⁴`, and `leechLattice`
is its image under `x ↦ x / √8` in `EuclideanSpace ℝ (Fin 24)`. The Golay code is
`MathlibExt.Combinatorics.Coding.GolayCode.golayCode`; any two extended binary Golay codes differ
by a permutation of coordinates, so the lattice is determined up to isometry.

## Main results

* `sixteen_dvd_sum_sq`, `thirtyTwo_le_sum_sq`: squared norms of integer vectors of `leechIntegral`
  are divisible by `16`, and those of nonzero ones are at least `32`.
* `span_basisMatrix`: the rows of the upper triangular integer matrix `basisMatrix`, whose
  determinant is `2³⁶` (`det_basisMatrix`), form a `ℤ`-basis of `leechIntegral`.
* `even_norm_sq`, `four_le_norm_sq`: `Λ₂₄` is even and has no roots.
* `leechBasis`, `covolume_leechLattice`: an explicit `ℤ`-basis of `Λ₂₄`, and `Λ₂₄` has
  covolume `1`.

## References

* J. Leech, *Notes on sphere packings*, Canad. J. Math. 19 (1967), 251–267.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer,
  1999, Ch. 4, §11.
-/

@[expose] public section

noncomputable section

open Module MeasureTheory
open scoped Matrix

namespace MathlibExt.Geometry.SpherePacking.Leech

open MathlibExt.Combinatorics.Coding.GolayCode

/-! ### The integer lattice `√8 Λ₂₄` -/

/-- **Golay part of an integer vector.** For an integer `m` and `x ∈ ℤ²⁴`, the word of `𝔽₂²⁴`
whose coordinate `i` is `(xᵢ - m) / 2` reduced modulo `2` (integer division, exact when
`xᵢ ≡ m (mod 2)`). -/
def golayPart (m : ℤ) (x : Fin 24 → ℤ) : Fin 24 → ZMod 2 :=
  fun i => (((x i - m) / 2 : ℤ) : ZMod 2)

/-- **Conway–Sloane conditions for the Leech lattice.** An integer vector `x ∈ ℤ²⁴` satisfies the
conditions with parity `m ∈ ℤ` when every `xᵢ ≡ m (mod 2)`, the word `((xᵢ - m) / 2 mod 2)ᵢ` lies
in the extended binary Golay code `golayCode`, and `∑ᵢ xᵢ ≡ 4m (mod 8)`. Source: Conway–Sloane,
*Sphere Packings, Lattices and Groups*, Ch. 4, §11, with the cyclic Golay code `golayCode` in
place of the code in Conway–Sloane's MOG coordinates. -/
def IsLeechVector (m : ℤ) (x : Fin 24 → ℤ) : Prop :=
  (∀ i, 2 ∣ x i - m) ∧ golayPart m x ∈ golayCode ∧ 8 ∣ ∑ i, x i - 4 * m

/-- The Golay part is additive: if `xᵢ ≡ m` and `yᵢ ≡ m' (mod 2)` for all `i`, then the Golay
part of `x + y` with parity `m + m'` is the sum of the Golay parts. -/
lemma golayPart_add {m m' : ℤ} {x y : Fin 24 → ℤ} (hx : ∀ i, 2 ∣ x i - m)
    (hy : ∀ i, 2 ∣ y i - m') : golayPart (m + m') (x + y) = golayPart m x + golayPart m' y := by
  funext i
  have h₁ := hx i
  have h₂ := hy i
  simp only [golayPart, Pi.add_apply]
  rw [show (x i + y i - (m + m')) / 2 = (x i - m) / 2 + (y i - m') / 2 by omega, Int.cast_add]

/-- The Golay part commutes with integer scaling: if `xᵢ ≡ m (mod 2)` for all `i`, then the
Golay part of `n • x` with parity `n * m` is `n` (reduced modulo `2`) times that of `x`. -/
lemma golayPart_smul {m : ℤ} {x : Fin 24 → ℤ} (n : ℤ) (hx : ∀ i, 2 ∣ x i - m) :
    golayPart (n * m) (n • x) = (n : ZMod 2) • golayPart m x := by
  funext i
  obtain ⟨t, ht⟩ := hx i
  have e₁ : (n * x i - n * m) / 2 = n * t := by
    rw [show n * x i - n * m = 2 * (n * t) by rw [← mul_sub, ht]; ring]
    simp
  have e₂ : (x i - m) / 2 = t := by rw [ht]; simp
  simp only [golayPart, Pi.smul_apply, smul_eq_mul, e₁, e₂, Int.cast_mul]

/-- Only the parity of `m` matters: the Conway–Sloane conditions with parity `m` imply them with
parity `m + 2k`, because the all-ones word lies in the Golay code. -/
lemma IsLeechVector.add_two_mul {m : ℤ} {x : Fin 24 → ℤ} (h : IsLeechVector m x) (k : ℤ) :
    IsLeechVector (m + 2 * k) x := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨fun i => by have := h₁ i; omega, ?_, by omega⟩
  have e : golayPart (m + 2 * k) x = golayPart m x - (k : ZMod 2) • (1 : Fin 24 → ZMod 2) := by
    funext i
    have := h₁ i
    simp only [golayPart, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    rw [show (x i - (m + 2 * k)) / 2 = (x i - m) / 2 - k by omega, Int.cast_sub]
  rw [e]
  exact sub_mem h₂ (Submodule.smul_mem _ _ one_mem_golayCode)

/-- **The Leech lattice in integer coordinates.** The `ℤ`-submodule of `ℤ²⁴` of vectors `x` that
satisfy the Conway–Sloane conditions (`IsLeechVector`) for some parity `m ∈ ℤ`; it is
`√8 Λ₂₄`. Source: Conway–Sloane, *Sphere Packings, Lattices and Groups*, Ch. 4, §11. -/
def leechIntegral : Submodule ℤ (Fin 24 → ℤ) where
  carrier := {x | ∃ m, IsLeechVector m x}
  add_mem' := by
    rintro x y ⟨m, hx₁, hx₂, hx₃⟩ ⟨m', hy₁, hy₂, hy₃⟩
    refine ⟨m + m', fun i => ?_, ?_, ?_⟩
    · have := hx₁ i
      have := hy₁ i
      simp only [Pi.add_apply]
      omega
    · rw [golayPart_add hx₁ hy₁]
      exact add_mem hx₂ hy₂
    · simp only [Pi.add_apply, Finset.sum_add_distrib]
      omega
  zero_mem' := by
    refine ⟨0, fun i => by simp, ?_, by simp⟩
    convert golayCode.zero_mem
    funext i
    simp [golayPart]
  smul_mem' := by
    rintro n x ⟨m, hx₁, hx₂, hx₃⟩
    refine ⟨n * m, fun i => ?_, ?_, ?_⟩
    · obtain ⟨t, ht⟩ := hx₁ i
      exact ⟨n * t, by simp only [Pi.smul_apply, smul_eq_mul]; rw [← mul_sub, ht]; ring⟩
    · rw [golayPart_smul n hx₁]
      exact Submodule.smul_mem _ _ hx₂
    · obtain ⟨t, ht⟩ := hx₃
      refine ⟨n * t, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [show n * ∑ i, x i - 4 * (n * m) = n * (∑ i, x i - 4 * m) by ring, ht]
      ring

/-- Membership in `leechIntegral` is the Conway–Sloane conditions for some parity. -/
lemma mem_leechIntegral {x : Fin 24 → ℤ} : x ∈ leechIntegral ↔ ∃ m, IsLeechVector m x :=
  Iff.rfl

/-- Every vector of `leechIntegral` satisfies the conditions with parity `0` or with parity `1`. -/
lemma isLeechVector_zero_or_one {x : Fin 24 → ℤ} (hx : x ∈ leechIntegral) :
    IsLeechVector 0 x ∨ IsLeechVector 1 x := by
  obtain ⟨m, hm⟩ := hx
  have h := hm.add_two_mul (-(m / 2))
  rcases (show m + 2 * -(m / 2) = 0 ∨ m + 2 * -(m / 2) = 1 by omega) with e | e
  · exact Or.inl (e ▸ h)
  · exact Or.inr (e ▸ h)

private lemma four_dvd_sq_sub (u : ℤ) :
    4 ∣ u ^ 2 - (if ((u : ℤ) : ZMod 2) ≠ 0 then 1 else 0) := by
  rcases Int.even_or_odd' u with ⟨s, rfl | rfl⟩
  · have : ((2 * s : ℤ) : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨s, by push_cast; ring⟩
    simp only [ne_eq, this, not_true_eq_false, ↓reduceIte, sub_zero]
    exact ⟨s ^ 2, by ring⟩
  · have : ((2 * s + 1 : ℤ) : ZMod 2) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      omega
    simp only [ne_eq, this, not_false_eq_true, ↓reduceIte]
    exact ⟨s ^ 2 + s, by ring⟩

/-- **`√8 Λ₂₄` is doubly even after scaling.** The squared Euclidean norm `∑ᵢ xᵢ²` of every
vector `x` of `leechIntegral` is divisible by `16`. -/
theorem sixteen_dvd_sum_sq {x : Fin 24 → ℤ} (hx : x ∈ leechIntegral) : 16 ∣ ∑ i, x i ^ 2 := by
  obtain ⟨m, h₁, h₂, h₃⟩ := hx
  choose u hu using h₁
  have hx' (i : Fin 24) : x i = m + 2 * u i := by linarith [hu i]
  have hg : golayPart m x = fun i => ((u i : ℤ) : ZMod 2) := by
    funext i
    simp only [golayPart]
    rw [hu i]
    simp
  have hQ : 4 ∣ ∑ i, u i ^ 2 := by
    have hw := four_dvd_hammingNorm h₂
    rw [hg] at hw
    have hind : ((hammingNorm fun i => ((u i : ℤ) : ZMod 2) : ℕ) : ℤ) =
        ∑ i, (if ((u i : ℤ) : ZMod 2) ≠ 0 then (1 : ℤ) else 0) := by
      simp only [hammingNorm, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
    have hd : 4 ∣ ∑ i, (u i ^ 2 - (if ((u i : ℤ) : ZMod 2) ≠ 0 then (1 : ℤ) else 0)) :=
      Finset.dvd_sum fun i _ => four_dvd_sq_sub (u i)
    rw [Finset.sum_sub_distrib, ← hind] at hd
    have hw' : (4 : ℤ) ∣ ((hammingNorm fun i => ((u i : ℤ) : ZMod 2) : ℕ) : ℤ) := by
      exact_mod_cast hw
    simpa using dvd_add hd hw'
  have hsum : ∑ i, x i = 24 * m + 2 * ∑ i, u i := by
    simp only [hx', Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    ring
  have hsq : ∑ i, x i ^ 2 = 24 * m ^ 2 + 4 * m * ∑ i, u i + 4 * ∑ i, u i ^ 2 := by
    have e (i : Fin 24) : x i ^ 2 = m ^ 2 + 4 * m * u i + 4 * u i ^ 2 := by rw [hx']; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    ring
  obtain ⟨a, ha⟩ : (8 : ℤ) ∣ 20 * m + 2 * ∑ i, u i := by
    have e : ∑ i, x i - 4 * m = 20 * m + 2 * ∑ i, u i := by rw [hsum]; ring
    rw [← e]
    exact h₃
  obtain ⟨b, hb⟩ := hQ
  exact ⟨a * m - m ^ 2 + b, by linear_combination hsq + 2 * m * ha + 4 * hb⟩

/-- **No short vectors in `√8 Λ₂₄`.** Every nonzero vector `x` of `leechIntegral` has squared
Euclidean norm `∑ᵢ xᵢ² ≥ 32`. -/
theorem thirtyTwo_le_sum_sq {x : Fin 24 → ℤ} (hx : x ∈ leechIntegral) (hx0 : x ≠ 0) :
    32 ≤ ∑ i, x i ^ 2 := by
  have h16 := sixteen_dvd_sum_sq hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx0
  have hj' : x j ≠ 0 := hj
  have hpos : 0 < ∑ i, x i ^ 2 := by
    have hj2 : 0 < x j ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj'))
    exact hj2.trans_le (Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j))
  rcases isLeechVector_zero_or_one hx with ⟨h₁, h₂, h₃⟩ | ⟨h₁, _, _⟩
  · by_cases hc : golayPart 0 x = 0
    · -- every coordinate is divisible by `4`
      have h4 (i : Fin 24) : 4 ∣ x i := by
        have h := congr_fun hc i
        simp only [golayPart, Pi.zero_apply, sub_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
        have := h₁ i
        omega
      have h32 : 32 ∣ ∑ i, x i ^ 2 := by
        have hterm : ∀ i, (32 : ℤ) ∣ x i ^ 2 - 4 * x i := by
          intro i
          obtain ⟨z, hz⟩ := h4 i
          rw [hz]
          rcases Int.even_or_odd' z with ⟨k, rfl | rfl⟩
          · exact ⟨2 * k ^ 2 - k, by ring⟩
          · exact ⟨2 * k ^ 2 + k, by ring⟩
        have hs := Finset.dvd_sum fun i (_ : i ∈ Finset.univ) => hterm i
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
        omega
      omega
    · have hw := eight_le_hammingNorm h₂ hc
      have hle (i : Fin 24) (hi : i ∈ Finset.univ.filter fun i => golayPart 0 x i ≠ 0) :
          4 ≤ x i ^ 2 := by
        have hci := (Finset.mem_filter.1 hi).2
        have hne : x i ≠ 0 := by
          rintro h0
          apply hci
          simp [golayPart, h0]
        have := h₁ i
        rcases (show x i ≤ -2 ∨ 2 ≤ x i by omega) with h | h <;> nlinarith
      calc (32 : ℤ) ≤ ∑ i ∈ Finset.univ.filter (fun i => golayPart 0 x i ≠ 0), 4 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have : (8 : ℤ) ≤ ((Finset.univ.filter fun i => golayPart 0 x i ≠ 0).card : ℤ) := by
              exact_mod_cast hw
            linarith
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i => golayPart 0 x i ≠ 0), x i ^ 2 :=
            Finset.sum_le_sum hle
        _ ≤ ∑ i, x i ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun i _ _ => sq_nonneg (x i)
  · have hodd (i : Fin 24) : 1 ≤ x i ^ 2 := by
      have := h₁ i
      rcases (show x i ≤ -1 ∨ 1 ≤ x i by omega) with h | h <;> nlinarith
    have h24 : (24 : ℤ) ≤ ∑ i, x i ^ 2 := by
      calc (24 : ℤ) = ∑ _i : Fin 24, 1 := by simp
        _ ≤ ∑ i, x i ^ 2 := Finset.sum_le_sum fun i _ => hodd i
    omega

/-- **Inner products in `√8 Λ₂₄`.** For vectors `x, y` of `leechIntegral`, the dot product
`∑ᵢ xᵢ yᵢ` is divisible by `8`. -/
theorem eight_dvd_sum_mul {x y : Fin 24 → ℤ} (hx : x ∈ leechIntegral) (hy : y ∈ leechIntegral) :
    8 ∣ ∑ i, x i * y i := by
  have h₁ := sixteen_dvd_sum_sq hx
  have h₂ := sixteen_dvd_sum_sq hy
  have h₃ := sixteen_dvd_sum_sq (add_mem hx hy)
  have e : ∑ i, (x + y) i ^ 2 = ∑ i, x i ^ 2 + ∑ i, y i ^ 2 + 2 * ∑ i, x i * y i := by
    simp only [Pi.add_apply, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
    ring_nf
  omega

/-! ### An explicit basis -/

/-- **Basis matrix of `√8 Λ₂₄`.** The upper triangular integer matrix whose rows are
`(1, …, 1, -3)`; for `1 ≤ j ≤ 11`, twice row `j` of the Golay generator matrix
(`MathlibExt.Combinatorics.Coding.GolayCode.generatorMatrix`) read as a `0`/`1` vector; for
`12 ≤ k ≤ 22`, `4 (eₖ + e₂₃)`; and `8 e₂₃`. Its diagonal is `1`, eleven `2`s, eleven `4`s and
`8`. -/
def basisMatrix : Matrix (Fin 24) (Fin 24) ℤ := !![
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -3;
    0, 2, 0, 2, 0, 2, 2, 2, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2;
    0, 0, 2, 0, 2, 0, 2, 2, 2, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2;
    0, 0, 0, 2, 0, 2, 0, 2, 2, 2, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2;
    0, 0, 0, 0, 2, 0, 2, 0, 2, 2, 2, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2;
    0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 2, 2, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 2;
    0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 2, 2, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 2;
    0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 2, 2, 0, 0, 0, 2, 2, 0, 0, 0, 0, 2;
    0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 2, 2, 0, 0, 0, 2, 2, 0, 0, 0, 2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 2, 2, 0, 0, 0, 2, 2, 0, 0, 2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 2, 2, 0, 0, 0, 2, 2, 0, 2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 2, 2, 0, 0, 0, 2, 2, 2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 4;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 4;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 4;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 4;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 4;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 4;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8]

/-- `8 • basisMatrix⁻¹`, an integer matrix. -/
private def scaledInverse : Matrix (Fin 24) (Fin 24) ℤ := !![
    8, -4, -4, 0, 0, 0, 4, 4, -4, -8, -4, 0, 2, 4, 6, 4, -2, -6, -2, 4, 4, 0, -2, 1;
    0, 4, 0, -4, 0, 0, -4, 0, 8, 4, -4, -4, -2, -2, -2, 2, 6, 4, -4, -6, 0, 4, 2, -1;
    0, 0, 4, 0, -4, 0, 0, -4, 0, 8, 4, -4, -2, -2, -4, -2, 0, 4, 2, -4, -6, 0, 2, 5;
    0, 0, 0, 4, 0, -4, 0, 0, -4, 0, 8, 4, -2, -2, -4, -4, -4, -2, 2, 2, -4, -6, -2, 11;
    0, 0, 0, 0, 4, 0, -4, 0, 0, -4, 0, 8, 2, -2, 0, -4, -2, -2, 0, 2, 2, -4, -4, 5;
    0, 0, 0, 0, 0, 4, 0, -4, 0, 0, -4, 0, 4, 2, 2, 0, 0, 2, 2, 0, 2, 2, 0, -7;
    0, 0, 0, 0, 0, 0, 4, 0, -4, 0, 0, -4, 0, 4, 2, 2, 0, 0, 2, 2, 0, 2, 2, -7;
    0, 0, 0, 0, 0, 0, 0, 4, 0, -4, 0, 0, -2, 0, 2, 2, 0, -2, -2, 2, 2, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 4, 0, -4, 0, 0, -2, 0, 2, 2, 0, -2, -2, 2, 2, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, -4, 0, 0, -2, 0, 2, 2, 0, -2, -2, 2, 2, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, -2, 0, -2, -2, -2, 0, 0, 0, -2, -2, 0, 5;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, -2, 0, -2, -2, -2, 0, 0, 0, -2, -2, 5;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- The inverse of the Gram matrix `basisMatrix * basisMatrixᵀ / 8`, an integer matrix. -/
private def gramInverse : Matrix (Fin 24) (Fin 24) ℤ := !![
    8, -4, -4, 0, 0, 0, 4, 4, -4, -8, -4, 0, 2, 4, 6, 4, -2, -6, -2, 4, 4, 0, -2, 1;
    -4, 4, 2, -2, 0, 0, -4, -2, 6, 6, 0, -2, -2, -3, -4, -1, 4, 5, -1, -5, -2, 2, 2, -1;
    -4, 2, 4, 0, -2, 0, -2, -4, 2, 8, 4, -2, -2, -3, -5, -3, 1, 5, 2, -4, -5, 0, 2, 2;
    0, -2, 0, 4, 0, -2, 2, 0, -6, -2, 6, 4, 0, 0, -1, -3, -5, -3, 3, 4, -2, -5, -2, 6;
    0, 0, -2, 0, 4, 0, -2, 2, 0, -6, -2, 6, 2, 0, 2, -1, -1, -3, -1, 3, 4, -2, -3, 0;
    0, 0, 0, -2, 0, 4, 0, -2, 2, 0, -6, -2, 3, 2, 3, 2, 2, 2, 0, -1, 3, 4, 1, -9;
    4, -4, -2, 2, -2, 0, 8, 2, -8, -4, 0, -4, 1, 6, 5, 4, -3, -4, 2, 5, 1, 1, 1, -5;
    4, -2, -4, 0, 2, -2, 2, 8, -2, -10, -2, 2, -1, 2, 5, 4, -1, -7, -4, 5, 5, -1, -2, 1;
    -4, 6, 2, -6, 0, 2, -8, -2, 16, 8, -8, -4, -2, -6, -4, 2, 10, 8, -6, -11, 1, 7, 3, -4;
    -8, 6, 8, -2, -6, 0, -4, -10, 8, 24, 6, -12, -5, -6, -13, -4, 7, 15, 3, -14, -13, 5, 8, 1;
    -4, 0, 4, 6, -2, -6, 0, -2, -8, 6, 20, 4, -6, -4, -10, -10, -8, 0, 6, 2, -12, -11, -1, 20;
    0, -2, -2, 4, 6, -2, -4, 2, -4, -12, 4, 20, 3, -4, 1, -8, -9, -9, 1, 8, 4, -12, -10, 15;
    2, -2, -2, 0, 2, 3, 1, -1, -2, -5, -6, 3, 6, 3, 5, 1, -1, -2, 1, 3, 5, 1, -2, -7;
    4, -3, -3, 0, 0, 2, 6, 2, -6, -6, -4, -4, 3, 8, 7, 5, -1, -3, 1, 5, 4, 3, 1, -11;
    6, -4, -5, -1, 2, 3, 5, 5, -4, -13, -10, 1, 5, 7, 12, 7, -1, -7, -2, 7, 10, 3, -2, -12;
    4, -1, -3, -3, -1, 2, 4, 4, 2, -4, -10, -8, 1, 5, 7, 10, 5, -1, -4, 0, 6, 8, 3, -14;
    -2, 4, 1, -5, -1, 2, -3, -1, 10, 7, -8, -9, -1, -1, -1, 5, 10, 7, -4, -8, 1, 9, 5, -11;
    -6, 5, 5, -3, -3, 2, -4, -7, 8, 15, 0, -9, -2, -3, -7, -1, 7, 12, 1, -10, -6, 6, 6, -6;
    -2, -1, 2, 3, -1, 0, 2, -4, -6, 3, 6, 1, 1, 1, -2, -4, -4, 1, 6, 2, -4, -3, 0, 1;
    4, -5, -4, 4, 3, -1, 5, 5, -11, -14, 2, 8, 3, 5, 7, 0, -8, -10, 2, 12, 5, -6, -5, 1;
    4, -2, -5, -2, 4, 3, 1, 5, 1, -13, -12, 4, 5, 4, 10, 6, 1, -6, -4, 5, 12, 3, -3, -11;
    0, 2, 0, -5, -2, 4, 1, -1, 7, 5, -11, -12, 1, 3, 3, 8, 9, 6, -3, -6, 3, 12, 6, -18;
    -2, 2, 2, -2, -3, 1, 1, -2, 3, 8, -1, -10, -2, 1, -2, 3, 5, 6, 0, -5, -3, 6, 6, -8;
    1, -1, 2, 6, 0, -9, -5, 1, -4, 1, 20, 15, -7, -11, -12, -14, -11, -6, 1, 1, -11, -18, -8, 42]

/-- `basisMatrix` as a function. -/
private def basisRow : Fin 24 → Fin 24 → ℤ := fun k i => basisMatrix k i

private lemma transpose_mul_gramInverse_apply : ∀ i j : Fin 24,
    ∑ k, basisRow k i * gramInverse k j - scaledInverse i j = 0 := by
  decide +kernel

private lemma scaledInverse_mul_apply : ∀ i j : Fin 24,
    ∑ k, scaledInverse i k * basisRow k j - (if i = j then 8 else 0) = 0 := by
  decide +kernel

private lemma transpose_mul_gramInverse : basisMatrixᵀ * gramInverse = scaledInverse := by
  ext i j
  have := transpose_mul_gramInverse_apply i j
  simp only [basisRow] at this
  rw [Matrix.mul_apply]
  simpa [sub_eq_zero] using this

private lemma scaledInverse_mul : scaledInverse * basisMatrix = (8 : ℤ) • 1 := by
  ext i j
  have := scaledInverse_mul_apply i j
  simp only [basisRow] at this
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : i = j <;> simp_all [sub_eq_zero]

/-- Parity of row `k` of `basisMatrix`. -/
private def rowParity (k : Fin 24) : ℤ := if k = 0 then 1 else 0

/-- Golay part of row `k` of `basisMatrix`. -/
private def rowGolay (k : Fin 24) : Fin 24 → ZMod 2 :=
  if h : 1 ≤ (k : ℕ) ∧ (k : ℕ) < 12 then generatorMatrix ⟨k, h.2⟩ else 0

private lemma basisMatrix_parity : ∀ k i : Fin 24, 2 ∣ basisRow k i - rowParity k := by
  decide +kernel

private lemma basisMatrix_golayPart :
    ∀ k i : Fin 24, (golayPart (rowParity k) (basisRow k) i : ZMod 2) = rowGolay k i := by
  decide +kernel

private lemma basisMatrix_sum : ∀ k : Fin 24, 8 ∣ ∑ i, basisRow k i - 4 * rowParity k := by
  decide +kernel

/-- **The rows of `basisMatrix` lie in `√8 Λ₂₄`.** -/
theorem basisMatrix_mem (k : Fin 24) : basisMatrix k ∈ leechIntegral := by
  refine ⟨rowParity k, basisMatrix_parity k, ?_, basisMatrix_sum k⟩
  have e : golayPart (rowParity k) (basisMatrix k) = rowGolay k := funext (basisMatrix_golayPart k)
  rw [e, rowGolay]
  split
  · exact Submodule.subset_span ⟨_, rfl⟩
  · exact zero_mem _

/-- **`basisMatrix` is upper triangular.** -/
theorem basisMatrix_isUpperTriangular : basisMatrix.IsUpperTriangular := by
  have h : ∀ i j : Fin 24, j < i → basisRow i j - 0 = 0 := by decide +kernel
  exact fun i j hij => by simpa [basisRow] using h i j hij

/-- **Determinant of `basisMatrix`.** `det basisMatrix = 2³⁶ = 8¹²`. -/
theorem det_basisMatrix : basisMatrix.det = 2 ^ 36 := by
  rw [Matrix.det_of_isUpperTriangular basisMatrix_isUpperTriangular]
  have h : ∏ i, basisRow i i = 2 ^ 36 := by decide +kernel
  exact h

/-- **The rows of `basisMatrix` span `√8 Λ₂₄`.** The `ℤ`-span of the rows of `basisMatrix` is
`leechIntegral`. -/
theorem span_basisMatrix : Submodule.span ℤ (Set.range basisMatrix) = leechIntegral := by
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 basisMatrix_mem)) fun y hy => ?_
  have hdiv (k : Fin 24) : 8 ∣ (y ᵥ* basisMatrixᵀ) k := by
    simpa [Matrix.vecMul, dotProduct] using eight_dvd_sum_mul hy (basisMatrix_mem k)
  choose w hw using hdiv
  have hyM : y ᵥ* basisMatrixᵀ = (8 : ℤ) • w := funext fun k => by simp [hw k]
  have key : (8 : ℤ) • y = (8 : ℤ) • ((w ᵥ* gramInverse) ᵥ* basisMatrix) := by
    calc (8 : ℤ) • y = y ᵥ* ((8 : ℤ) • 1) := by rw [Matrix.vecMul_smul, Matrix.vecMul_one]
      _ = y ᵥ* (basisMatrixᵀ * gramInverse * basisMatrix) := by
          rw [transpose_mul_gramInverse, scaledInverse_mul]
      _ = ((y ᵥ* basisMatrixᵀ) ᵥ* gramInverse) ᵥ* basisMatrix := by
          simp only [Matrix.vecMul_vecMul]
      _ = (8 : ℤ) • ((w ᵥ* gramInverse) ᵥ* basisMatrix) := by
          rw [hyM, Matrix.smul_vecMul, Matrix.smul_vecMul]
  have hy' : y = (w ᵥ* gramInverse) ᵥ* basisMatrix :=
    smul_right_injective _ (by norm_num : (8 : ℤ) ≠ 0) key
  rw [hy', Matrix.vecMul_eq_sum]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-! ### The Leech lattice in `ℝ²⁴` -/

/-- **Scaling into `ℝ²⁴`.** The `ℤ`-linear map `ℤ²⁴ → EuclideanSpace ℝ (Fin 24)`,
`x ↦ x / √8`. -/
def scaleMap : (Fin 24 → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin 24) where
  toFun x := WithLp.toLp 2 fun i => (x i : ℝ) / √8
  map_add' x y := by
    ext i
    simp [add_div]
  map_smul' n x := by
    ext i
    simp [mul_div_assoc]

/-- Coordinate `i` of `scaleMap x` is `xᵢ / √8`. -/
lemma scaleMap_apply (x : Fin 24 → ℤ) (i : Fin 24) : scaleMap x i = (x i : ℝ) / √8 := rfl

/-- The squared norm of `scaleMap x` is `(∑ᵢ xᵢ²) / 8`. -/
lemma norm_sq_scaleMap (x : Fin 24 → ℤ) : ‖scaleMap x‖ ^ 2 = ((∑ i, x i ^ 2 : ℤ) : ℝ) / 8 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [scaleMap_apply, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), ← Finset.sum_div]
  push_cast
  rfl

/-- **The Leech lattice `Λ₂₄`.** The `ℤ`-submodule of `EuclideanSpace ℝ (Fin 24)` of vectors
`x / √8` with `x ∈ leechIntegral`, that is, with `x ∈ ℤ²⁴` satisfying the Conway–Sloane conditions
for some parity `m`. With this scaling its minimal squared norm is `4` and its covolume is `1`.
Source: Conway–Sloane, *Sphere Packings, Lattices and Groups*, Ch. 4, §11. It is built on the
cyclic Golay code `golayCode`, so it is the image of Conway–Sloane's lattice in MOG coordinates
under a permutation of coordinates. -/
def leechLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 24)) :=
  leechIntegral.map scaleMap

/-- **`Λ₂₄` is even.** Every vector of the Leech lattice has squared norm an even integer. -/
theorem even_norm_sq {v : EuclideanSpace ℝ (Fin 24)} (hv : v ∈ leechLattice) :
    ∃ n : ℤ, ‖v‖ ^ 2 = 2 * n := by
  obtain ⟨x, hx, rfl⟩ := hv
  obtain ⟨k, hk⟩ := sixteen_dvd_sum_sq hx
  refine ⟨k, ?_⟩
  rw [norm_sq_scaleMap, hk]
  push_cast
  ring

/-- **`Λ₂₄` has no roots.** Every nonzero vector of the Leech lattice has squared norm at
least `4`. -/
theorem four_le_norm_sq {v : EuclideanSpace ℝ (Fin 24)} (hv : v ∈ leechLattice) (hv0 : v ≠ 0) :
    4 ≤ ‖v‖ ^ 2 := by
  obtain ⟨x, hx, rfl⟩ := hv
  have hx0 : x ≠ 0 := by rintro rfl; exact hv0 (map_zero _)
  have h := thirtyTwo_le_sum_sq hx hx0
  rw [norm_sq_scaleMap]
  have : (32 : ℝ) ≤ ((∑ i, x i ^ 2 : ℤ) : ℝ) := by exact_mod_cast h
  linarith

/-- **Minimal distance in `Λ₂₄`.** Every nonzero vector of the Leech lattice has norm at
least `2`. -/
theorem two_le_norm {v : EuclideanSpace ℝ (Fin 24)} (hv : v ∈ leechLattice) (hv0 : v ≠ 0) :
    2 ≤ ‖v‖ := by
  have h := four_le_norm_sq hv hv0
  nlinarith [norm_nonneg v]

/-- The images in `ℝ²⁴` of the rows of `basisMatrix`, divided by `√8`. -/
def basisVec (k : Fin 24) : EuclideanSpace ℝ (Fin 24) := scaleMap (basisMatrix k)

private lemma sqrt_eight_pow : (√8 : ℝ) ^ 24 = 2 ^ 36 := by
  rw [show (24 : ℕ) = 2 * 12 by rfl, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  norm_num

/-- The vectors `basisVec` have determinant `1` in the standard basis of `ℝ²⁴`. -/
lemma det_basisVec :
    (EuclideanSpace.basisFun (Fin 24) ℝ).toBasis.det basisVec = 1 := by
  rw [Module.Basis.det_apply]
  have hmat : (EuclideanSpace.basisFun (Fin 24) ℝ).toBasis.toMatrix basisVec =
      (√8 : ℝ)⁻¹ • (basisMatrix.map (Int.castRingHom ℝ))ᵀ := by
    ext i j
    simp [Module.Basis.toMatrix_apply, basisVec, scaleMap_apply, div_eq_inv_mul]
  have hdet : (basisMatrix.map (Int.castRingHom ℝ)).det = ((basisMatrix.det : ℤ) : ℝ) :=
    ((Int.castRingHom ℝ).map_det basisMatrix).symm
  rw [hmat, Matrix.det_smul, Matrix.det_transpose, hdet, det_basisMatrix,
    Fintype.card_fin, inv_pow, sqrt_eight_pow]
  push_cast
  norm_num

/-- The vectors `basisVec` form a basis of `ℝ²⁴`. -/
lemma basisVec_isBasis :
    LinearIndependent ℝ basisVec ∧ Submodule.span ℝ (Set.range basisVec) = ⊤ := by
  rw [Module.Basis.is_basis_iff_det (EuclideanSpace.basisFun (Fin 24) ℝ).toBasis, det_basisVec]
  exact isUnit_one

/-- **A real basis from `Λ₂₄`.** The basis of `EuclideanSpace ℝ (Fin 24)` whose vectors are the
rows of `basisMatrix` divided by `√8`. -/
def realBasis : Basis (Fin 24) ℝ (EuclideanSpace ℝ (Fin 24)) :=
  Basis.mk basisVec_isBasis.1 basisVec_isBasis.2.ge

/-- Vector `k` of `realBasis` is row `k` of `basisMatrix` divided by `√8`. -/
lemma realBasis_apply (k : Fin 24) : realBasis k = scaleMap (basisMatrix k) := by
  simp [realBasis, basisVec]

/-- **`Λ₂₄` is the `ℤ`-span of `realBasis`.** -/
theorem leechLattice_eq_span : leechLattice = Submodule.span ℤ (Set.range realBasis) := by
  rw [leechLattice, ← span_basisMatrix, Submodule.map_span]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_range, realBasis_apply]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨_, ⟨k, rfl⟩, rfl⟩

/-- **`Λ₂₄` is discrete.** -/
instance instDiscreteTopologyLeechLattice : DiscreteTopology leechLattice := by
  rw [leechLattice_eq_span]
  infer_instance

/-- **`Λ₂₄` is a full-rank lattice.** The Leech lattice spans `ℝ²⁴` over `ℝ`. -/
instance instIsZLatticeLeechLattice : IsZLattice ℝ leechLattice where
  span_top := by
    rw [leechLattice_eq_span]
    exact ZSpan.span_top realBasis

/-- **A `ℤ`-basis of `Λ₂₄`.** The vectors of `realBasis`, the rows of `basisMatrix` divided by
`√8`, form a `ℤ`-basis of the Leech lattice. -/
def leechBasis : Basis (Fin 24) ℤ leechLattice :=
  (realBasis.restrictScalars ℤ).map (LinearEquiv.ofEq _ _ leechLattice_eq_span.symm)

/-- Vector `k` of `leechBasis` is row `k` of `basisMatrix` divided by `√8`. -/
lemma leechBasis_apply (k : Fin 24) : (leechBasis k : EuclideanSpace ℝ (Fin 24)) =
    scaleMap (basisMatrix k) := by
  simp [leechBasis, Module.Basis.restrictScalars_apply, realBasis_apply]

/-- **Covolume of `Λ₂₄`.** The covolume of the Leech lattice, the volume of a fundamental
domain, is `1`. -/
theorem covolume_leechLattice : ZLattice.covolume leechLattice = 1 := by
  rw [ZLattice.covolume_eq_det_mul_measureReal leechLattice volume leechBasis
    (EuclideanSpace.basisFun (Fin 24) ℝ).toBasis]
  have h₁ : ((↑) ∘ leechBasis : Fin 24 → EuclideanSpace ℝ (Fin 24)) = basisVec :=
    funext fun k => leechBasis_apply k
  have h₂ : volume.real (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin 24) ℝ).toBasis) =
      1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume),
      OrthonormalBasis.coe_toBasis, measureReal_def,
      OrthonormalBasis.volume_parallelepiped, ENNReal.toReal_one]
  rw [h₁, det_basisVec, h₂]
  norm_num

end MathlibExt.Geometry.SpherePacking.Leech
