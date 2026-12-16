/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import MathlibExt.NumberTheory.QuadraticForms.RootLattice

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Units of a lattice in `ℂ`: square and hexagonal lattices

Let `L` be a period pair, with lattice `Λ = ℤω₁ + ℤω₂ ⊂ ℂ`. A *multiplier* of `Λ` is a complex
number `c` with `c • Λ = Λ`; these are exactly the units of the endomorphism ring of `Λ`
(`PeriodPair.isUnit_iff_smul_lattice_eq`). We classify them.

Call `L` *square* if it is homothetic to the period pair `PeriodPair.square = (1, i)`, and
*hexagonal* if it is homothetic to `PeriodPair.hexagonal = (1, ρ)` with `ρ = e^{πi/3}`. Then:

* `c • Λ = Λ` if and only if `c = ±1`, or `L` is square and `c ^ 4 = 1`, or `L` is hexagonal and
  `c ^ 6 = 1` (`PeriodPair.smul_lattice_eq_self_iff`);
* no lattice is both square and hexagonal (`PeriodPair.not_isHomothetic_square_hexagonal`), so the
  multipliers of `Λ` are exactly the fourth roots of unity when `L` is square, the sixth roots of
  unity when `L` is hexagonal, and `±1` otherwise.

The `j`-invariants of these lattices are in
`MathlibExt.Analysis.SpecialFunctions.Elliptic.LatticeUnitsJInvariant`.

The proof is lattice algebra. Suppose `c • Λ = Λ`, so that `c⁻¹ • Λ = Λ` as well. If `c` is real,
then `c` and `c⁻¹` are integers, because the periods are linearly independent over `ℝ`; hence
`c = ±1`. If `c` is not real, then `c` and `c⁻¹` are roots of monic integer quadratics whose
constant terms are `|c| ^ 2` and `|c| ^ (-2)`. These are positive integers inverse to each other,
so both equal `1`; then the integer trace `2 Re c` lies strictly between `-2` and `2`, so
`2 Re c ∈ {-1, 0, 1}`. In these non-real cases a shortest nonzero vector `ℓ` of `Λ` and its image
under `i` or `ρ` generate `Λ`, by rounding coordinates.

## Main declarations

* `PeriodPair.square`, `PeriodPair.hexagonal`: the period pairs `(1, i)` and `(1, e^{πi/3})`.
* `PeriodPair.isUnit_iff_smul_lattice_eq`: units of the endomorphism ring are multipliers.
* `PeriodPair.smul_lattice_eq_of_mul_mem_of_inv_mul_mem`, `PeriodPair.inv_smul_lattice_eq`,
  `PeriodPair.mul_smul_lattice_eq`, `PeriodPair.pow_smul_lattice_eq`,
  `PeriodPair.IsHomothetic.smul_lattice_eq_iff`: multipliers form a group, invariant under
  homothety.
* `PeriodPair.eq_one_or_eq_neg_one_or_sq_eq_of_smul_lattice_eq`: a multiplier is `±1` or satisfies
  `c ^ 2 = -1`, `c ^ 2 = c - 1` or `c ^ 2 = -c - 1`.
* `PeriodPair.pow_four_eq_one_or_pow_six_eq_one_of_smul_lattice_eq`: every multiplier is a fourth
  or a sixth root of unity.
* `PeriodPair.I_smul_square_lattice`, `PeriodPair.exp_pi_div_three_mul_I_smul_hexagonal_lattice`:
  `i` and `e^{πi/3}` are multipliers of the square and hexagonal lattices.
* `PeriodPair.isHomothetic_square_of_smul_lattice_eq`,
  `PeriodPair.isHomothetic_hexagonal_of_smul_lattice_eq`: recognising square and hexagonal
  lattices from a multiplier.
* `PeriodPair.smul_lattice_eq_self_iff`: the classification, and
  `PeriodPair.smul_lattice_eq_self_iff_of_isHomothetic_square`,
  `PeriodPair.smul_lattice_eq_self_iff_of_isHomothetic_hexagonal`,
  `PeriodPair.smul_lattice_eq_self_iff_of_not_isHomothetic`: the three cases.

## References

* R. Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5, AMS
  (1995), Chapter III, Proposition 1.12 (its statement about the complex numbers `c` with
  `cΛ = Λ`).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Complex Set
open scoped Pointwise Real

/-! ### The primitive sixth root of unity `e^{πi/3}` -/

namespace Complex

/-- `e^{πi/3} = 1/2 + (√3/2) i`. -/
theorem exp_pi_div_three_mul_I :
    exp (π / 3 * I) = 1 / 2 + (Real.sqrt 3 / 2 : ℝ) * I := by
  rw [exp_mul_I, ← ofReal_ofNat, ← ofReal_div, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  push_cast
  ring

private theorem sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- The real part of `e^{πi/3}` is `1/2`. -/
theorem re_exp_pi_div_three_mul_I : (exp (π / 3 * I)).re = 1 / 2 := by
  rw [exp_pi_div_three_mul_I]
  simp

/-- The imaginary part of `e^{πi/3}` is `√3/2`. -/
theorem im_exp_pi_div_three_mul_I : (exp (π / 3 * I)).im = Real.sqrt 3 / 2 := by
  rw [exp_pi_div_three_mul_I]
  simp

/-- The imaginary part of `e^{πi/3}` is nonzero. -/
theorem im_exp_pi_div_three_mul_I_ne_zero : (exp (π / 3 * I)).im ≠ 0 := by
  rw [im_exp_pi_div_three_mul_I]
  positivity

/-- `e^{πi/3}` is a primitive sixth root of unity. -/
theorem isPrimitiveRoot_exp_pi_div_three_mul_I : IsPrimitiveRoot (exp (π / 3 * I)) 6 := by
  have h := Complex.isPrimitiveRoot_exp 6 (by norm_num)
  rwa [show 2 * (π : ℂ) * I / (6 : ℕ) = π / 3 * I by push_cast; ring] at h

/-- `ρ = e^{πi/3}` satisfies `ρ ^ 2 = ρ - 1`. -/
theorem exp_pi_div_three_mul_I_sq : exp (π / 3 * I) ^ 2 = exp (π / 3 * I) - 1 := by
  rw [exp_pi_div_three_mul_I]
  apply Complex.ext <;> simp [pow_two] <;> nlinarith [sqrt_three_sq]

end Complex

namespace PeriodPair

/-! ### The square and hexagonal period pairs -/

/-- The *square* period pair `(1, i)`, whose lattice is the Gaussian integers `ℤ + ℤi`. A period
pair is called square when it is homothetic to this one. -/
def square : PeriodPair := ofTau I (by simp)

/-- The *hexagonal* period pair `(1, ρ)` with `ρ = e^{πi/3}`, whose lattice is `ℤ + ℤρ`. A period
pair is called hexagonal when it is homothetic to this one. -/
noncomputable def hexagonal : PeriodPair :=
  ofTau (exp (π / 3 * I)) im_exp_pi_div_three_mul_I_ne_zero

/-- The first period of the square period pair is `1`. -/
@[simp]
theorem square_ω₁ : square.ω₁ = 1 := rfl

/-- The second period of the square period pair is `i`. -/
@[simp]
theorem square_ω₂ : square.ω₂ = I := rfl

/-- The first period of the hexagonal period pair is `1`. -/
@[simp]
theorem hexagonal_ω₁ : hexagonal.ω₁ = 1 := rfl

/-- The second period of the hexagonal period pair is `e^{πi/3}`. -/
@[simp]
theorem hexagonal_ω₂ : hexagonal.ω₂ = exp (π / 3 * I) := rfl

/-! ### Multipliers of a lattice -/

variable (L : PeriodPair)

/-- The first period of a period pair is nonzero. -/
theorem ω₁_ne_zero : L.ω₁ ≠ 0 := by
  simpa using L.indep.ne_zero 0

/-- The second period of a period pair is nonzero. -/
theorem ω₂_ne_zero : L.ω₂ ≠ 0 := by
  simpa using L.indep.ne_zero 1

/-- Let `Λ` be the lattice of a period pair. If `c • Λ = Λ`, then `c * z ∈ Λ` for every
`z ∈ Λ`. -/
theorem mul_mem_of_smul_lattice_eq {L : PeriodPair} {c : ℂ}
    (hc : c • (L.lattice : Set ℂ) = L.lattice) {z : ℂ} (hz : z ∈ L.lattice) :
    c * z ∈ L.lattice := by
  have : c * z ∈ c • (L.lattice : Set ℂ) := ⟨z, hz, rfl⟩
  rwa [hc] at this

/-- A multiplier of the lattice `Λ` of a period pair (a complex `c` with `c • Λ = Λ`) is
nonzero. -/
theorem ne_zero_of_smul_lattice_eq {L : PeriodPair} {c : ℂ}
    (hc : c • (L.lattice : Set ℂ) = L.lattice) : c ≠ 0 := by
  rintro rfl
  have h := L.ω₁_mem_lattice
  rw [← SetLike.mem_coe, ← hc, zero_smul_set ⟨0, L.lattice.zero_mem⟩] at h
  exact L.ω₁_ne_zero h

/-- Let `Λ` be the lattice of a period pair and `c ≠ 0`. If `c * z` and `c⁻¹ * z` lie in `Λ` for
every `z ∈ Λ`, then `c • Λ = Λ`. -/
theorem smul_lattice_eq_of_mul_mem_of_inv_mul_mem {L : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (h₁ : ∀ z ∈ L.lattice, c * z ∈ L.lattice) (h₂ : ∀ z ∈ L.lattice, c⁻¹ * z ∈ L.lattice) :
    c • (L.lattice : Set ℂ) = L.lattice := by
  ext z
  refine ⟨?_, fun hz => ⟨c⁻¹ * z, h₂ z hz, by simp [smul_eq_mul, hc]⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact h₁ y hy

/-- Let `Λ` be the lattice of a period pair. If `c • Λ = Λ`, then `c⁻¹ • Λ = Λ`. -/
theorem inv_smul_lattice_eq {L : PeriodPair} {c : ℂ} (hc : c • (L.lattice : Set ℂ) = L.lattice) :
    c⁻¹ • (L.lattice : Set ℂ) = L.lattice := by
  calc c⁻¹ • (L.lattice : Set ℂ) = c⁻¹ • (c • (L.lattice : Set ℂ)) := by rw [hc]
    _ = L.lattice := inv_smul_smul₀ (ne_zero_of_smul_lattice_eq hc) _

/-- `-1` is a multiplier of the lattice `Λ` of every period pair: `(-1) • Λ = Λ`. -/
theorem neg_one_smul_lattice_eq (L : PeriodPair) :
    (-1 : ℂ) • (L.lattice : Set ℂ) = L.lattice :=
  smul_lattice_eq_of_mul_mem_of_inv_mul_mem (by norm_num) (fun z hz => by simpa using neg_mem hz)
    (fun z hz => by simpa using neg_mem hz)

/-- Let `Λ` be the lattice of a period pair. If `c • Λ = Λ` and `d • Λ = Λ`, then
`(c * d) • Λ = Λ`. -/
theorem mul_smul_lattice_eq {L : PeriodPair} {c d : ℂ} (hc : c • (L.lattice : Set ℂ) = L.lattice)
    (hd : d • (L.lattice : Set ℂ) = L.lattice) : (c * d) • (L.lattice : Set ℂ) = L.lattice := by
  rw [mul_smul, hd, hc]

/-- Let `Λ` be the lattice of a period pair. If `c • Λ = Λ`, then `c ^ n • Λ = Λ` for every
`n : ℕ`. -/
theorem pow_smul_lattice_eq {L : PeriodPair} {c : ℂ} (hc : c • (L.lattice : Set ℂ) = L.lattice)
    (n : ℕ) : (c ^ n) • (L.lattice : Set ℂ) = L.lattice := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul_lattice_eq ih hc]

/-- Multipliers are invariant under homothety: if the lattices `Λ` and `Λ'` of two period pairs
satisfy `Λ' = d • Λ` with `d ≠ 0`, then `c • Λ = Λ` if and only if `c • Λ' = Λ'`. -/
theorem smul_lattice_eq_iff_of_lattice_eq_smul {L L' : PeriodPair} {d : ℂ} (hd : d ≠ 0)
    (h : (L'.lattice : Set ℂ) = d • (L.lattice : Set ℂ)) (c : ℂ) :
    c • (L.lattice : Set ℂ) = L.lattice ↔ c • (L'.lattice : Set ℂ) = L'.lattice := by
  rw [h, smul_comm]
  exact ⟨fun h' => by rw [h'], fun h' => by simpa [hd] using congrArg (d⁻¹ • ·) h'⟩

/-- Multipliers of homothetic lattices coincide: if the period pairs `L` and `L'`, with lattices
`Λ` and `Λ'`, are homothetic, then `c • Λ = Λ` if and only if `c • Λ' = Λ'`. -/
theorem IsHomothetic.smul_lattice_eq_iff {L L' : PeriodPair} (h : L.IsHomothetic L') (c : ℂ) :
    c • (L.lattice : Set ℂ) = L.lattice ↔ c • (L'.lattice : Set ℂ) = L'.lattice := by
  obtain ⟨d, hd, h⟩ := h
  exact smul_lattice_eq_iff_of_lattice_eq_smul hd h c

/-- **Units of the endomorphism ring.** Let `Λ` be the lattice of a period pair. An element `a`
of the endomorphism ring of `Λ` (the complex numbers `a` with `a Λ ⊆ Λ`) is a unit if and only
if `a • Λ = Λ`. -/
theorem isUnit_iff_smul_lattice_eq {L : PeriodPair} (a : L.endomorphismRing) :
    IsUnit a ↔ (a : ℂ) • (L.lattice : Set ℂ) = L.lattice := by
  constructor
  · rintro ⟨u, rfl⟩
    have hmul : ((u : L.endomorphismRing) : ℂ) * ((u⁻¹ : (L.endomorphismRing)ˣ) : ℂ) = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
    have hu : ((u : L.endomorphismRing) : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one hmul
    refine smul_lattice_eq_of_mul_mem_of_inv_mul_mem hu
      (fun z hz => (u : L.endomorphismRing).2 z hz) ?_
    intro z hz
    rw [inv_eq_of_mul_eq_one_right hmul]
    exact (u⁻¹ : (L.endomorphismRing)ˣ).1.2 z hz
  · intro h
    have ha := ne_zero_of_smul_lattice_eq h
    have hinv : (a : ℂ)⁻¹ ∈ L.endomorphismRing := fun z hz =>
      mul_mem_of_smul_lattice_eq (inv_smul_lattice_eq h) hz
    refine IsUnit.of_mul_eq_one (⟨_, hinv⟩ : L.endomorphismRing) (Subtype.ext ?_)
    simp [ha]

/-! ### Multipliers are fourth or sixth roots of unity -/

/-- A multiplier `c` of `Λ` is a root of a monic quadratic `c ^ 2 - t c + d` with integer
coefficients. -/
private theorem exists_quadratic {L : PeriodPair} {c : ℂ}
    (hc : c • (L.lattice : Set ℂ) = L.lattice) :
    ∃ t d : ℤ, c ^ 2 - t * c + d = 0 := by
  obtain ⟨m, n, h₁⟩ := mem_lattice.mp (mul_mem_of_smul_lattice_eq hc L.ω₁_mem_lattice)
  obtain ⟨p, q, h₂⟩ := mem_lattice.mp (mul_mem_of_smul_lattice_eq hc L.ω₂_mem_lattice)
  refine ⟨m + q, m * q - n * p, ?_⟩
  have key : ((c - m) * (c - q) - n * p) * L.ω₁ = 0 := by
    linear_combination -(c - q) * h₁ - n * h₂
  push_cast
  linear_combination (mul_eq_zero.mp key).resolve_right L.ω₁_ne_zero

/-- A real multiplier of `Λ` is an integer. -/
private theorem exists_int_of_im_eq_zero {L : PeriodPair} {c : ℂ}
    (hc : c • (L.lattice : Set ℂ) = L.lattice) (him : c.im = 0) : ∃ m : ℤ, c = m := by
  obtain ⟨m, n, h⟩ := mem_lattice.mp (mul_mem_of_smul_lattice_eq hc L.ω₁_mem_lattice)
  have hc' : c = (c.re : ℂ) := Complex.ext (by simp) (by simp [him])
  have := (LinearIndependent.pair_iff.mp L.indep) (c.re - m) (-n) (by
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    rw [← hc']
    linear_combination -h)
  refine ⟨m, ?_⟩
  rw [hc']
  exact_mod_cast sub_eq_zero.mp this.1

/-- If a non-real `c` satisfies `c ^ 2 - t c + d = 0` with real `t, d`, then `t = 2 Re c` and
`d = |c| ^ 2`. -/
private theorem coeffs_of_im_ne_zero {c : ℂ} {t d : ℝ} (h : c ^ 2 - t * c + d = 0)
    (him : c.im ≠ 0) : t = 2 * c.re ∧ d = normSq c := by
  have hre := congrArg Complex.re h
  have him' := congrArg Complex.im h
  simp only [pow_two, sub_re, add_re, mul_re, ofReal_re, ofReal_im, sub_im, add_im, mul_im,
    zero_re, zero_im] at hre him'
  have ht : t = 2 * c.re := by
    have : (2 * c.re - t) * c.im = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_right him]
  refine ⟨ht, ?_⟩
  rw [normSq_apply]
  subst ht
  nlinarith

/-- A non-real multiplier `c` of `Λ` has `|c| ^ 2` a positive integer and `2 Re c` an integer. -/
private theorem normSq_and_two_re_of_im_ne_zero {L : PeriodPair} {c : ℂ}
    (hc : c • (L.lattice : Set ℂ) = L.lattice) (him : c.im ≠ 0) :
    ∃ t d : ℤ, (t : ℝ) = 2 * c.re ∧ (d : ℝ) = normSq c := by
  obtain ⟨t, d, h⟩ := exists_quadratic hc
  have := coeffs_of_im_ne_zero (t := t) (d := d) (by exact_mod_cast h) him
  exact ⟨t, d, this⟩

/-- **The multipliers of a lattice.** Let `Λ` be the lattice of a period pair. If `c • Λ = Λ`,
then `c = 1`, `c = -1`, `c ^ 2 = -1`, `c ^ 2 = c - 1` or `c ^ 2 = -c - 1`. -/
theorem eq_one_or_eq_neg_one_or_sq_eq_of_smul_lattice_eq {L : PeriodPair} {c : ℂ}
    (hc : c • (L.lattice : Set ℂ) = L.lattice) :
    c = 1 ∨ c = -1 ∨ c ^ 2 = -1 ∨ c ^ 2 = c - 1 ∨ c ^ 2 = -c - 1 := by
  have hc0 := ne_zero_of_smul_lattice_eq hc
  by_cases him : c.im = 0
  · obtain ⟨m, rfl⟩ := exists_int_of_im_eq_zero hc him
    obtain ⟨k, hk⟩ := exists_int_of_im_eq_zero (inv_smul_lattice_eq hc) (by simp [him])
    have hmk : (m : ℂ) * k = 1 := by rw [← hk]; field_simp
    have hmk' : m * k = 1 := by exact_mod_cast hmk
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hmk' with h | h <;> simp [h]
  · obtain ⟨t, d, ht, hd⟩ := normSq_and_two_re_of_im_ne_zero hc him
    obtain ⟨t', d', -, hd'⟩ := normSq_and_two_re_of_im_ne_zero (inv_smul_lattice_eq hc)
      (by simp [him, normSq_pos.mpr hc0 |>.ne'])
    have hprod : (d : ℝ) * d' = 1 := by
      rw [hd, hd', map_inv₀, mul_inv_cancel₀ (normSq_pos.mpr hc0).ne']
    have hdpos : 0 < d := by exact_mod_cast hd ▸ normSq_pos.mpr hc0
    have hdd : d * d' = 1 := by exact_mod_cast hprod
    have hd1 : d = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hdd with h | h
      · exact h
      · omega
    have hn : normSq c = 1 := by rw [← hd, hd1]; simp
    have hre : c.re ^ 2 < 1 := by
      rw [normSq_apply] at hn
      have : 0 < c.im * c.im := mul_self_pos.mpr him
      nlinarith
    have ht2 : (t : ℝ) ^ 2 < 4 := by rw [ht]; nlinarith
    have htb : t ^ 2 < 4 := by exact_mod_cast ht2
    have htr : -1 ≤ t ∧ t ≤ 1 := by
      constructor <;> nlinarith
    have hquad : c ^ 2 - (t : ℂ) * c + 1 = 0 := by
      have h := coeffs_of_im_ne_zero (c := c) (t := 2 * c.re) (d := normSq c) ?_ him
      · obtain ⟨t₀, d₀, h₀⟩ := exists_quadratic hc
        have hh := coeffs_of_im_ne_zero (t := t₀) (d := d₀) (by exact_mod_cast h₀) him
        have ht₀ : (t₀ : ℝ) = t := by rw [hh.1, ht]
        have hd₀ : (d₀ : ℝ) = 1 := by rw [hh.2, hn]
        have ht₀' : (t₀ : ℂ) = t := by exact_mod_cast ht₀
        have hd₀' : (d₀ : ℂ) = 1 := by exact_mod_cast hd₀
        rw [← ht₀', ← hd₀']
        exact h₀
      · apply Complex.ext <;> simp [pow_two, normSq_apply] <;> ring
    obtain ⟨h1, h2⟩ := htr
    interval_cases t
    · right; right; right; right; linear_combination hquad
    · right; right; left; linear_combination hquad
    · right; right; right; left; linear_combination hquad

/-- **Multipliers are roots of unity.** Let `Λ` be the lattice of a period pair. If `c • Λ = Λ`,
then `c ^ 4 = 1` or `c ^ 6 = 1`. -/
theorem pow_four_eq_one_or_pow_six_eq_one_of_smul_lattice_eq {L : PeriodPair} {c : ℂ}
    (hc : c • (L.lattice : Set ℂ) = L.lattice) : c ^ 4 = 1 ∨ c ^ 6 = 1 := by
  rcases eq_one_or_eq_neg_one_or_sq_eq_of_smul_lattice_eq hc with h | h | h | h | h
  · left; simp [h]
  · left; simp [h]; norm_num
  · left; linear_combination (c ^ 2 - 1) * h
  · right; linear_combination (c ^ 4 + c ^ 3 - c - 1) * h
  · right; linear_combination (c ^ 4 - c ^ 3 + c - 1) * h

/-! ### Recognising square and hexagonal lattices -/

/-- The lattice `Λ` of a period pair has a nonzero vector `ℓ` of minimal norm: `‖ℓ‖ ≤ ‖x‖` for
every nonzero `x ∈ Λ`. -/
theorem exists_mem_lattice_ne_zero_forall_norm_le (L : PeriodPair) :
    ∃ ℓ ∈ L.lattice, ℓ ≠ 0 ∧ ∀ x ∈ L.lattice, x ≠ 0 → ‖ℓ‖ ≤ ‖x‖ := by
  set S := (Metric.closedBall (0 : ℂ) ‖L.ω₁‖ ∩ (L.lattice : Set ℂ)) \ {0}
  have hd : DiscreteTopology (L.lattice : Set ℂ) := inferInstanceAs (DiscreteTopology L.lattice)
  have hfin : S.Finite := (Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
    Metric.isBounded_closedBall L.isClosed_lattice).sdiff
  have hne : S.Nonempty :=
    ⟨L.ω₁, ⟨⟨by simp, L.ω₁_mem_lattice⟩, L.ω₁_ne_zero⟩⟩
  obtain ⟨ℓ, ⟨⟨hℓb, hℓL⟩, hℓ0⟩, hmin⟩ := exists_min_image S (‖·‖) hfin hne
  refine ⟨ℓ, hℓL, hℓ0, fun x hx hx0 => ?_⟩
  by_cases hxb : ‖x‖ ≤ ‖L.ω₁‖
  · exact hmin x ⟨⟨by simpa using hxb, hx⟩, hx0⟩
  · simp only [Metric.mem_closedBall, dist_zero_right] at hℓb
    linarith

/-- Let `u` be a complex number with `|u| = 1`, `Im u ≠ 0` and `|2 Re u| ≤ 1`, with `u Λ ⊆ Λ`. If
`ℓ` is a nonzero vector of `Λ` of minimal norm, then `Λ = ℓ (ℤ + ℤu)`. -/
private theorem lattice_eq_smul_ofTau {L : PeriodPair} {u : ℂ} (hu : normSq u = 1)
    (him : u.im ≠ 0) (hre : |2 * u.re| ≤ 1) (hmul : ∀ z ∈ L.lattice, u * z ∈ L.lattice)
    {ℓ : ℂ} (hℓ : ℓ ∈ L.lattice) (hℓ0 : ℓ ≠ 0)
    (hmin : ∀ x ∈ L.lattice, x ≠ 0 → ‖ℓ‖ ≤ ‖x‖) :
    (L.lattice : Set ℂ) = ℓ • ((ofTau u him).lattice : Set ℂ) := by
  have huℓ : u * ℓ ∈ L.lattice := hmul ℓ hℓ
  ext x
  constructor
  · intro hx
    set w := x / ℓ
    set b := w.im / u.im
    set a := w.re - b * u.re
    have hw : w = (a : ℂ) + (b : ℂ) * u := by
      apply Complex.ext <;> simp [a, b]
      field_simp
    set m := round a
    set n := round b
    set y := x - m * ℓ - n * (u * ℓ)
    have hy : y ∈ L.lattice := by
      refine sub_mem (sub_mem hx ?_) ?_
      · exact by simpa [zsmul_eq_mul] using zsmul_mem hℓ m
      · exact by simpa [zsmul_eq_mul] using zsmul_mem huℓ n
    have hxw : x = w * ℓ := by simp [w, hℓ0]
    have hyw : y = (((a - m : ℝ) : ℂ) + ((b - n : ℝ) : ℂ) * u) * ℓ := by
      simp only [y, hxw, hw]
      push_cast
      ring
    have hs := abs_sub_round a
    have ht := abs_sub_round b
    have hnorm : normSq (((a - m : ℝ) : ℂ) + ((b - n : ℝ) : ℂ) * u) < 1 := by
      set s := a - m
      set t := b - n
      have hexp : normSq ((s : ℂ) + (t : ℂ) * u) = s ^ 2 + 2 * s * t * u.re + t ^ 2 := by
        rw [normSq_apply] at hu ⊢
        simp
        nlinarith [hu]
      rw [hexp]
      have hst : |2 * s * t * u.re| ≤ |s| * |t| := by
        rw [show 2 * s * t * u.re = s * t * (2 * u.re) by ring, abs_mul, abs_mul]
        exact mul_le_of_le_one_right (by positivity) hre
      have hs2 : s ^ 2 ≤ 1 / 4 := by
        rw [← sq_abs]; nlinarith [abs_nonneg s]
      have ht2 : t ^ 2 ≤ 1 / 4 := by
        rw [← sq_abs]; nlinarith [abs_nonneg t]
      have hst' : |s| * |t| ≤ 1 / 4 := by nlinarith [abs_nonneg s, abs_nonneg t]
      linarith [le_abs_self (2 * s * t * u.re)]
    by_cases hy0 : y = 0
    · refine ⟨m * 1 + n * u, mem_lattice.mpr ⟨m, n, rfl⟩, ?_⟩
      change ℓ * _ = x
      linear_combination -hy0
    · exfalso
      have hle := hmin y hy hy0
      rw [hyw, norm_mul] at hle
      have h1 : ‖((a - m : ℝ) : ℂ) + ((b - n : ℝ) : ℂ) * u‖ < 1 := by
        rw [Complex.normSq_eq_norm_sq] at hnorm
        nlinarith [norm_nonneg (((a - m : ℝ) : ℂ) + ((b - n : ℝ) : ℂ) * u)]
      have hℓpos : 0 < ‖ℓ‖ := norm_pos_iff.mpr hℓ0
      nlinarith
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨m, n, rfl⟩ := mem_lattice.mp hz
    change ℓ * (m * 1 + n * u) ∈ L.lattice
    rw [show ℓ * (m * 1 + n * u) = m * ℓ + n * (u * ℓ) by ring]
    exact add_mem (by simpa [zsmul_eq_mul] using zsmul_mem hℓ m)
      (by simpa [zsmul_eq_mul] using zsmul_mem huℓ n)

/-- If `u Λ ⊆ Λ` for `u` with `|u| = 1`, `Im u ≠ 0` and `|2 Re u| ≤ 1`, then `L` is homothetic to
`(1, u)`. -/
private theorem isHomothetic_ofTau_of_mul_mem {L : PeriodPair} {u : ℂ} (hu : normSq u = 1)
    (him : u.im ≠ 0) (hre : |2 * u.re| ≤ 1) (hmul : ∀ z ∈ L.lattice, u * z ∈ L.lattice) :
    L.IsHomothetic (ofTau u him) := by
  obtain ⟨ℓ, hℓ, hℓ0, hmin⟩ := L.exists_mem_lattice_ne_zero_forall_norm_le
  have h := lattice_eq_smul_ofTau hu him hre hmul hℓ hℓ0 hmin
  exact IsHomothetic.symm ⟨ℓ, hℓ0, h⟩

/-- Let `Λ` be the lattice of a period pair. If `c • Λ = Λ` and `(c - u) * (c * u - 1) = 0`, that
is `c = u` or `c * u = 1`, then `u • Λ = Λ`. -/
private theorem smul_lattice_eq_of_eq_or_inv_eq {L : PeriodPair} {c u : ℂ}
    (hc : c • (L.lattice : Set ℂ) = L.lattice) (h : (c - u) * (c * u - 1) = 0) :
    u • (L.lattice : Set ℂ) = L.lattice := by
  rcases mul_eq_zero.mp h with h | h
  · rwa [← sub_eq_zero.mp h]
  · rw [← inv_eq_of_mul_eq_one_right (sub_eq_zero.mp h)]
    exact inv_smul_lattice_eq hc

/-- **Recognising square lattices.** Let `L` be a period pair with lattice `Λ`. If `c • Λ = Λ`
for some `c` with `c ^ 2 = -1`, then `L` is square: it is homothetic to `(1, i)`. -/
theorem isHomothetic_square_of_smul_lattice_eq {L : PeriodPair} {c : ℂ}
    (hc : c • (L.lattice : Set ℂ) = L.lattice) (hc2 : c ^ 2 = -1) :
    L.IsHomothetic square := by
  have hI : I • (L.lattice : Set ℂ) = L.lattice :=
    smul_lattice_eq_of_eq_or_inv_eq hc (by linear_combination I * hc2 - c * I_sq)
  exact isHomothetic_ofTau_of_mul_mem (by simp) (by simp) (by simp)
    fun z hz => mul_mem_of_smul_lattice_eq hI hz

/-- **Recognising hexagonal lattices.** Let `L` be a period pair with lattice `Λ`. If `c • Λ = Λ`
for some `c` with `c ^ 2 = c - 1` or `c ^ 2 = -c - 1`, then `L` is hexagonal: it is
homothetic to `(1, e^{πi/3})`. -/
theorem isHomothetic_hexagonal_of_smul_lattice_eq {L : PeriodPair} {c : ℂ}
    (hc : c • (L.lattice : Set ℂ) = L.lattice) (hc2 : c ^ 2 = c - 1 ∨ c ^ 2 = -c - 1) :
    L.IsHomothetic hexagonal := by
  have hρ2 := exp_pi_div_three_mul_I_sq
  -- Reduce to a multiplier `c` with `c ^ 2 = c - 1`.
  obtain ⟨c, hc, hc2⟩ : ∃ c : ℂ, c • (L.lattice : Set ℂ) = L.lattice ∧ c ^ 2 = c - 1 := by
    rcases hc2 with h | h
    · exact ⟨c, hc, h⟩
    · refine ⟨-c, ?_, by linear_combination h⟩
      rw [neg_eq_neg_one_mul]
      exact mul_smul_lattice_eq L.neg_one_smul_lattice_eq hc
  have hρ : exp (π / 3 * I) • (L.lattice : Set ℂ) = L.lattice :=
    smul_lattice_eq_of_eq_or_inv_eq hc (by linear_combination exp (π / 3 * I) * hc2 - c * hρ2)
  have hn : normSq (exp (π / 3 * I)) = 1 := by
    rw [normSq_apply, re_exp_pi_div_three_mul_I, im_exp_pi_div_three_mul_I]
    nlinarith [sqrt_three_sq]
  have hre : |2 * (exp (π / 3 * I)).re| ≤ 1 := by rw [re_exp_pi_div_three_mul_I]; norm_num
  exact isHomothetic_ofTau_of_mul_mem hn im_exp_pi_div_three_mul_I_ne_zero hre
    fun z hz => mul_mem_of_smul_lattice_eq hρ hz

/-! ### The multipliers of the square and hexagonal lattices -/

/-- Let `Λ` be the lattice of a period pair `(ω₁, ω₂)`. If `c * ω₁ ∈ Λ` and `c * ω₂ ∈ Λ`, then
`c * z ∈ Λ` for every `z ∈ Λ`. -/
private theorem mul_mem_of_mul_ω₁_mem_of_mul_ω₂_mem {L : PeriodPair} {c : ℂ}
    (h₁ : c * L.ω₁ ∈ L.lattice) (h₂ : c * L.ω₂ ∈ L.lattice) :
    ∀ z ∈ L.lattice, c * z ∈ L.lattice := by
  have h := (Submodule.image_span_subset (LinearMap.mulLeft ℤ c) {L.ω₁, L.ω₂} L.lattice).mpr
    (by simpa only [Set.forall_mem_insert, Set.forall_mem_singleton, LinearMap.mulLeft_apply]
      using And.intro h₁ h₂)
  exact fun z hz => Set.image_subset_iff.mp h hz

/-- `i` is a multiplier of the Gaussian lattice `ℤ + ℤi`: `i • (ℤ + ℤi) = ℤ + ℤi`. -/
theorem I_smul_square_lattice : I • (square.lattice : Set ℂ) = square.lattice := by
  refine smul_lattice_eq_of_mul_mem_of_inv_mul_mem I_ne_zero
    (mul_mem_of_mul_ω₁_mem_of_mul_ω₂_mem ?_ ?_) (mul_mem_of_mul_ω₁_mem_of_mul_ω₂_mem ?_ ?_)
  · exact mem_lattice.mpr ⟨0, 1, by simp⟩
  · exact mem_lattice.mpr ⟨-1, 0, by simp⟩
  · exact mem_lattice.mpr ⟨0, -1, by simp⟩
  · exact mem_lattice.mpr ⟨1, 0, by simp⟩

/-- `ρ = e^{πi/3}` is a multiplier of the hexagonal lattice `ℤ + ℤρ`: `ρ • (ℤ + ℤρ) = ℤ + ℤρ`. -/
theorem exp_pi_div_three_mul_I_smul_hexagonal_lattice :
    exp (π / 3 * I) • (hexagonal.lattice : Set ℂ) = hexagonal.lattice := by
  have hρ2 := exp_pi_div_three_mul_I_sq
  have hρ0 : exp (π / 3 * I) ≠ 0 := Complex.exp_ne_zero _
  have hinv : (exp (π / 3 * I))⁻¹ = 1 - exp (π / 3 * I) := by
    rw [inv_eq_of_mul_eq_one_right]
    linear_combination -hρ2
  refine smul_lattice_eq_of_mul_mem_of_inv_mul_mem hρ0
    (mul_mem_of_mul_ω₁_mem_of_mul_ω₂_mem ?_ ?_) (mul_mem_of_mul_ω₁_mem_of_mul_ω₂_mem ?_ ?_)
  · exact mem_lattice.mpr ⟨0, 1, by simp⟩
  · exact mem_lattice.mpr ⟨-1, 1, by simp; linear_combination -hρ2⟩
  · exact mem_lattice.mpr ⟨1, -1, by simp [hinv]; ring⟩
  · exact mem_lattice.mpr ⟨1, 0, by simp [hρ0]⟩

/-- Let `L` be a square period pair (homothetic to `(1, i)`) with lattice `Λ`. If `c ^ 4 = 1`,
then `c • Λ = Λ`. -/
theorem smul_lattice_eq_of_isHomothetic_square {L : PeriodPair} (hL : L.IsHomothetic square)
    {c : ℂ} (hc : c ^ 4 = 1) : c • (L.lattice : Set ℂ) = L.lattice := by
  obtain ⟨i, -, rfl⟩ := Complex.isPrimitiveRoot_I.eq_pow_of_pow_eq_one hc
  exact (hL.smul_lattice_eq_iff _).mpr (pow_smul_lattice_eq I_smul_square_lattice i)

/-- Let `L` be a hexagonal period pair (homothetic to `(1, e^{πi/3})`) with lattice `Λ`. If
`c ^ 6 = 1`, then `c • Λ = Λ`. -/
theorem smul_lattice_eq_of_isHomothetic_hexagonal {L : PeriodPair}
    (hL : L.IsHomothetic hexagonal) {c : ℂ} (hc : c ^ 6 = 1) :
    c • (L.lattice : Set ℂ) = L.lattice := by
  obtain ⟨i, -, rfl⟩ := isPrimitiveRoot_exp_pi_div_three_mul_I.eq_pow_of_pow_eq_one hc
  exact (hL.smul_lattice_eq_iff _).mpr
    (pow_smul_lattice_eq exp_pi_div_three_mul_I_smul_hexagonal_lattice i)

/-- **Square and hexagonal lattices are not homothetic.** The period pairs `(1, i)` and
`(1, e^{πi/3})` are not homothetic. -/
theorem not_isHomothetic_square_hexagonal : ¬ square.IsHomothetic hexagonal := by
  intro h
  have hI : I • (hexagonal.lattice : Set ℂ) = hexagonal.lattice :=
    (h.smul_lattice_eq_iff I).mp I_smul_square_lattice
  have hprod := mul_smul_lattice_eq hI exp_pi_div_three_mul_I_smul_hexagonal_lattice
  have hprim := isPrimitiveRoot_exp_pi_div_three_mul_I
  rcases pow_four_eq_one_or_pow_six_eq_one_of_smul_lattice_eq hprod with h4 | h6
  · rw [mul_pow, I_pow_four, one_mul] at h4
    exact hprim.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num) h4
  · rw [mul_pow, hprim.pow_eq_one, mul_one, show (6 : ℕ) = 2 * 3 from rfl, pow_mul, I_sq] at h6
    norm_num at h6

/-! ### The classification -/

/-- **Units of a lattice in `ℂ`.** For a period pair `L` with lattice `Λ` and `c ∈ ℂ`, `c • Λ = Λ`
if and only if `c = 1`, or `c = -1`, or `L` is square (homothetic to `(1, i)`) and `c ^ 4 = 1`, or
`L` is hexagonal (homothetic to `(1, e^{πi/3})`) and `c ^ 6 = 1`. -/
theorem smul_lattice_eq_self_iff {L : PeriodPair} {c : ℂ} :
    c • (L.lattice : Set ℂ) = L.lattice ↔ c = 1 ∨ c = -1 ∨ (L.IsHomothetic square ∧ c ^ 4 = 1) ∨
      (L.IsHomothetic hexagonal ∧ c ^ 6 = 1) := by
  constructor
  · intro hc
    rcases eq_one_or_eq_neg_one_or_sq_eq_of_smul_lattice_eq hc with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨isHomothetic_square_of_smul_lattice_eq hc h,
        by linear_combination (c ^ 2 - 1) * h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨isHomothetic_hexagonal_of_smul_lattice_eq hc (Or.inl h),
        by linear_combination (c ^ 4 + c ^ 3 - c - 1) * h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨isHomothetic_hexagonal_of_smul_lattice_eq hc (Or.inr h),
        by linear_combination (c ^ 4 - c ^ 3 + c - 1) * h⟩))
  · rintro (rfl | rfl | ⟨hL, hc⟩ | ⟨hL, hc⟩)
    · simp
    · exact L.neg_one_smul_lattice_eq
    · exact smul_lattice_eq_of_isHomothetic_square hL hc
    · exact smul_lattice_eq_of_isHomothetic_hexagonal hL hc

/-- Let `L` be a square period pair (homothetic to `(1, i)`) with lattice `Λ`. The multipliers of
`Λ` are exactly the fourth roots of unity: `c • Λ = Λ` if and only if `c ^ 4 = 1`. -/
theorem smul_lattice_eq_self_iff_of_isHomothetic_square {L : PeriodPair}
    (hL : L.IsHomothetic square) {c : ℂ} : c • (L.lattice : Set ℂ) = L.lattice ↔ c ^ 4 = 1 := by
  refine ⟨fun hc => ?_, smul_lattice_eq_of_isHomothetic_square hL⟩
  rcases smul_lattice_eq_self_iff.mp hc with rfl | rfl | ⟨-, h⟩ | ⟨hL', -⟩
  · simp
  · norm_num
  · exact h
  · exact absurd (hL.symm.trans hL') not_isHomothetic_square_hexagonal

/-- Let `L` be a hexagonal period pair (homothetic to `(1, e^{πi/3})`) with lattice `Λ`. The
multipliers of `Λ` are exactly the sixth roots of unity: `c • Λ = Λ` if and only if
`c ^ 6 = 1`. -/
theorem smul_lattice_eq_self_iff_of_isHomothetic_hexagonal {L : PeriodPair}
    (hL : L.IsHomothetic hexagonal) {c : ℂ} : c • (L.lattice : Set ℂ) = L.lattice ↔ c ^ 6 = 1 := by
  refine ⟨fun hc => ?_, smul_lattice_eq_of_isHomothetic_hexagonal hL⟩
  rcases smul_lattice_eq_self_iff.mp hc with rfl | rfl | ⟨hL', -⟩ | ⟨-, h⟩
  · simp
  · norm_num
  · exact absurd (hL'.symm.trans hL) not_isHomothetic_square_hexagonal
  · exact h

/-- Let `L` be a period pair with lattice `Λ` that is neither square nor hexagonal (homothetic to
neither `(1, i)` nor `(1, e^{πi/3})`). Then `c • Λ = Λ` if and only if `c = 1` or `c = -1`. -/
theorem smul_lattice_eq_self_iff_of_not_isHomothetic {L : PeriodPair}
    (hs : ¬ L.IsHomothetic square) (hh : ¬ L.IsHomothetic hexagonal) {c : ℂ} :
    c • (L.lattice : Set ℂ) = L.lattice ↔ c = 1 ∨ c = -1 := by
  rw [smul_lattice_eq_self_iff]
  tauto

end PeriodPair
