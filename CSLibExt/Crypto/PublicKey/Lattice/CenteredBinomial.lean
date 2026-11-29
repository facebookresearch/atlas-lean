/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Probability.PMF
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Probability.Moments.Variance

import Mathlib.Data.Finset.Sum
import MathlibExt.Probability.Distributions.BinomialMoments

/-!
# The centered binomial distribution

For positive `η`, `centeredBinomial η` is the integer law obtained by subtracting the number of
ones in the second block of `η` fair bits from the number in the first. Each block is represented
by the set of indices whose bits are one. Complementing the second block shows that this law is
`Bin(2η, 1/2)` translated by `-η`. Its support is exactly `[-η, η]`, it is symmetric, and its real
variance is `η / 2`.

For positive degree `n` and nonzero modulus `q`, the `n` coefficients of the degree-`< n`
representative in `ℤ_q[X]/(X^n + 1)` are indexed by `Fin n`. The joint mass factors into the
individual masses after reduction modulo `q`. If `2η < q`, the centered representative recovers
any integer in the support, so reduction does not change the sampled integers after lifting.

## References

* Roberto Avanzi, Joppe Bos, Léo Ducas, Eike Kiltz, Tancrède Lepoint, Vadim Lyubashevsky,
  John M. Schanck, Peter Schwabe, Gregor Seiler, Damien Stehlé, *CRYSTALS-Kyber: Algorithm
  Specifications And Supporting Documentation (version 3.02)*, 4 August 2021, §1.1,
  “Modular reductions” (p. 4) and “Sampling from a binomial distribution,” Algorithm 2 (p. 7).
* National Institute of Standards and Technology, *Module-Lattice-Based Key-Encapsulation
  Mechanism Standard*, FIPS 203 (2024), §4.2.2, Algorithm 8 (p. 23).
-/

public section

open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply uniformOfFintype_map_equiv)
open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory unitInterval

namespace Cslib.Crypto.PublicKey.Lattice

local notation "CoinBlocks" η => Finset (Fin η) × Finset (Fin η)

/-- **The centered binomial distribution.** For a positive integer `η`, this is the law on `ℤ`
of the first block's number of ones minus the second block's number of ones, given two independent
blocks of `η` fair bits each. A block is encoded by the subset of `Fin η` on which its bits are
one; the uniform draw of the pair supplies exactly `2η` bits. See the definition of `Bη` in
CRYSTALS-Kyber v3.02, §1.1, p. 7, and the coefficient step in FIPS 203, §4.2.2, Algorithm 8. -/
@[expose] noncomputable def centeredBinomial (η : ℕ+) : PMF ℤ :=
  (uniformOfFintype (CoinBlocks (η : ℕ))).map fun b => (b.1.card : ℤ) - b.2.card

private noncomputable def half : I := ⟨1 / 2, by norm_num⟩

private lemma binomial_half_singleton (m k : ℕ) :
    Bin(m, half) {k} = (m.choose k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ m := by
  rw [binomial_singleton]
  simp only [half, Subtype.coe_mk, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc]
  by_cases h : k ≤ m
  · rw [← pow_add, Nat.add_sub_of_le h, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num [div_eq_mul_inv]
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

private lemma uniform_finset_card_eq_binomial (ι : Type) [Fintype ι] :
    (uniformOfFintype (Finset ι)).map Finset.card = Bin(Fintype.card ι, half).toPMF := by
  classical
  ext k
  rw [Measure.toPMF_apply, binomial_half_singleton, PMF.map_apply, tsum_fintype]
  simp only [uniformOfFintype_apply, Fintype.card_finset, eq_comm (a := k)]
  rw [← Finset.sum_filter, Finset.sum_const, Finset.univ_filter_card_eq,
    Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.inv_pow]

private def complementSecond (m : ℕ) : (CoinBlocks m) ≃ Finset (Fin m ⊕ Fin m) :=
  let c : Equiv.Perm (Finset (Fin m)) := (show Function.Involutive (compl :
    Finset (Fin m) → Finset (Fin m)) from compl_compl).toPerm
  (Equiv.prodCongr (Equiv.refl _) c).trans Finset.sumEquiv.symm.toEquiv

private lemma centeredBinomial_eq_map_binomial (η : ℕ+) :
    centeredBinomial η = (Bin(2 * (η : ℕ), half).toPMF).map
      (fun k : ℕ => (k : ℤ) - η) := by
  have hcard : Fintype.card (Fin (η : ℕ) ⊕ Fin (η : ℕ)) = 2 * (η : ℕ) := by simp [two_mul]
  rw [← hcard, ← uniform_finset_card_eq_binomial, ← uniformOfFintype_map_equiv (complementSecond η),
    PMF.map_comp, PMF.map_comp, centeredBinomial]
  congr 1
  funext b
  change (b.1.card : ℤ) - b.2.card = ((b.1.disjSum b.2ᶜ).card : ℤ) - η
  rw [Finset.card_disjSum, Finset.card_compl, Fintype.card_fin]
  have hb := Finset.card_le_univ b.2
  rw [Fintype.card_fin] at hb
  omega

/-- **Point masses of the centered binomial law.** For positive `η` and integer `z ≥ -η`,
the mass at `z` is `choose(2η, z + η) / 2^(2η)` (zero when `z + η > 2η`). Below `-η` it is zero.
The binomial coefficient uses the natural index `(z + η).toNat` only in the first branch. -/
theorem centeredBinomial_apply (η : ℕ+) (z : ℤ) :
    centeredBinomial η z = if -(η : ℤ) ≤ z then
      ((2 * (η : ℕ)).choose (z + η).toNat : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (2 * (η : ℕ)) else 0 := by
  classical
  rw [centeredBinomial_eq_map_binomial, PMF.map_apply]
  split_ifs with hz
  · rw [tsum_eq_single (z + η).toNat]
    · rw [ite_eq_left (by omega), Measure.toPMF_apply, binomial_half_singleton]
    · intro k hk
      exact ite_eq_right (by omega)
  · simp only [show ∀ k : ℕ, z ≠ (k : ℤ) - η from fun k => by omega, ite_false, tsum_zero]

/-- **Support of the centered binomial law.** For positive `η`, an integer has nonzero mass
exactly when it lies in the closed interval `[-η, η]`. -/
theorem support_centeredBinomial (η : ℕ+) :
    (centeredBinomial η).support = Set.Icc (-(η : ℤ)) (η : ℤ) := by
  ext z
  rw [PMF.mem_support_iff, centeredBinomial_apply, Set.mem_Icc]
  by_cases hz : -(η : ℤ) ≤ z
  · have hpow : (2 : ℝ≥0∞)⁻¹ ^ (2 * (η : ℕ)) ≠ 0 := by simp
    rw [ite_eq_left hz, mul_ne_zero_iff, and_iff_left hpow, Nat.cast_ne_zero,
      Nat.choose_ne_zero_iff, and_iff_right hz]
    omega
  · simp [hz]

/-- **Symmetry of the centered binomial law.** For positive `η` and any integer `z`,
`z` and `-z` have the same mass under `centeredBinomial η`. -/
theorem centeredBinomial_neg (η : ℕ+) (z : ℤ) : centeredBinomial η (-z) = centeredBinomial η z := by
  by_cases hz : z ∈ (centeredBinomial η).support
  · rw [support_centeredBinomial] at hz
    have hbounds : -(η : ℤ) ≤ z ∧ z ≤ (η : ℤ) := hz
    have hk : (z + η).toNat ≤ 2 * (η : ℕ) := by omega
    rw [centeredBinomial_apply, centeredBinomial_apply, ite_eq_left (by omega),
      ite_eq_left (by omega : -(η : ℤ) ≤ z),
      show (-z + η).toNat = 2 * (η : ℕ) - (z + η).toNat by omega, Nat.choose_symm hk]
  · have hn : -z ∉ (centeredBinomial η).support := by
      rw [support_centeredBinomial, Set.mem_Icc] at hz ⊢
      omega
    rw [PMF.mem_support_iff, not_not] at hz hn
    rw [hz, hn]

/-- **Real variance of the centered binomial law.** For positive `η`, the real-valued integer
cast under `centeredBinomial η` has variance `η / 2`. -/
theorem variance_centeredBinomial (η : ℕ+) :
    Var[(fun z : ℤ => (z : ℝ)); (centeredBinomial η).toMeasure] = (η : ℝ) / 2 := by
  rw [centeredBinomial_eq_map_binomial, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
    Measure.toPMF_toMeasure, variance_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable]
  have hcast : (fun z : ℤ => (z : ℝ)) ∘ (fun k : ℕ => (k : ℤ) - η) =
      fun k : ℕ => (k : ℝ) - (η : ℝ) := by
    funext k
    simp
  rw [hcast, variance_sub_const (X := fun k : ℕ => (k : ℝ))
    Measurable.of_discrete.aestronglyMeasurable,
    ← variance_id_map Measurable.of_discrete.aemeasurable, variance_id_map_cast_binomial]
  simp [half]
  ring

/-- **Joint coefficient masses.** For positive `n` and `η` and nonzero modulus `q`, take a uniform
array of `n` pairs of `η`-bit blocks (each encoded by the subset of indices with bit one). Reduce
each signed difference of counts modulo `q`. The mass at a residue vector `x : Fin n → ZMod q`
is the product of the reduced `centeredBinomial η` masses at its coordinates. This models the
coefficient sampling step of FIPS 203, §4.2.2, Algorithm 8, on residue vectors only: the theorem
neither identifies them with elements of `ℤ_q[X]/(X^n + 1)` nor formalizes quotient-ring
operations. -/
theorem centeredBinomial_coefficients_apply (n η : ℕ+) (q : ℕ) [NeZero q]
    (x : Fin (n : ℕ) → ZMod q) :
    ((uniformOfFintype (Fin (n : ℕ) → CoinBlocks (η : ℕ))).map (fun b i =>
      (↑((b i).1.card - ((b i).2.card : ℤ)) : ZMod q))) x =
      ∏ i, ((centeredBinomial η).map (fun z : ℤ => (z : ZMod q))) (x i) := by
  classical
  simp only [centeredBinomial, PMF.map_comp, PMF.map_apply, tsum_fintype, uniformOfFintype_apply,
    Function.comp_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : ∀ i, x i = (((b i).1.card : ℤ) - (b i).2.card : ℤ)
  · simp only [ite_eq_left (funext hb), ite_eq_left (hb _), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]
  · rw [ite_eq_right (fun h => hb (congrFun h))]
    push Not at hb
    obtain ⟨i, hi⟩ := hb
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

/-- **Centered lifting without wraparound.** If `η` is positive, `q` is nonzero, `2η < q`,
and `z` is in the support of `centeredBinomial η`, the centered representative of `z` reduced
modulo `q` is `z` itself. The representative is taken in `(-q/2, q/2]`, the convention of
CRYSTALS-Kyber v3.02, §1.1, “Modular reductions,” p. 4. -/
theorem valMinAbs_intCast_of_mem_centeredBinomial_support {η : ℕ+} {q : ℕ} [NeZero q]
    (hq : 2 * (η : ℕ) < q) {z : ℤ} (hz : z ∈ (centeredBinomial η).support) :
    (z : ZMod q).valMinAbs = z := by
  rw [support_centeredBinomial] at hz
  have hz' : -(η : ℤ) ≤ z ∧ z ≤ (η : ℤ) := hz
  exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩

end Cslib.Crypto.PublicKey.Lattice
