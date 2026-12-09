/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.Kraus
public import MathlibExt.Quantum.PauliExpansion
public import QuantumInfo.Channels.Bundled
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar


/-!
# The Pauli twirl of a channel is a Pauli channel

The Pauli conjugation characters cancel unequal Pauli labels in a finite Kraus expansion.
Trace preservation normalizes the resulting nonnegative squared-norm weights.

## Main results

- `PhyslibExt.QuantumInformation.pauliTwirl_eq_pauliChannel`: the Pauli twirl of a channel
  with the given finite Kraus representation is the corresponding Pauli mixture on every matrix,
  and its weights are nonnegative and sum to one.

Source: C. Dankert, R. Cleve, J. Emerson and E. Livine, *Exact and approximate unitary 2-designs
and their application to fidelity estimation*, Phys. Rev. A 80 (2009), 012304,
arXiv:quant-ph/0606161. See equation (7), the `μ`-twirl, and the computation before equation (10):
the `P_n`-twirl of `X ↦ A X B` is `X ↦ ∑_a α_a β_a P_a X P_a`.
-/

@[expose] public section

open MathlibExt.Quantum.PauliExpansion MathlibExt.Quantum.PauliXZ
open scoped BigOperators Matrix

namespace PhyslibExt.QuantumInformation

private abbrev Label (n : ℕ) := (Fin n → ZMod 2) × (Fin n → ZMod 2)
private noncomputable abbrev pauli {n : ℕ} (p : Label n) := hermPauli p.1 p.2
private noncomputable abbrev coeff {n : ℕ}
    (A : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) (p : Label n) :=
  pauliCoeff A p.1 p.2
private theorem sign_two (x : ZMod 2) : ZMod.stdAddChar x = (-1 : ℂ) ^ x.val := by
  have h : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
    rw [← Int.cast_one, ZMod.stdAddChar_coe]
    norm_num only [Int.cast_one, Nat.cast_ofNat]
    have he : 2 * (Real.pi : ℂ) * Complex.I * 1 / 2 = (Real.pi : ℂ) * Complex.I := by ring
    rw [he, Complex.exp_pi_mul_I]
  rcases (show ∀ y : ZMod 2, y = 0 ∨ y = 1 by decide) x with rfl | rfl
  · simp only [AddChar.map_zero_eq_one, ZMod.val_zero, pow_zero]
  · simp only [h, ZMod.val_one, pow_one]
private noncomputable def sympChar {n : ℕ} (p : Label n) : AddChar (Label n) ℂ where
  toFun q := ZMod.stdAddChar (q.2 ⬝ᵥ p.1 + p.2 ⬝ᵥ q.1)
  map_zero_eq_one' := by simp
  map_add_eq_mul' q r := by
    change ZMod.stdAddChar ((q.2 + r.2) ⬝ᵥ p.1 + p.2 ⬝ᵥ (q.1 + r.1)) = _
    rw [add_dotProduct, dotProduct_add]
    rw [← AddChar.map_add_eq_mul]
    congr 1
    abel
private theorem pauli_commute {n : ℕ} (p q : Label n) :
    pauli q * pauli p = sympChar p q • (pauli p * pauli q) := by
  have hs (x : ZMod 2) : ZMod.stdAddChar x * ZMod.stdAddChar x = 1 := by
    rw [← AddChar.map_add_eq_mul, CharTwo.add_self_eq_zero, AddChar.map_zero_eq_one]
  simp only [pauli, hermPauli, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    pauliXZ_mul]
  rw [add_comm q.1 p.1, add_comm q.2 p.2, ← sign_two, ← sign_two]
  unfold sympChar
  change _ = (ZMod.stdAddChar (q.2 ⬝ᵥ p.1 + p.2 ⬝ᵥ q.1) * _) • _
  rw [AddChar.map_add_eq_mul]
  congr 1
  linear_combination -(Complex.I ^ (∑ i, (p.1 i).val * (p.2 i).val) *
    Complex.I ^ (∑ i, (q.1 i).val * (q.2 i).val) *
    ZMod.stdAddChar (q.2 ⬝ᵥ p.1)) * hs (p.2 ⬝ᵥ q.1)
private theorem pauli_conj {n : ℕ} (p q : Label n) :
    pauli q * pauli p * pauli q = sympChar p q • pauli p := by
  rw [pauli_commute, Matrix.smul_mul, Matrix.mul_assoc, hermPauli_mul_self,
    Matrix.mul_one]
private theorem sympChar_zero_iff {n : ℕ} (p : Label n) :
    sympChar p = 0 ↔ p = 0 := by
  classical
  constructor
  · intro h
    have hv (q : Label n) : q.2 ⬝ᵥ p.1 + p.2 ⬝ᵥ q.1 = 0 := by
      apply ZMod.injective_stdAddChar
      simpa [sympChar] using congrArg (fun χ : AddChar (Label n) ℂ => χ q) h
    apply Prod.ext <;> funext i
    · simpa using hv (0, Pi.single i 1)
    · simpa using hv (Pi.single i 1, 0)
  · rintro rfl
    ext q
    simp [sympChar]
private theorem symp_orth {n : ℕ} (p p' : Label n) :
    (∑ q, sympChar p q * sympChar p' q) =
      if p = p' then (4 : ℂ) ^ n else 0 := by
  classical
  have hc : Fintype.card (Label n) = 4 ^ n := by
    simp [Label, Fintype.card_prod, ZMod.card, ← mul_pow]
  have hm (q : Label n) : sympChar p q * sympChar p' q = sympChar (p + p') q := by
    change ZMod.stdAddChar (_ + _) * ZMod.stdAddChar (_ + _) = _
    rw [← AddChar.map_add_eq_mul]
    change _ = ZMod.stdAddChar (q.2 ⬝ᵥ (p.1 + p'.1) + (p.2 + p'.2) ⬝ᵥ q.1)
    rw [dotProduct_add, add_dotProduct]
    congr 1
    abel
  simp_rw [hm]
  have he : p + p' = 0 ↔ p = p' := by
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
      funext_iff, Pi.add_apply, Pi.zero_apply, CharTwo.add_eq_zero]
  simp only [AddChar.sum_eq_ite, sympChar_zero_iff, he, hc]
  norm_cast
private theorem pauli_expansion {n : ℕ}
    (A : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
    ∑ p : Label n, coeff A p • pauli p = A := by
  simpa [Fintype.sum_prod_type] using sum_pauliCoeff_smul_hermPauli A
private theorem conjugate_expansion {n : ℕ}
    (A : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) (q : Label n) :
    pauli q * A * pauli q =
      ∑ p : Label n, (coeff A p * sympChar p q) • pauli p := by
  conv_lhs => rw [← pauli_expansion A]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  simp_rw [pauli_conj, smul_smul]
private theorem pair_twirl {n : ℕ}
    (A B ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
    (∑ q : Label n, (pauli q * A * pauli q) * ρ * (pauli q * B * pauli q)) =
      (4 : ℂ) ^ n • ∑ p : Label n, (coeff A p * coeff B p) • (pauli p * ρ * pauli p) := by
  classical
  conv_lhs =>
    simp only [conjugate_expansion, Finset.sum_mul, Finset.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hm (q p p' : Label n) :
      ((coeff B p' * sympChar p' q) * (coeff A p * sympChar p q)) •
          (pauli p * ρ * pauli p') =
        (coeff A p * coeff B p') •
          ((sympChar p q * sympChar p' q) • (pauli p * ρ * pauli p')) := by
    rw [smul_smul]
    congr 1
    ring
  simp_rw [hm]
  rw [Finset.sum_comm]
  apply Eq.trans (Finset.sum_congr rfl (fun p _ => Finset.sum_comm))
  simp_rw [← Finset.smul_sum, ← Finset.sum_smul, symp_orth]
  simp [ite_smul, smul_smul, Finset.smul_sum, mul_comm]
private theorem coeff_adjoint {n : ℕ}
    (A : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) (p : Label n) :
    coeff Aᴴ p = star (coeff A p) := by
  unfold coeff pauliCoeff
  change _ = (starRingEnd ℂ) (_ / _)
  rw [map_div₀]
  simp only [map_pow, map_ofNat]
  congr 1
  calc
    Matrix.trace (hermPauli p.1 p.2 * Aᴴ) =
        Matrix.trace ((hermPauli p.1 p.2 * A)ᴴ) := by
      rw [Matrix.conjTranspose_mul, hermPauli_isHermitian, Matrix.trace_mul_comm]
    _ = _ := Matrix.trace_conjTranspose _
private theorem kraus_twirl {n : ℕ} {r : Type*} [Fintype r]
    (A : r → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
    (∑ q : Label n, pauli q * CompletelyPositiveMap.krausLinearMap A
        (pauli q * ρ * pauli q) * pauli q) =
      (4 : ℂ) ^ n • ∑ p : Label n,
        ((∑ l, ‖coeff (A l) p‖ ^ 2 : ℝ) : ℂ) • (pauli p * ρ * pauli p) := by
  classical
  simp only [CompletelyPositiveMap.krausLinearMap_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hm (q : Label n) (l : r) :
      pauli q * (A l * (pauli q * ρ * pauli q) * (A l)ᴴ) * pauli q =
        (pauli q * A l * pauli q) * ρ * (pauli q * (A l)ᴴ * pauli q) := by
    simp only [Matrix.mul_assoc]
  simp_rw [hm, pair_twirl, coeff_adjoint, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  rw [← Finset.smul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_smul, Complex.ofReal_sum]
private theorem trace_conj {n : ℕ} (q : Label n)
    (ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
    Matrix.trace (pauli q * ρ * pauli q) = Matrix.trace ρ := by
  rw [Matrix.trace_mul_cycle, hermPauli_mul_self, Matrix.one_mul]
private theorem normalized_twirl {n : ℕ} {r : Type*} [Fintype r]
    (Λ : CPTPMap (Fin n → ZMod 2) (Fin n → ZMod 2))
    (A : r → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (hΛ : Λ.map = CompletelyPositiveMap.krausLinearMap A)
    (ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
    (1 / 4 ^ n : ℂ) • ∑ c, ∑ d,
        hermPauli c d * Λ.map (hermPauli c d * ρ * hermPauli c d) * hermPauli c d =
      ∑ a, ∑ b, ((∑ l, ‖pauliCoeff (A l) a b‖ ^ 2 : ℝ) : ℂ) •
        (hermPauli a b * ρ * hermPauli a b) := by
  have hne : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have h := kraus_twirl A ρ
  have ht := congrArg (fun M => (1 / 4 ^ n : ℂ) • M) h
  rw [smul_smul, one_div, inv_mul_cancel₀ hne, one_smul] at ht
  simpa only [Fintype.sum_prod_type, coeff, pauli, hΛ, one_div] using ht
private theorem weight_total {n : ℕ} {r : Type*} [Fintype r]
    (Λ : CPTPMap (Fin n → ZMod 2) (Fin n → ZMod 2))
    (A : r → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (hΛ : Λ.map = CompletelyPositiveMap.krausLinearMap A) :
    ∑ a, ∑ b, ∑ l, ‖pauliCoeff (A l) a b‖ ^ 2 = 1 := by
  classical
  have hcard : (Fintype.card (Fin n → ZMod 2) : ℂ) = (2 : ℂ) ^ n := by
    simp [ZMod.card]
  have htr : Matrix.trace (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) =
      (2 : ℂ) ^ n := by
    simpa only [Matrix.trace_one] using hcard
  have htp : Matrix.trace (Λ.map 1) =
      Matrix.trace (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) := Λ.TP 1
  have hleft : Matrix.trace ((1 / 4 ^ n : ℂ) • ∑ c, ∑ d,
      hermPauli c d * Λ.map (hermPauli c d * 1 * hermPauli c d) * hermPauli c d) =
        (2 : ℂ) ^ n := by
    simp only [Matrix.trace_smul, Matrix.trace_sum, Matrix.mul_one, hermPauli_mul_self]
    simp only [trace_conj (n := n) (_, _), htp, htr, smul_eq_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hcard]
    have hpow : (4 : ℂ) ^ n = (2 : ℂ) ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    rw [hpow]
    field_simp
  have hright : Matrix.trace (∑ a, ∑ b,
      ((∑ l, ‖pauliCoeff (A l) a b‖ ^ 2 : ℝ) : ℂ) •
        (hermPauli a b * (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) * hermPauli a b)) =
      ((∑ a, ∑ b, ∑ l, ‖pauliCoeff (A l) a b‖ ^ 2 : ℝ) : ℂ) * (2 : ℂ) ^ n := by
    simp only [Matrix.trace_sum, Matrix.trace_smul, Matrix.mul_one,
      hermPauli_mul_self, htr, smul_eq_mul, ← Finset.sum_mul, ← Complex.ofReal_sum]
  have ht := congrArg Matrix.trace (normalized_twirl Λ A hΛ 1)
  rw [hleft, hright] at ht
  have hne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hw : ((∑ a, ∑ b, ∑ l, ‖pauliCoeff (A l) a b‖ ^ 2 : ℝ) : ℂ) = 1 := by
    apply mul_right_cancel₀ hne
    simpa only [one_mul] using ht.symm
  exact_mod_cast hw

/-- **The Pauli twirl of a channel is a Pauli channel.** Let `Λ` be a quantum channel (a
`CPTPMap`) on `n` qubits, with basis states indexed by bitstrings `Fin n → ZMod 2`. Suppose `Λ` has
Kraus operators `A l`, so `Λ(ρ) = ∑ l, A l * ρ * (A l)ᴴ`, and expand each `A l` in the Hermitian
Pauli basis `{I, X, Y, Z}^{⊗ n}`, which is `hermPauli a b`. The coefficients are
`α_{l,(a,b)} = pauliCoeff (A l) a b`. Then the Pauli twirl
`Λ_tw(ρ) = 4⁻ⁿ ∑_Q Q Λ(Q ρ Q) Q`, where `Q` runs over all `4 ^ n` strings `hermPauli c d`, equals
`∑_P p_P P ρ P` with `p_P = ∑_l |α_{l,P}|²`. The weights `p_P` are nonnegative and sum to `1`, so
the twirl is a Pauli channel. The cross terms `P ρ P'` with `P ≠ P'` cancel because
`Q P Q = (-1)^{ω(P,Q)} P` for the symplectic product `ω`.

Source: C. Dankert, R. Cleve, J. Emerson and E. Livine, *Exact and approximate unitary 2-designs
and their application to fidelity estimation*, Phys. Rev. A 80 (2009), 012304,
arXiv:quant-ph/0606161. See equation (7), the `μ`-twirl, and the computation before equation (10):
the `P_n`-twirl of `X ↦ A X B` is `X ↦ ∑_a α_a β_a P_a X P_a`. -/
public theorem pauliTwirl_eq_pauliChannel {n : ℕ} {r : Type*} [Fintype r]
    (Λ : CPTPMap (Fin n → ZMod 2) (Fin n → ZMod 2))
    (A : r → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (hΛ : Λ.map = CompletelyPositiveMap.krausLinearMap A) :
    (∀ ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ,
        (1 / 4 ^ n : ℂ) • ∑ c, ∑ d,
            hermPauli c d * Λ.map (hermPauli c d * ρ * hermPauli c d) * hermPauli c d =
          ∑ a, ∑ b, ((∑ l, ‖pauliCoeff (A l) a b‖ ^ 2 : ℝ) : ℂ) •
            (hermPauli a b * ρ * hermPauli a b)) ∧
      (∀ a b, 0 ≤ ∑ l, ‖pauliCoeff (A l) a b‖ ^ 2) ∧
      ∑ a, ∑ b, ∑ l, ‖pauliCoeff (A l) a b‖ ^ 2 = 1
    := by
  refine ⟨normalized_twirl Λ A hΛ, ?_, weight_total Λ A hΛ⟩
  intro a b
  exact Finset.sum_nonneg fun l _ => sq_nonneg _

end PhyslibExt.QuantumInformation
