/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import MathlibExt.NumberTheory.Recurrences.IrregularRecurrenceDivisibility
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Uniform distribution of second-order recurrences modulo a prime

For an integer second-order recurrence uniformly distributed modulo a prime `p`, with second
coefficient prime to `p` and least period `p * E`, Bumby's theorem gives an arithmetic progression
with nonzero difference modulo `p` along any stride divisible by `E` and coprime to `p`, starting at
any index and taking the first `p` terms. The proof uses the companion matrix: the stride acts as
the identity plus a square-zero matrix. The irregular-recurrence divisibility dichotomy applies
to the sequence of first differences and shows that the difference is nonzero at every start.

## References

* Lawrence Somer and Michal Křížek, *Generalization of a Theorem of Vélez on Uniform
  Distribution in Second-Order Linear Recurrences*, INTEGERS 25 (2025), Article A1,
  Section 1 and Theorem 1.2 (p. 3). https://math.colgate.edu/~integers/z1/z1.pdf
* R. T. Bumby, *A distribution property for linear recurrences of the second order*,
  Proceedings of the American Mathematical Society 50 (1975), 101–106, as cited in Theorem 1.2.
  https://doi.org/10.1090/S0002-9939-1975-0384740-7
* `MathlibExt.NumberTheory.Recurrences.IrregularRecurrenceDivisibility`,
  `dvd_all_or_not_dvd_all_of_not_isRegularMod` (Somer and Křížek, Lemma 2.2 (vi), p. 5).
-/

open Matrix

namespace MetaMathlibExt

@[expose] public section

/-- The period length `λ_w(m)`: the least positive `ℓ` with `w (n + ℓ) ≡ w n (mod m)` for all
`n` (`0` if there is none).

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Section 1. -/
public noncomputable def recurrencePeriodMod (w : ℕ → ℤ) (m : ℕ) : ℕ :=
  sInf {ℓ | 0 < ℓ ∧ ∀ n : ℕ, w (n + ℓ) ≡ w n [ZMOD m]}

/-- The number of `n < L` with `w n ≡ x (mod m)`.

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Section 1. -/
public def residueCount (w : ℕ → ℤ) (m L : ℕ) (x : ℤ) : ℕ :=
  ((Finset.range L).filter fun n => w n ≡ x [ZMOD m]).card

/-- `w` is uniformly distributed modulo `m`: it is purely periodic modulo `m` and each residue
modulo `m` appears exactly the same number `E = λ_w(m)/m ≥ 1` of times in a least period.

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Section 1. -/
public def IsUniformlyDistributedMod (w : ℕ → ℤ) (m : ℕ) : Prop :=
  0 < recurrencePeriodMod w m ∧
    ∀ x : ℤ, m * residueCount w m (recurrencePeriodMod w m) x = recurrencePeriodMod w m

end

/-- A constant sequence has period length `1` modulo every `m`.

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Section 1. -/
public theorem recurrencePeriodMod_const (c : ℤ) (m : ℕ) :
    recurrencePeriodMod (fun _ => c) m = 1 := by
  have hmem : 1 ∈ {ℓ | 0 < ℓ ∧
      ∀ n : ℕ, (fun _ : ℕ => c) (n + ℓ) ≡ (fun _ : ℕ => c) n [ZMOD m]} :=
    ⟨one_pos, fun _ => Int.ModEq.refl _⟩
  apply le_antisymm (Nat.sInf_le hmem)
  refine Nat.one_le_iff_ne_zero.mpr fun h => ?_
  rcases Nat.sInf_eq_zero.mp h with h0 | h0
  · exact lt_irrefl 0 h0.1
  · exact (Set.eq_empty_iff_forall_notMem.mp h0) 1 hmem

-- The defining count is exposed for concrete computations without unfolding the definition.
public theorem residueCount_eq_card_filter (w : ℕ → ℤ) (m L : ℕ) (x : ℤ) :
    residueCount w m L x = ((Finset.range L).filter fun n => w n ≡ x [ZMOD m]).card := rfl

-- The two clauses of uniform distribution over the least period.
public theorem isUniformlyDistributedMod_iff {w : ℕ → ℤ} {m : ℕ} :
    IsUniformlyDistributedMod w m ↔ 0 < recurrencePeriodMod w m ∧
      ∀ x : ℤ, m * residueCount w m (recurrencePeriodMod w m) x = recurrencePeriodMod w m :=
  Iff.rfl

/-- **Least positive period modulo `m`.** If `w` has a positive period modulo `m`, then
`recurrencePeriodMod w m` is itself a positive period, and is at most every positive period. -/
public theorem recurrencePeriodMod_isLeast {w : ℕ → ℤ} {m : ℕ}
    (h : ∃ ℓ, 0 < ℓ ∧ ∀ n, w (n + ℓ) ≡ w n [ZMOD m]) :
    IsLeast {ℓ | 0 < ℓ ∧ ∀ n, w (n + ℓ) ≡ w n [ZMOD m]} (recurrencePeriodMod w m) :=
  ⟨Nat.sInf_mem h, fun _ hℓ => Nat.sInf_le hℓ⟩

private theorem period_multiple {w : ℕ → ℤ} {m ℓ : ℕ}
    (h : ∀ n, w (n + ℓ) ≡ w n [ZMOD m]) (k n : ℕ) : w (n + ℓ * k) ≡ w n [ZMOD m] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact (h _).trans ih

private theorem leastPeriod_dvd {w : ℕ → ℤ} {m ℓ c : ℕ}
    (hℓ : IsLeast {k | 0 < k ∧ ∀ n, w (n + k) ≡ w n [ZMOD m]} ℓ)
    (hc : ∀ n, w (n + c) ≡ w n [ZMOD m]) : ℓ ∣ c := by
  apply Nat.dvd_of_mod_eq_zero
  by_contra hne
  have hrem (n : ℕ) : w (n + c % ℓ) ≡ w n [ZMOD m] := by
    apply (period_multiple hℓ.1.2 (c / ℓ) (n + c % ℓ)).symm.trans
    simpa only [Nat.add_assoc, Nat.mod_add_div] using hc n
  exact (Nat.not_le_of_lt (Nat.mod_lt c hℓ.1.1)) (hℓ.2 ⟨Nat.pos_of_ne_zero hne, hrem⟩)

private theorem exists_modEq_of_uniform {w : ℕ → ℤ} {m : ℕ}
    (h : IsUniformlyDistributedMod w m) (x : ℤ) : ∃ n, w n ≡ x [ZMOD m] := by
  obtain ⟨hp, hcount⟩ := isUniformlyDistributedMod_iff.mp h
  have hpos : 0 < residueCount w m (recurrencePeriodMod w m) x := by
    by_contra! hz
    have hn := hcount x
    rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at hn
    omega
  rw [residueCount_eq_card_filter, Finset.card_pos] at hpos
  obtain ⟨n, hn⟩ := hpos
  exact ⟨n, (Finset.mem_filter.mp hn).2⟩

private theorem nilpotent_fin_two {F : Type*} [Field F] {J : Matrix (Fin 2) (Fin 2) F}
    (hJ : IsNilpotent J) : J ^ 2 = 0 ∧ J.det = 0 := by
  have hchar : J.charpoly = Polynomial.X ^ 2 := by
    apply sub_eq_zero.mp
    exact (J.isNilpotent_charpoly_sub_pow_of_isNilpotent hJ).eq_zero
  refine ⟨?_, ?_⟩
  · simpa [hchar] using J.aeval_self_charpoly
  · have h := congrArg (fun P : Polynomial F => P.coeff 0) hchar
    simpa [Matrix.charpoly_fin_two, Polynomial.coeff_sub, Polynomial.coeff_X_pow] using h


/-- **Theorem 1.2** (Bumby). Let `p` be prime and `w(a, b)` uniformly distributed modulo `p`
(`p ∤ b`) with `λ_w(p) = p E`. If `c` is a multiple of `E` with `gcd(c, p) = 1`, then for every
`s ≥ 0` the terms `w_s, w_{s+c}, …, w_{s+(p-1)c}` are congruent modulo `p` to an arithmetic
progression with nonzero difference.

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Theorem 1.2, quoting Bumby (`integers-2025-A1-thm-1-2`). -/
public theorem bumby_uniformlyDistributed_arithmeticProgression
    {a b : ℤ} {w : ℕ → ℤ} (hw : ∀ n : ℕ, w (n + 2) = a * w (n + 1) + b * w n) {p : ℕ} [Fact p.Prime]
        (hb : ¬ (p : ℤ) ∣ b)
    (hud : IsUniformlyDistributedMod w p) {c : ℕ} (hc : recurrencePeriodMod w p / p ∣ c)
    (hcp : Nat.Coprime c p) (s : ℕ) :
    ∃ A B : ℤ, ¬ (p : ℤ) ∣ B ∧ ∀ i < p, w (s + i * c) ≡ A + i * B [ZMOD p] := by
  let L := recurrencePeriodMod w p
  obtain ⟨hL, hcount⟩ := isUniformlyDistributedMod_iff.mp hud
  have hleast : IsLeast {ℓ | 0 < ℓ ∧ ∀ n, w (n + ℓ) ≡ w n [ZMOD p]} L := by
    apply recurrencePeriodMod_isLeast
    by_contra h
    have hempty : {ℓ : ℕ | 0 < ℓ ∧ ∀ n, w (n + ℓ) ≡ w n [ZMOD p]} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun ℓ hℓ => h ⟨ℓ, hℓ⟩
    exact hL.ne' (by rw [recurrencePeriodMod, hempty, Nat.sInf_empty])
  have hpL : p ∣ L := ⟨_, (hcount 0).symm⟩
  have hLp : L = p * (L / p) := (Nat.mul_div_cancel' hpL).symm
  have hp' : 1 < p := Fact.out (p := p.Prime) |>.one_lt
  have hpc : ¬ p ∣ c := by
    intro h
    have h' : p ∣ Nat.gcd c p := Nat.dvd_gcd h dvd_rfl
    exact (Nat.not_dvd_of_pos_of_lt Nat.one_pos hp') (hcp ▸ h')
  have hcPeriod : ¬ ∀ n, w (n + c) ≡ w n [ZMOD p] :=
    fun h => hpc (hpL.trans (leastPeriod_dvd hleast h))
  have hpcPeriod := period_multiple hleast.1.2
  have hLpc : L ∣ c * p := by
    rw [hLp, Nat.mul_comm c p]
    exact Nat.mul_dvd_mul_left p hc
  obtain ⟨k, hk⟩ := hLpc
  have hperiod (n : ℕ) : w (n + c * p) ≡ w n [ZMOD p] := by
    rw [hk]
    exact hpcPeriod k n
  -- The columns are two consecutive states of the recurrence.
  let u (n : ℕ) : ZMod p := w n
  let T : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 1; (b : ZMod p), (a : ZMod p)]
  let M (n : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    !![u n, u (n + 1); u (n + 1), u (n + 2)]
  have hrec (n : ℕ) : u (n + 2) = (a : ZMod p) * u (n + 1) + (b : ZMod p) * u n := by
    simpa only [u, Int.cast_add, Int.cast_mul] using
      congrArg (fun z : ℤ => (z : ZMod p)) (hw n)
  have hstep (n : ℕ) : T * M n = M (n + 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T, M, Matrix.mul_apply, Fin.sum_univ_two, hrec, add_comm (G := ZMod p)]
  have hshift (n k : ℕ) : T ^ k * M n = M (n + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, hstep, ← Nat.add_assoc]
  have hreg : IsRegularMod w p := by
    by_contra h
    obtain hn | hn := dvd_all_or_not_dvd_all_of_not_isRegularMod hw hb h
    · obtain ⟨n, hn'⟩ := exists_modEq_of_uniform hud 1
      have hne : (1 : ZMod p) ≠ 0 := one_ne_zero
      apply hne
      have h1 : (w n : ZMod p) = 1 := by
        simpa only [Int.cast_one] using (ZMod.intCast_eq_intCast_iff _ _ _).mpr hn'
      exact h1.symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hn n))
    · obtain ⟨n, hn'⟩ := exists_modEq_of_uniform hud 0
      exact hn n ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        (by simpa only [Int.cast_zero] using (ZMod.intCast_eq_intCast_iff _ _ _).mpr hn'))
  have hM : IsUnit (M 0) := by
    apply (Matrix.isUnit_iff_isUnit_det (M 0)).mpr
    apply isUnit_iff_ne_zero.mpr
    intro h
    exact (not_isRegularMod_iff_cast_det_eq_zero.mpr
      (by simpa [M, u, Matrix.det_fin_two_of, pow_two] using h)) hreg
  have hMperiod (n : ℕ) : M (n + c * p) = M n := by
    have h (j : ℕ) : u (n + j + c * p) = u (n + j) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hperiod (n + j))
    have h₁ : u (n + c * p + 1) = u (n + 1) := by simpa [Nat.add_right_comm] using h 1
    have h₂ : u (n + c * p + 2) = u (n + 2) := by simpa [Nat.add_right_comm] using h 2
    simp [M, (show u (n + c * p) = u n from by simpa only [Nat.add_zero] using h 0), h₁, h₂]
  let S := T ^ c
  let J := S - 1
  have hS : S ^ p = 1 := hM.mul_left_injective (by
    change (T ^ c) ^ p * M 0 = 1 * M 0
    rw [one_mul, ← pow_mul, hshift, hMperiod])
  have hJ : IsNilpotent J := ⟨p, by
    change (S - 1) ^ p = 0
    rw [sub_pow_char_of_commute p (Commute.one_right S), hS, one_pow, sub_self]⟩
  obtain ⟨hJsq, hJdet⟩ := nilpotent_fin_two hJ
  -- The sequence of stride differences has singular initial-state matrix.
  let d (n : ℕ) : ℤ := w (n + c) - w n
  have hd (n : ℕ) : d (n + 2) = a * d (n + 1) + b * d n := by
    dsimp [d]
    rw [Nat.add_right_comm n 2 c, Nat.add_right_comm n 1 c]
    linear_combination hw (n + c) - hw n
  have hdiff (n : ℕ) : J * M n = M (n + c) - M n := by
    change (T ^ c - 1) * M n = _
    rw [sub_mul, one_mul, hshift]
  have hdirr : ¬ IsRegularMod d p := by
    apply not_isRegularMod_iff_cast_det_eq_zero.mpr
    have h := congrArg Matrix.det (hdiff 0)
    rw [Matrix.det_mul, hJdet, zero_mul] at h
    simpa [M, Matrix.det_fin_two, Matrix.sub_apply, d, u, Int.cast_sub, Nat.add_right_comm,
      pow_two, Nat.add_comm] using h.symm
  have hdnonzero : ∀ n, ¬ (p : ℤ) ∣ d n :=
    (dvd_all_or_not_dvd_all_of_not_isRegularMod hd hb hdirr).resolve_left
      (fun h => hcPeriod fun n => (Int.modEq_iff_dvd.mpr (h n)).symm)
  -- A square-zero increment makes the powers linear in the exponent.
  have hS_eq : S = 1 + J := by
    change S = 1 + (S - 1)
    rw [add_comm, sub_add_cancel]
  have hpow (i : ℕ) : S ^ i = 1 + i • J := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, ih, hS_eq, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc,
        ← pow_two, hJsq, nsmul_zero, add_zero, succ_nsmul, add_assoc, add_comm J]
  refine ⟨w s, d s, hdnonzero s, fun i _ => ?_⟩
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod p) => A 0 0) (calc
    M (s + i * c) = S ^ i * M s := by
      change _ = (T ^ c) ^ i * M s
      rw [← pow_mul, Nat.mul_comm c i, hshift]
    _ = M s + i • (M (s + c) - M s) := by
      rw [hpow, add_mul, one_mul, smul_mul_assoc, hdiff])
  simpa [M, d, u, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sub,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, nsmul_eq_mul] using h

end MetaMathlibExt
