/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.Recurrences.LucasAdditionCompanion
import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula
import MathlibExt.NumberTheory.Recurrences.LucasCompanionSquare
import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition
import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasRankOfAppearanceProperties

/-!
# Periods of a Lucas sequence modulo a prime

For integers $P$ and $Q \ne 0$ with $(P, Q)$ nondegenerate, this module proves
`MetaMathlibExt.lucasUPeriod_prime_properties`, the properties (i)–(ix) of the restricted
period $\rho$ and the period $\pi$ of the Lucas sequence $U(P, Q)$ modulo a prime $p$ and its
powers: the divisibilities by $p - (D/p)$ and $(p - 1)\rho(p)$, the quadratic-residue criterion
for $\rho(p) \mid (p - (D/p))/2$, the case $p \mid D$, the bounds for $(D/p) = \pm 1$, and the
lifting laws for $\rho(p^i)$ and $\pi(p^i)$.

## Implementation notes

* Modulo integers coprime to $Q$, Cassini's identity makes the coprimality condition in the
  restricted period automatic, so it is the rank of appearance, and
  `lucasRankOfAppearance_properties` supplies the divisibility criterion, $p \mid U_{p - (D/p)}$,
  the quadratic-residue criterion, the value $p$ when $p \mid D$, and the lifting law for
  $\rho(p^i)$ at odd $p$.
* With the multiplier $M = U_{\rho + 1}$, $U_{n + t\rho} \equiv M^t U_n$, and Fermat's little
  theorem gives $\pi(p) \mid (p - 1)\rho(p)$.
* For $(D/p) = 1$ and $p = 2n + 1$, $U_p \equiv 1 \pmod p$ follows from
  $U_{2n+1} = U_{n+1} V_n - Q^n$, the quadratic-residue criterion and Euler's criterion.
* The lifting law for $\pi(p^i)$ comes from the binomial expansion of $(1 + p^j X)^p$ in the
  ring $\mathbb{Z}[\omega]$ with $\omega^2 = P\omega - Q$, where
  $\omega^n = (U_{n+1} - P U_n) + U_n \omega$; the one for $\rho(2^i)$ from $U_{2n} = U_n V_n$ and
  $V_n^2 = D U_n^2 + 4 Q^n$.
* Nondegeneracy makes $U_n \ne 0$ for $n \ge 1$ (Binet's formula), which bounds the levels in
  (vii) and (viii).
* Part (ix) is proved inline, as the wanted module's `lucasUPeriod_one` and
  `lucasURestrictedPeriod_one` cannot be imported here.

## References

* [Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of Second
  Order Linear Recurrences* (Theorem 1.4, pp. 7–8)][krizek2024periodlengths].
-/

namespace MetaMathlibExt

@[expose] public section

/- The coprimality condition in the restricted period is automatic modulo `m` coprime to `Q`:
Cassini's identity makes `U_{s+1}^2 ≡ Q^s` when `m ∣ U_s`. -/
private theorem isCoprime_succ_of_dvd (params : LucasSequenceParams) {m : ℤ} {s : ℕ}
    (hmq : IsCoprime m params.q) (hs : m ∣ lucasU params s) :
    IsCoprime (lucasU params (s + 1)) m := by
  have hc := lucasU_cassini params s
  have hQ : IsCoprime (params.q ^ s) m := hmq.symm.pow_left
  obtain ⟨t, ht⟩ := hs
  obtain ⟨u, v, huv⟩ := hQ
  refine ⟨u * lucasU params (s + 1), v - u * t * lucasU params (s + 2), ?_⟩
  rw [← hc] at huv
  rw [ht] at huv
  linear_combination huv

/- Modulo `m > 0` coprime to `Q`, the restricted period is the rank of appearance. -/
private theorem restricted_eq_rank (params : LucasSequenceParams) {m : ℕ}
    (hmq : IsCoprime (m : ℤ) params.q) :
    lucasURestrictedPeriod params m = lucasRankOfAppearance params m := by
  unfold lucasURestrictedPeriod lucasRankOfAppearance
  congr 1
  ext s
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, isCoprime_succ_of_dvd params hmq h.2⟩⟩

/- Modulo `m > 0` coprime to `Q`, `m ∣ U_n` exactly when the restricted period divides `n`. -/
private theorem restricted_dvd_iff (params : LucasSequenceParams) {m : ℕ} (hm : 0 < m)
    (hmq : IsCoprime (m : ℤ) params.q) (n : ℕ) :
    lucasURestrictedPeriod params m ∣ n ↔ (m : ℤ) ∣ lucasU params n := by
  rw [restricted_eq_rank params hmq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lucasU]
  · exact ((lucasRankOfAppearance_properties params).1 m n hm hn
      (Int.isCoprime_iff_gcd_eq_one.mp hmq)).symm

/- The restricted period divides the period. -/
private theorem restricted_dvd_period (params : LucasSequenceParams) {m : ℕ} (hm : 0 < m)
    (hmq : IsCoprime (m : ℤ) params.q) :
    lucasURestrictedPeriod params m ∣ lucasUPeriod params m :=
  (restricted_dvd_iff params hm hmq _).2
    ((lucasUPeriod_dvd_iff params m (lucasUPeriod params m)).1 dvd_rfl).1

/- Iterating the multiplier relation `U_{n+ρ} ≡ U_{ρ+1} U_n`. -/
private theorem lucasU_add_mul_restricted_modEq (params : LucasSequenceParams) (m : ℕ)
    (hm : 0 < m) (hmb : IsCoprime (m : ℤ) params.q) (t n : ℕ) :
    lucasU params (n + t * lucasURestrictedPeriod params m) ≡
      lucasU params (lucasURestrictedPeriod params m + 1) ^ t * lucasU params n [ZMOD m] := by
  obtain ⟨-, -, -, hshift⟩ :=
    lucasUPeriod_isPeriod_of_secondOrder params m hm hmb _ (lucasU_add_two params)
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show n + (t + 1) * lucasURestrictedPeriod params m =
      n + t * lucasURestrictedPeriod params m + lucasURestrictedPeriod params m by ring]
    calc lucasU params (n + t * lucasURestrictedPeriod params m +
          lucasURestrictedPeriod params m)
        ≡ lucasU params (lucasURestrictedPeriod params m + 1) *
            lucasU params (n + t * lucasURestrictedPeriod params m) [ZMOD m] := hshift _
      _ ≡ lucasU params (lucasURestrictedPeriod params m + 1) *
            (lucasU params (lucasURestrictedPeriod params m + 1) ^ t * lucasU params n)
            [ZMOD m] := ih.mul_left _
      _ = lucasU params (lucasURestrictedPeriod params m + 1) ^ (t + 1) * lucasU params n := by
        ring

/- Fermat's little theorem for the multiplier: modulo a prime `p ∤ Q`, the period divides
`(p - 1) ρ(p)`. -/
private theorem period_dvd_mul_restricted (params : LucasSequenceParams) {p : ℕ}
    (hp : p.Prime) (hpq : IsCoprime (p : ℤ) params.q) :
    lucasUPeriod params p ∣ (p - 1) * lucasURestrictedPeriod params p := by
  have hm := hp.pos
  obtain ⟨-, hρpos, -, -⟩ :=
    lucasUPeriod_isPeriod_of_secondOrder params p hm hpq _ (lucasU_add_two params)
  have hM : IsCoprime (lucasU params (lucasURestrictedPeriod params p + 1)) (p : ℤ) :=
    (Nat.sInf_mem (Nat.nonempty_of_pos_sInf hρpos)).2.2
  have hF := Int.ModEq.pow_card_sub_one_eq_one hp hM
  have e0 := lucasU_add_mul_restricted_modEq params p hm hpq (p - 1) 0
  have e1 := lucasU_add_mul_restricted_modEq params p hm hpq (p - 1) 1
  rw [Nat.zero_add, lucasU_zero, mul_zero] at e0
  rw [lucasU_one, mul_one, Nat.add_comm 1] at e1
  rw [lucasUPeriod_dvd_iff]
  exact ⟨Int.modEq_zero_iff_dvd.mp e0, Int.modEq_iff_dvd.mp (hF.symm.trans e1.symm)⟩

/- A nondegenerate Lucas sequence has no zero term after `U_0`. -/
private theorem lucasU_ne_zero_of_nondegenerate (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) {n : ℕ} (hn : 1 ≤ n) :
    lucasU params n ≠ 0 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
    (((params.p : ℂ) ^ 2 - 4 * params.q)) two_pos
  set α : ℂ := (params.p + s) / 2
  set β : ℂ := (params.p - s) / 2
  have hsum : α + β = (params.p : ℂ) := by simp only [α, β]; ring
  have hprod : α * β = (params.q : ℂ) := by
    simp only [α, β]
    linear_combination (-1 / 4 : ℂ) * hs
  have hq0 : (params.q : ℂ) ≠ 0 := by exact_mod_cast params.q_ne_zero
  have hβ : β ≠ 0 := by
    rintro h
    rw [h, mul_zero] at hprod
    exact hq0 hprod.symm
  have hfin : ¬ IsOfFinOrder (α / β) := hnd.2 α β hsum hprod
  have hαβ : α ≠ β := by
    intro h
    apply hfin
    rw [h, div_self hβ]
    exact IsOfFinOrder.one
  intro h0
  obtain ⟨hbin, -⟩ := (lucas_binet_formulas_of_field params α β hsum hprod).1 hαβ n
  rw [h0, Int.cast_zero, eq_comm, div_eq_zero_iff, sub_eq_zero] at hbin
  rcases hbin with hpow | hsub
  · apply hfin
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, by omega, ?_⟩
    rw [div_pow, hpow, div_self (pow_ne_zero _ hβ)]
  · exact hαβ (sub_eq_zero.mp hsub)

/- The ring `ℤ[ω]` with `ω^2 = P ω - Q`; in it `ω^n = (U_{n+1} - P U_n) + U_n ω`. -/
private abbrev LucasRing (params : LucasSequenceParams) :=
  QuadraticAlgebra ℤ (-params.q) params.p

private def lucasRoot (params : LucasSequenceParams) : LucasRing params := ⟨0, 1⟩

private theorem lucasRoot_pow (params : LucasSequenceParams) (n : ℕ) :
    lucasRoot params ^ n =
      (⟨lucasU params (n + 1) - params.p * lucasU params n, lucasU params n⟩ :
        LucasRing params) := by
  induction n with
  | zero =>
    rw [pow_zero]
    ext
    · simp [QuadraticAlgebra.re_one, lucasU]
    · simp [QuadraticAlgebra.im_one, lucasU]
  | succ n ih =>
    rw [pow_succ, ih]
    ext
    · simp only [lucasRoot, QuadraticAlgebra.re_mul]
      rw [show n + 1 + 1 = n + 2 from rfl, lucasU_add_two]
      ring
    · simp only [lucasRoot, QuadraticAlgebra.im_mul]
      ring

/- Divisibility by an integer in `ℤ[ω]` is divisibility of both coordinates. -/
private theorem intCast_dvd_iff (params : LucasSequenceParams) (d : ℤ) (z : LucasRing params) :
    (d : LucasRing params) ∣ z ↔ d ∣ z.re ∧ d ∣ z.im := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨⟨w.re, ?_⟩, ⟨w.im, ?_⟩⟩ <;>
      simp [QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨⟨x, y⟩, ?_⟩
    ext <;> simp [hx, hy]

private theorem dvd_root_pow_sub_one_iff (params : LucasSequenceParams) (d : ℤ) (n : ℕ) :
    (d : LucasRing params) ∣ lucasRoot params ^ n - 1 ↔
      d ∣ lucasU params n ∧ d ∣ lucasU params (n + 1) - 1 := by
  rw [intCast_dvd_iff, lucasRoot_pow]
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_one,
    QuadraticAlgebra.im_one, sub_zero]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    have := dvd_add h1 (dvd_mul_of_dvd_right h2 params.p)
    rwa [show lucasU params (n + 1) - params.p * lucasU params n - 1 +
      params.p * lucasU params n = lucasU params (n + 1) - 1 by ring] at this
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    rw [show lucasU params (n + 1) - params.p * lucasU params n - 1 =
      (lucasU params (n + 1) - 1) - params.p * lucasU params n by ring]
    exact dvd_sub h2 (dvd_mul_of_dvd_right h1 _)

/- The binomial expansion of `(1 + p^j X)^p`, with the tail divisible by `p^(j+1)`, and by
`p^(j+2)` when `p` is odd or `j ≥ 2`. -/
private theorem one_add_pow_prime {R : Type*} [CommRing R] {p j : ℕ} (hp : p.Prime)
    (hj : 1 ≤ j) (X : R) :
    ∃ W : R, (1 + ((p ^ j : ℤ) : R) * X) ^ p = 1 + ((p ^ (j + 1) : ℤ) : R) * X + W ∧
      ((p ^ (j + 1) : ℤ) : R) ∣ W ∧ ((p ≠ 2 ∨ 2 ≤ j) → ((p ^ (j + 2) : ℤ) : R) ∣ W) := by
  have hp2 := hp.two_le
  refine ⟨∑ m ∈ Finset.range (p - 1),
    X ^ (m + 2) * (((p : ℤ) ^ j) ^ (m + 2) * (p.choose (m + 2) : ℤ) : ℤ), ?_, ?_, ?_⟩
  · rw [add_comm (1 : R), add_pow, show p + 1 = p - 1 + 1 + 1 by omega,
      Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, zero_add,
      pow_one, Nat.choose_one_right]
    have hsum : ∑ x ∈ Finset.range (p - 1),
        (((p : ℤ) ^ j : ℤ) * X) ^ (x + 1 + 1) * ((p.choose (x + 1 + 1) : ℕ) : R) =
        ∑ m ∈ Finset.range (p - 1),
          X ^ (m + 2) * (((p : ℤ) ^ j) ^ (m + 2) * (p.choose (m + 2) : ℤ) : ℤ) := by
      refine Finset.sum_congr rfl (fun m _ => ?_)
      push_cast
      ring
    rw [hsum]
    push_cast
    ring
  · apply Finset.dvd_sum
    intro m _
    apply Dvd.dvd.mul_left
    apply map_dvd (Int.castRingHom R)
    apply Dvd.dvd.mul_right
    rw [← pow_mul]
    exact pow_dvd_pow _ (by nlinarith)
  · intro hcond
    apply Finset.dvd_sum
    intro m _
    apply Dvd.dvd.mul_left
    apply map_dvd (Int.castRingHom R)
    rw [← pow_mul]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rcases hcond with hp2' | hj2
      · have hpc : (p : ℤ) ∣ (p.choose 2 : ℤ) := by
          exact_mod_cast Nat.Prime.dvd_choose_self hp (by norm_num) (by omega)
        calc ((p : ℤ) ^ (j + 2)) ∣ (p : ℤ) ^ (j * 2) * p := by
              rw [← pow_succ]; exact pow_dvd_pow _ (by omega)
          _ ∣ (p : ℤ) ^ (j * (0 + 2)) * (p.choose (0 + 2) : ℤ) := by
              simpa using mul_dvd_mul_left _ hpc
      · exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
    · exact Dvd.dvd.mul_right (pow_dvd_pow _ (by nlinarith)) _

/- Lifting a return of `ω` modulo `p^j` to a return modulo `p^(j+1)`. -/
private theorem root_pow_lift (params : LucasSequenceParams) {p j n : ℕ} (hp : p.Prime)
    (hj : 1 ≤ j) (h : (((p ^ j : ℕ) : ℤ) : LucasRing params) ∣ lucasRoot params ^ n - 1) :
    (((p ^ (j + 1) : ℕ) : ℤ) : LucasRing params) ∣ lucasRoot params ^ (n * p) - 1 := by
  simp only [Nat.cast_pow] at h ⊢
  obtain ⟨X, hX⟩ := h
  obtain ⟨W, hW, hW1, -⟩ := one_add_pow_prime (R := LucasRing params) hp hj X
  have hz : lucasRoot params ^ n = 1 + (((p : ℤ) ^ j : ℤ) : LucasRing params) * X := by
    rw [← hX]; ring
  rw [pow_mul, hz, hW, add_assoc, add_sub_cancel_left]
  exact dvd_add (dvd_mul_right _ _) hW1

/- The lift is exact: an exact return modulo `p^j` gives an exact return modulo `p^(j+1)`,
when `p` is odd or `j ≥ 2`. -/
private theorem root_pow_lift_exact (params : LucasSequenceParams) {p j n : ℕ} (hp : p.Prime)
    (hj : 1 ≤ j) (hcond : p ≠ 2 ∨ 2 ≤ j)
    (h : (((p ^ j : ℕ) : ℤ) : LucasRing params) ∣ lucasRoot params ^ n - 1)
    (hn : ¬ (((p ^ (j + 1) : ℕ) : ℤ) : LucasRing params) ∣ lucasRoot params ^ n - 1) :
    ¬ (((p ^ (j + 2) : ℕ) : ℤ) : LucasRing params) ∣ lucasRoot params ^ (n * p) - 1 := by
  simp only [Nat.cast_pow] at h hn ⊢
  obtain ⟨X, hX⟩ := h
  obtain ⟨W, hW, -, hW2⟩ := one_add_pow_prime (R := LucasRing params) hp hj X
  have hW2 := hW2 hcond
  intro hdiv
  apply hn
  have hz : lucasRoot params ^ n = 1 + (((p : ℤ) ^ j : ℤ) : LucasRing params) * X := by
    rw [← hX]; ring
  rw [pow_mul, hz, hW, add_assoc, add_sub_cancel_left] at hdiv
  have h3 : (((p : ℤ) ^ (j + 2) : ℤ) : LucasRing params) ∣
      (((p : ℤ) ^ (j + 1) : ℤ) : LucasRing params) * X := by
    have := dvd_sub hdiv hW2
    rwa [add_sub_cancel_right] at this
  have hp0 : (p : ℤ) ^ (j + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have h4 := (intCast_dvd_iff params _ _).1 h3
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
    QuadraticAlgebra.im_intCast, mul_zero, zero_mul, add_zero] at h4
  rw [show j + 2 = (j + 1) + 1 by ring, pow_succ] at h4
  have hX' : ((p : ℤ) : LucasRing params) ∣ X := (intCast_dvd_iff params _ _).2
    ⟨(mul_dvd_mul_iff_left hp0).1 h4.1, (mul_dvd_mul_iff_left hp0).1 h4.2⟩
  obtain ⟨Y, rfl⟩ := hX'
  rw [hX]
  exact ⟨Y, by push_cast; ring⟩

/- In terms of the sequence: the period condition modulo `p^j`. -/
private theorem period_dvd_iff_root (params : LucasSequenceParams) (m n : ℕ) :
    lucasUPeriod params m ∣ n ↔ (((m : ℕ) : ℤ) : LucasRing params) ∣ lucasRoot params ^ n - 1 := by
  rw [lucasUPeriod_dvd_iff, dvd_root_pow_sub_one_iff]

open MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted in
/- For even `U_n`, the companion term `V_n = 2 U_{n+1} - P U_n` is even. -/
private theorem two_dvd_lucasV_of_two_dvd (params : LucasSequenceParams) {n : ℕ}
    (h : (2 : ℤ) ∣ lucasU params n) : (2 : ℤ) ∣ lucasV params n := by
  rw [lucasV_eq_two_mul_lucasU_add_one_sub]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right h _)

/- `2^j ∣ U_n` with `j ≥ 1` gives `2^(j+1) ∣ U_{2n}`. -/
private theorem two_pow_lift (params : LucasSequenceParams) {j n : ℕ} (hj : 1 ≤ j)
    (h : (2 : ℤ) ^ j ∣ lucasU params n) : (2 : ℤ) ^ (j + 1) ∣ lucasU params (n * 2) := by
  rw [mul_comm, lucasU_two_mul_eq_lucasU_mul_lucasV, pow_succ]
  exact mul_dvd_mul h (two_dvd_lucasV_of_two_dvd params ((dvd_pow_self 2 (by omega)).trans h))

/- For odd `Q` and `j ≥ 2`, an exact power `2^j` of `U_n` gives the exact power `2^(j+1)` of
`U_{2n}`: then `V_n` is twice an odd number. -/
private theorem two_pow_lift_exact (params : LucasSequenceParams) (hq : ¬ (2 : ℤ) ∣ params.q)
    {j n : ℕ} (hj : 2 ≤ j) (h : (2 : ℤ) ^ j ∣ lucasU params n)
    (hn : ¬ (2 : ℤ) ^ (j + 1) ∣ lucasU params n) :
    ¬ (2 : ℤ) ^ (j + 2) ∣ lucasU params (n * 2) := by
  have hU4 : (4 : ℤ) ∣ lucasU params n :=
    (show (4 : ℤ) = 2 ^ 2 by norm_num) ▸ (pow_dvd_pow 2 hj).trans h
  have hV2 := two_dvd_lucasV_of_two_dvd params ((show (2 : ℤ) ∣ 4 by norm_num).trans hU4)
  have hV4 : ¬ (4 : ℤ) ∣ lucasV params n := by
    intro h4
    have hsq := lucasV_sq_eq params n
    obtain ⟨k, hk⟩ := h4
    obtain ⟨u, hu⟩ := hU4
    have h4q : (4 : ℤ) ∣ params.q ^ n :=
      ⟨k ^ 2 - (params.p ^ 2 - 4 * params.q) * u ^ 2, by rw [hk, hu] at hsq; linarith⟩
    exact hq (Int.prime_two.dvd_of_dvd_pow ((show (2 : ℤ) ∣ 4 by norm_num).trans h4q))
  obtain ⟨w, hw⟩ := hV2
  have hwodd : ¬ (2 : ℤ) ∣ w := fun ⟨k, hk⟩ => hV4 ⟨k, by rw [hw, hk]; ring⟩
  rw [mul_comm, lucasU_two_mul_eq_lucasU_mul_lucasV, hw]
  intro hd
  apply hn
  rw [show j + 2 = j + 1 + 1 by ring, pow_succ,
    show lucasU params n * (2 * w) = lucasU params n * w * 2 by ring] at hd
  have hd' := (mul_dvd_mul_iff_right (two_ne_zero : (2 : ℤ) ≠ 0)).1 hd
  exact (((Int.prime_two.coprime_iff_not_dvd).2 hwodd).pow_left).dvd_of_dvd_mul_right hd'

/- The lifting law for a sequence of moduli `p^j`, abstractly: `S j` is the set of multiples
of `f j`, the sets decrease, multiplying by `p` lifts from level `j ≥ s` to `j + 1`, and the lift
is exact from level `j₀` on. -/
private theorem lift_law {p : ℕ} (hp : p.Prime) {f : ℕ → ℕ} {S : ℕ → ℕ → Prop} {s j₀ : ℕ}
    (hS : ∀ j n, S j n ↔ f j ∣ n) (hpos : ∀ j, 0 < f j)
    (hmono : ∀ j n, S (j + 1) n → S j n)
    (hup : ∀ j n, s ≤ j → S j n → S (j + 1) (n * p))
    (hexact : ∀ j n, j₀ ≤ j → S j n → ¬ S (j + 1) n → ¬ S (j + 2) (n * p))
    {c : ℕ} (hc : IsGreatest {c | s ≤ c ∧ f c = f s} c) (hc₀ : j₀ ≤ c) :
    ∀ i, s ≤ i → f i = p ^ (i - c) * f s := by
  have hdvd : ∀ a b, a ≤ b → f a ∣ f b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact dvd_rfl
    | succ b _ ih => exact ih.trans ((hS b _).1 (hmono b _ ((hS (b + 1) _).2 dvd_rfl)))
  obtain ⟨⟨hsc, hcs⟩, hmax⟩ := hc
  have hbase : ¬ S (c + 1) (f c) := by
    intro h
    have h2 : f (c + 1) = f s :=
      (Nat.dvd_antisymm ((hS _ _).1 h) (hdvd c (c + 1) (Nat.le_succ c))).trans hcs
    have := hmax ⟨by omega, h2⟩
    omega
  have hgrow : ∀ t, f (c + t) = p ^ t * f c ∧ ¬ S (c + t + 1) (f (c + t)) := by
    intro t
    induction t with
    | zero => simpa using hbase
    | succ t ih =>
      obtain ⟨heq, hnot⟩ := ih
      have hS0 : S (c + t) (f (c + t)) := (hS _ _).2 dvd_rfl
      have hnext := hexact (c + t) _ (by omega) hS0 hnot
      have hd1 : f (c + t + 1) ∣ f (c + t) * p := (hS _ _).1 (hup (c + t) _ (by omega) hS0)
      obtain ⟨a, ha⟩ := hdvd (c + t) (c + t + 1) (Nat.le_succ _)
      have hap : a ∣ p := by
        rw [ha] at hd1
        exact (Nat.mul_dvd_mul_iff_left (hpos _)).1 hd1
      rcases (Nat.dvd_prime hp).1 hap with rfl | rfl
      · exact absurd ((hS _ _).2 (by rw [ha, mul_one])) hnot
      · refine ⟨?_, ?_⟩
        · rw [show c + (t + 1) = c + t + 1 by omega, ha, heq]
          ring
        · rw [show c + (t + 1) + 1 = c + t + 2 by omega, show c + (t + 1) = c + t + 1 by omega,
            ha]
          exact hnext
  intro i hi
  by_cases hic : c ≤ i
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hic
    rw [(hgrow t).1, hcs, Nat.add_sub_cancel_left]
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero, one_mul]
    exact Nat.dvd_antisymm (hcs ▸ hdvd i c (by omega)) (hdvd s i hi)

/- A greatest level with an unchanged value exists once the levels with that value are bounded. -/
private theorem exists_isGreatest_level (f : ℕ → ℕ) (s B : ℕ)
    (hB : ∀ c, f c = f s → c ≤ B) : ∃ c, IsGreatest {c | s ≤ c ∧ f c = f s} c := by
  have hne : ({c | s ≤ c ∧ f c = f s} : Set ℕ).Nonempty := ⟨s, le_rfl, rfl⟩
  have hbdd : BddAbove {c | s ≤ c ∧ f c = f s} := ⟨B, fun c hc => hB c hc.2⟩
  exact ⟨sSup _, Nat.sSup_mem hne hbdd, fun c hc => le_csSup hbdd hc⟩

/- A nonzero integer is divisible only by boundedly many powers of `p > 1`. -/
private theorem le_natAbs_of_pow_dvd {p c : ℕ} (hp : 1 < p) {z : ℤ} (hz : z ≠ 0)
    (h : (p : ℤ) ^ c ∣ z) : c ≤ z.natAbs := by
  have h1 : p ^ c ∣ z.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr h
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
  exact (Nat.lt_pow_self hp).le.trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) h1)

/- The lifting law in the form of the statement, for a period-like function `F` of the
modulus. -/
private theorem prime_pow_law (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) {F : ℕ → ℕ} {p : ℕ} (hp : p.Prime)
    {S : ℕ → ℕ → Prop} (hS : ∀ j n, S j n ↔ F (p ^ j) ∣ n) (hpos : ∀ j, 0 < F (p ^ j))
    (hU : ∀ j n, S j n → (p : ℤ) ^ j ∣ lucasU params n)
    (hmono : ∀ j n, S (j + 1) n → S j n)
    (hup : ∀ j n, 1 ≤ j → S j n → S (j + 1) (n * p))
    (hexact : ∀ j n, 1 ≤ j → (p ≠ 2 ∨ 2 ≤ j) → S j n → ¬ S (j + 1) n → ¬ S (j + 2) (n * p)) :
    ∃ c, IsGreatest {c | 1 ≤ c ∧ F (p ^ c) = F p} c ∧
      (p ^ c ≠ 2 → ∀ i, 1 ≤ i → F (p ^ i) = p ^ (i - c) * F p) ∧
      (p ^ c = 2 → ∃ d, IsGreatest {d | 2 ≤ d ∧ F (2 ^ d) = F 4} d ∧
        ∀ i, 2 ≤ i → F (2 ^ i) = 2 ^ max (i + 1 - d) 1 * F 2) := by
  set f : ℕ → ℕ := fun j => F (p ^ j) with hf
  have hbound (s : ℕ) : ∃ B, ∀ c, f c = f s → c ≤ B := by
    refine ⟨(lucasU params (f s)).natAbs, fun c hc => ?_⟩
    have hSc : S c (f s) := (hS c _).2 (by simp only [hf] at hc ⊢; rw [hc])
    exact le_natAbs_of_pow_dvd hp.one_lt
      (lucasU_ne_zero_of_nondegenerate params hnd (hpos s)) (hU c _ hSc)
  have hS' : ∀ j n, S j n ↔ f j ∣ n := hS
  obtain ⟨B, hB⟩ := hbound 1
  obtain ⟨c, hc⟩ := exists_isGreatest_level f 1 B hB
  have hf1 : f 1 = F p := by simp [hf]
  have hcset : IsGreatest {c | 1 ≤ c ∧ F (p ^ c) = F p} c := by
    simpa only [hf, pow_one] using hc
  refine ⟨c, hcset, ?_, ?_⟩
  · intro hc2 i hi
    have hc1 : 1 ≤ c := hc.1.1
    have hj₀ : ∀ j n, c ≤ j → S j n → ¬ S (j + 1) n → ¬ S (j + 2) (n * p) := by
      intro j n hj
      apply hexact j n (by omega)
      by_cases hp2 : p = 2
      · right
        subst hp2
        by_contra hlt
        exact hc2 (by rw [show c = 1 by omega, pow_one])
      · exact Or.inl hp2
    have := lift_law hp hS' hpos hmono (fun j n hj => hup j n hj) hj₀ hc le_rfl i hi
    simpa only [hf, pow_one] using this
  · intro hc2
    have hp2 : p = 2 := by
      have hdvd : p ∣ 2 := hc2 ▸ dvd_pow_self p (by have := hc.1.1; omega)
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hdvd
    subst hp2
    have hc1 : c = 1 := by
      have h1 : 2 ^ c = 2 ^ 1 := by rw [hc2, pow_one]
      exact Nat.pow_right_injective le_rfl h1
    obtain ⟨B2, hB2⟩ := hbound 2
    obtain ⟨d, hd⟩ := exists_isGreatest_level f 2 B2 hB2
    have h4 : f 2 = F 4 := by simp [hf]
    refine ⟨d, by simpa only [hf, show (2 : ℕ) ^ 2 = 4 by norm_num] using hd, ?_⟩
    have hlaw := lift_law Nat.prime_two hS' hpos hmono (fun j n hj => hup j n (by omega))
      (fun j n hj => hexact j n (by have := hd.1.1; omega) (Or.inr (by have := hd.1.1; omega)))
      hd le_rfl
    have hf2 : f 2 = 2 * f 1 := by
      have hd1 : f 2 ∣ f 1 * 2 := (hS' _ _).1 (hup 1 _ le_rfl ((hS' _ _).2 dvd_rfl))
      have hd2 : f 1 ∣ f 2 := (hS' _ _).1 (hmono 1 _ ((hS' _ _).2 dvd_rfl))
      obtain ⟨a, ha⟩ := hd2
      have hap : a ∣ 2 := by
        rw [ha] at hd1
        exact (Nat.mul_dvd_mul_iff_left (hpos _)).1 hd1
      rcases (Nat.dvd_prime Nat.prime_two).1 hap with rfl | rfl
      · exfalso
        have := hc.2 (show (2 : ℕ) ∈ {c | 1 ≤ c ∧ f c = f 1} from
          ⟨by norm_num, by rw [ha, mul_one]⟩)
        omega
      · rw [ha, mul_comm]
    intro i hi
    have := hlaw i hi
    simp only [hf] at this hf2
    rw [this, hf2, ← mul_assoc, ← pow_succ, pow_one]
    congr 2
    omega

/- Euler's criterion over the integers. -/
private theorem pow_half_modEq_jacobiSym {p : ℕ} (hp : p.Prime) (a : ℤ) :
    a ^ (p / 2) ≡ jacobiSym a p [ZMOD p] := by
  have := Fact.mk hp
  rw [← ZMod.intCast_eq_intCast_iff, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow]
  push_cast
  rfl

/- The Jacobi symbol of `Q` at a prime not dividing `Q` is `1` or `-1`. -/
private theorem jacobiSym_ne_zero {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    jacobiSym a p ≠ 0 := by
  have := Fact.mk hp
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  intro h
  exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ((legendreSym.eq_zero_iff p a).1 h))

/- The level `p - (D/p)` as a natural number. -/
private theorem toNat_sub_jacobiSym {p : ℕ} (hp : p.Prime) (a : ℤ) :
    (((p : ℤ) - jacobiSym a p).toNat : ℤ) = (p : ℤ) - jacobiSym a p := by
  have hp2 := hp.two_le
  apply Int.toNat_of_nonneg
  rcases jacobiSym.trichotomy a p with h | h | h <;> rw [h] <;> omega

open MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted in
/- For an odd prime `p ∤ Q` with `(D/p) = 1`, `U_p ≡ 1 (mod p)`. -/
private theorem lucasU_prime_modEq_one (params : LucasSequenceParams) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hpq : ¬ (p : ℤ) ∣ params.q)
    (hD : jacobiSym (params.p ^ 2 - 4 * params.q) p = 1) :
    (p : ℤ) ∣ lucasU params p - 1 := by
  have H := lucasRankOfAppearance_properties params
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  set n := p / 2 with hn
  have hpn : p = 2 * n + 1 := by omega
  have htoNat : ((p : ℤ) - jacobiSym (params.p ^ 2 - 4 * params.q) p).toNat = 2 * n := by
    rw [hD]; omega
  have hU2n : (p : ℤ) ∣ lucasU params (2 * n) := by
    have := H.2.1 p hp hp2 hpq
    rwa [htoNat] at this
  have hE := pow_half_modEq_jacobiSym hp params.q
  rw [← hn] at hE
  have hadd := lucasU_add_eq_mul_lucasV_sub params (m := n + 1) (n := n) (Nat.le_succ n)
  rw [show n + 1 + n = 2 * n + 1 by ring, show n + 1 - n = 1 by omega, lucasU_one,
    mul_one] at hadd
  rw [show lucasU params p = lucasU params (2 * n + 1) from congrArg _ hpn, hadd]
  have hnot2QD : ¬ (p : ℤ) ∣ 2 * params.q * (params.p ^ 2 - 4 * params.q) := by
    intro h
    have hp' := Nat.prime_iff_prime_int.mp hp
    rcases hp'.dvd_or_dvd h with h1 | h1
    · rcases hp'.dvd_or_dvd h1 with h2 | h2
      · have : p ∣ 2 := by exact_mod_cast h2
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
      · exact hpq h2
    · have := Fact.mk hp
      have h0 : jacobiSym (params.p ^ 2 - 4 * params.q) p = 0 := by
        rw [← jacobiSym.legendreSym.to_jacobiSym]
        exact (legendreSym.eq_zero_iff p _).2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h1)
      rw [hD] at h0
      exact one_ne_zero h0
  have hL := H.2.2.2.1 p hp hnot2QD
  rw [htoNat, show 2 * n / 2 = n by omega] at hL
  by_cases hQ : jacobiSym params.q p = 1
  · have hUn := hL.2 hQ
    rw [hQ] at hE
    have hc := lucasU_cassini params n
    have hv := lucasV_eq_two_mul_lucasU_add_one_sub params n
    rw [hv]
    have key : lucasU params (n + 1) * (2 * lucasU params (n + 1) - params.p * lucasU params n) -
        params.q ^ n - 1 = (params.q ^ n - 1) + lucasU params n *
          (2 * lucasU params (n + 2) - params.p * lucasU params (n + 1)) := by
      linear_combination 2 * hc
    rw [key]
    exact dvd_add (Int.ModEq.dvd hE.symm) (dvd_mul_of_dvd_left hUn _)
  · have hQm : jacobiSym params.q p = -1 := by
      rcases jacobiSym.trichotomy params.q p with h | h | h
      · exact absurd h (jacobiSym_ne_zero hp hpq)
      · exact absurd h hQ
      · exact h
    rw [hQm] at hE
    have hUn : ¬ (p : ℤ) ∣ lucasU params n := fun h => hQ (hL.1 h)
    have hVn : (p : ℤ) ∣ lucasV params n := by
      rw [lucasU_two_mul_eq_lucasU_mul_lucasV] at hU2n
      exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hU2n).resolve_left hUn
    rw [show lucasU params (n + 1) * lucasV params n - params.q ^ n - 1 =
      lucasU params (n + 1) * lucasV params n - (params.q ^ n - (-1)) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hVn _) (Int.ModEq.dvd hE.symm)

/- `p^j` is coprime to `Q` when `p ∤ Q`. -/
private theorem isCoprime_prime_pow {p : ℕ} (hp : p.Prime) {q : ℤ} (hpq : ¬ (p : ℤ) ∣ q)
    (j : ℕ) : IsCoprime ((p ^ j : ℕ) : ℤ) q := by
  rw [Nat.cast_pow]
  exact ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hpq).pow_left

/- The lifting law (viii) for the period. -/
private theorem period_law (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) {p : ℕ} (hp : p.Prime)
    (hpq : ¬ (p : ℤ) ∣ params.q) :
    ∃ e, IsGreatest {e | 1 ≤ e ∧ lucasUPeriod params (p ^ e) = lucasUPeriod params p} e ∧
      (p ^ e ≠ 2 → ∀ i, 1 ≤ i →
        lucasUPeriod params (p ^ i) = p ^ (i - e) * lucasUPeriod params p) ∧
      (p ^ e = 2 → ∃ g, IsGreatest {g | 2 ≤ g ∧
          lucasUPeriod params (2 ^ g) = lucasUPeriod params 4} g ∧
        ∀ i, 2 ≤ i → lucasUPeriod params (2 ^ i) =
          2 ^ max (i + 1 - g) 1 * lucasUPeriod params 2) :=
  prime_pow_law params hnd (F := lucasUPeriod params) hp
    (S := fun j n => (((p ^ j : ℕ) : ℤ) : LucasRing params) ∣ lucasRoot params ^ n - 1)
    (fun j n => (period_dvd_iff_root params _ n).symm)
    (fun j => (lucasUPeriod_isPeriod_of_secondOrder params _ (pow_pos hp.pos j)
      (isCoprime_prime_pow hp hpq j) _ (lucasU_add_two params)).1)
    (fun j n h => by
      have := ((dvd_root_pow_sub_one_iff params _ n).1 h).1
      rwa [Nat.cast_pow] at this)
    (fun j n h => (map_dvd (Int.castRingHom (LucasRing params))
      (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (Nat.le_succ j)))).trans h)
    (fun j n hj h => root_pow_lift params hp hj h)
    (fun j n hj hcond h hn => root_pow_lift_exact params hp hj hcond h hn)

/- The lifting law (vii) for the restricted period. -/
private theorem restricted_law (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) {p : ℕ} (hp : p.Prime)
    (hpq : ¬ (p : ℤ) ∣ params.q) :
    ∃ c, IsGreatest {c | 1 ≤ c ∧
        lucasURestrictedPeriod params (p ^ c) = lucasURestrictedPeriod params p} c ∧
      (p ^ c ≠ 2 → ∀ i, 1 ≤ i →
        lucasURestrictedPeriod params (p ^ i) = p ^ (i - c) * lucasURestrictedPeriod params p) ∧
      (p ^ c = 2 → ∃ d, IsGreatest {d | 2 ≤ d ∧
          lucasURestrictedPeriod params (2 ^ d) = lucasURestrictedPeriod params 4} d ∧
        ∀ i, 2 ≤ i → lucasURestrictedPeriod params (2 ^ i) =
          2 ^ max (i + 1 - d) 1 * lucasURestrictedPeriod params 2) := by
  by_cases hp2 : p = 2
  · subst hp2
    have hq2 : ¬ (2 : ℤ) ∣ params.q := by exact_mod_cast hpq
    exact prime_pow_law params hnd (F := lucasURestrictedPeriod params) Nat.prime_two
      (S := fun j n => (2 : ℤ) ^ j ∣ lucasU params n)
      (fun j n => by
        rw [restricted_dvd_iff params (pow_pos two_pos j)
          (isCoprime_prime_pow Nat.prime_two hpq j), Nat.cast_pow, Nat.cast_ofNat])
      (fun j => (lucasUPeriod_isPeriod_of_secondOrder params _ (pow_pos two_pos j)
        (isCoprime_prime_pow Nat.prime_two hpq j) _ (lucasU_add_two params)).2.1)
      (fun j n h => by simpa using h)
      (fun j n h => (pow_dvd_pow 2 (Nat.le_succ j)).trans h)
      (fun j n hj h => two_pow_lift params hj h)
      (fun j n hj hcond h hn => two_pow_lift_exact params hq2 (hcond.resolve_left (by simp)) h hn)
  · have H5 := (lucasRankOfAppearance_properties params).2.2.2.2.1
    have hcop := isCoprime_prime_pow hp hpq
    have hcop1 : IsCoprime ((p : ℕ) : ℤ) params.q := by simpa using hcop 1
    set f : ℕ → ℕ := fun j => lucasURestrictedPeriod params (p ^ j) with hf
    have hpos1 : 0 < f 1 := (lucasUPeriod_isPeriod_of_secondOrder params _ (pow_pos hp.pos 1)
      (hcop 1) _ (lucasU_add_two params)).2.1
    have hB : ∀ c, f c = f 1 → c ≤ (lucasU params (f 1)).natAbs := by
      intro c hc
      have h1 : (((p ^ c : ℕ) : ℤ)) ∣ lucasU params (f 1) :=
        (restricted_dvd_iff params (pow_pos hp.pos c) (hcop c) _).1
          (by simp only [hf] at hc ⊢; rw [hc])
      rw [Nat.cast_pow] at h1
      exact le_natAbs_of_pow_dvd hp.one_lt (lucasU_ne_zero_of_nondegenerate params hnd hpos1) h1
    obtain ⟨c, hc⟩ := exists_isGreatest_level f 1 _ hB
    have hcset : IsGreatest {c | 1 ≤ c ∧
        lucasURestrictedPeriod params (p ^ c) = lucasURestrictedPeriod params p} c := by
      simpa only [hf, pow_one] using hc
    refine ⟨c, hcset, fun _ i hi => ?_, fun h2 => ?_⟩
    · have hkc : lucasRankOfAppearance params (p ^ c) = lucasRankOfAppearance params p := by
        rw [← restricted_eq_rank params (hcop c), ← restricted_eq_rank params hcop1]
        exact hcset.1.2
      have hnext : lucasRankOfAppearance params (p ^ (c + 1)) ≠ lucasRankOfAppearance params p := by
        rw [← restricted_eq_rank params (hcop (c + 1)), ← restricted_eq_rank params hcop1]
        intro h
        have := hcset.2 (show c + 1 ∈ {c | 1 ≤ c ∧ lucasURestrictedPeriod params (p ^ c) =
          lucasURestrictedPeriod params p} from ⟨by omega, h⟩)
        omega
      have := H5 p c hp hp2 hpq hkc hnext i hi
      rwa [← restricted_eq_rank params (hcop i), ← restricted_eq_rank params hcop1] at this
    · exfalso
      have hdvd : p ∣ 2 := h2 ▸ dvd_pow_self p (by have := hcset.1.1; omega)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hdvd)

/-- **Periods of a Lucas sequence modulo a prime.** Let $U = U(P, Q)$ be a nondegenerate Lucas
sequence with discriminant $D = P^2 - 4Q$, and let $p$ be a prime. Write $\pi_U(m)$ and
$\rho_U(m)$ for the least period and the least restricted period of $U$ modulo $m$, and
$\left(\frac{x}{p}\right)$ for the Jacobi symbol.
(i) If $p \nmid 2QD$, then $\rho_U(p) > 1$, $\rho_U(p) \mid p - \left(\frac{D}{p}\right)$,
$\rho_U(p) \mid \pi_U(p)$ and $\pi_U(p) / \rho_U(p) \mid p - 1$; if $p = 2$ and $2 \nmid QD$,
then $\pi_U(2) = 3$.
(ii) If $p \nmid 2QD$, then $\rho_U(p) \mid \left(p - \left(\frac{D}{p}\right)\right) / 2$ if and
only if $\left(\frac{Q}{p}\right) = 1$.
(iii) If $p \nmid Q$ and $p \mid D$, then $\rho_U(p) = p$ and $\pi_U(p) \mid p (p - 1)$.
(iv) If $p \nmid 2Q$ and $\left(\frac{D}{p}\right) = 1$, then $\pi_U(p) \mid p - 1$.
(v) If $p \nmid 2Q$ and $\left(\frac{D}{p}\right) = -1$, then $\pi_U(p) \mid p^2 - 1$ and every
prime factor $\ell$ of $\pi_U(p)$ satisfies $2 \ell \le p + 1$.
(vi) If $p \nmid Q$ and $p \mid D$, then $p \mid \pi_U(p)$ and every prime factor of $\pi_U(p)$
is at most $p$.
(vii) If $p \nmid Q$, there is a largest $c \ge 1$ with $\rho_U(p^c) = \rho_U(p)$. If
$p^c \ne 2$, then $\rho_U(p^i) = p^{\max(i - c, 0)} \rho_U(p)$ for every $i \ge 1$. If
$p^c = 2$, there is a largest $d \ge 2$ with $\rho_U(2^d) = \rho_U(4)$, and
$\rho_U(2^i) = 2^{\max(i + 1 - d, 1)} \rho_U(2)$ for every $i \ge 2$.
(viii) If $p \nmid Q$, there is a largest $e \ge 1$ with $\pi_U(p^e) = \pi_U(p)$. If
$p^e \ne 2$, then $\pi_U(p^i) = p^{\max(i - e, 0)} \pi_U(p)$ for every $i \ge 1$. If
$p^e = 2$, there is a largest $g \ge 2$ with $\pi_U(2^g) = \pi_U(4)$, and
$\pi_U(2^i) = 2^{\max(i + 1 - g, 1)} \pi_U(2)$ for every $i \ge 2$.
(ix) $\rho_U(1) = \pi_U(1) = 1$.

In the paper's notation $W(n + 2) = a W(n + 1) + b W(n)$ one has $a = P$ and $b = -Q$. The claim
$\pi_U(p) / \rho_U(p) \mid p - 1$, printed under "if $p \ge 2$", is stated here under the
hypothesis $p \nmid 2QD$ of (i).

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 1.4
(`integers-2024-A36-thm-1-4`). -/
public theorem lucasUPeriod_prime_properties (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) (p : ℕ) (hp : p.Prime) :
    (¬ (p : ℤ) ∣ 2 * params.q * (params.p ^ 2 - 4 * params.q) →
      1 < lucasURestrictedPeriod params p ∧
      ((lucasURestrictedPeriod params p : ℕ) : ℤ) ∣
        p - jacobiSym (params.p ^ 2 - 4 * params.q) p ∧
      lucasURestrictedPeriod params p ∣ lucasUPeriod params p ∧
      lucasUPeriod params p / lucasURestrictedPeriod params p ∣ p - 1) ∧
    (p = 2 → ¬ (2 : ℤ) ∣ params.q * (params.p ^ 2 - 4 * params.q) →
      lucasUPeriod params 2 = 3) ∧
    (¬ (p : ℤ) ∣ 2 * params.q * (params.p ^ 2 - 4 * params.q) →
      (((lucasURestrictedPeriod params p : ℕ) : ℤ) ∣
          (p - jacobiSym (params.p ^ 2 - 4 * params.q) p) / 2 ↔
        jacobiSym params.q p = 1)) ∧
    (¬ (p : ℤ) ∣ params.q → (p : ℤ) ∣ params.p ^ 2 - 4 * params.q →
      lucasURestrictedPeriod params p = p ∧ lucasUPeriod params p ∣ p * (p - 1)) ∧
    (¬ (p : ℤ) ∣ 2 * params.q → jacobiSym (params.p ^ 2 - 4 * params.q) p = 1 →
      lucasUPeriod params p ∣ p - 1) ∧
    (¬ (p : ℤ) ∣ 2 * params.q → jacobiSym (params.p ^ 2 - 4 * params.q) p = -1 →
      lucasUPeriod params p ∣ p ^ 2 - 1 ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ lucasUPeriod params p → 2 * ℓ ≤ p + 1) ∧
    (¬ (p : ℤ) ∣ params.q → (p : ℤ) ∣ params.p ^ 2 - 4 * params.q →
      p ∣ lucasUPeriod params p ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ lucasUPeriod params p → ℓ ≤ p) ∧
    (¬ (p : ℤ) ∣ params.q →
      ∃ c, IsGreatest {c | 1 ≤ c ∧
          lucasURestrictedPeriod params (p ^ c) = lucasURestrictedPeriod params p} c ∧
        (p ^ c ≠ 2 → ∀ i, 1 ≤ i →
          lucasURestrictedPeriod params (p ^ i) = p ^ (i - c) * lucasURestrictedPeriod params p) ∧
        (p ^ c = 2 → ∃ d, IsGreatest {d | 2 ≤ d ∧
            lucasURestrictedPeriod params (2 ^ d) = lucasURestrictedPeriod params 4} d ∧
          ∀ i, 2 ≤ i → lucasURestrictedPeriod params (2 ^ i) =
            2 ^ max (i + 1 - d) 1 * lucasURestrictedPeriod params 2)) ∧
    (¬ (p : ℤ) ∣ params.q →
      ∃ e, IsGreatest {e | 1 ≤ e ∧ lucasUPeriod params (p ^ e) = lucasUPeriod params p} e ∧
        (p ^ e ≠ 2 → ∀ i, 1 ≤ i →
          lucasUPeriod params (p ^ i) = p ^ (i - e) * lucasUPeriod params p) ∧
        (p ^ e = 2 → ∃ g, IsGreatest {g | 2 ≤ g ∧
            lucasUPeriod params (2 ^ g) = lucasUPeriod params 4} g ∧
          ∀ i, 2 ≤ i → lucasUPeriod params (2 ^ i) =
            2 ^ max (i + 1 - g) 1 * lucasUPeriod params 2)) ∧
    lucasURestrictedPeriod params 1 = 1 ∧ lucasUPeriod params 1 = 1 := by
  have H := lucasRankOfAppearance_properties params
  have hp' := Nat.prime_iff_prime_int.mp hp
  have cop : ¬ (p : ℤ) ∣ params.q → IsCoprime ((p : ℕ) : ℤ) params.q := fun h => by
    simpa using isCoprime_prime_pow hp h 1
  have hp2of : ∀ x : ℤ, ¬ (p : ℤ) ∣ 2 * x → p ≠ 2 := by
    rintro x hx rfl
    exact hx (dvd_mul_right _ _)
  have hqof : ∀ x : ℤ, ¬ (p : ℤ) ∣ 2 * params.q * x → ¬ (p : ℤ) ∣ params.q := fun x hx hd =>
    hx (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd 2) _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, restricted_law params hnd hp, period_law params hnd hp,
    ?_, ?_⟩
  · -- (i)
    intro h
    have hp2 : p ≠ 2 := hp2of _ (by rwa [mul_assoc] at h)
    have hq := hqof _ h
    have hc := cop hq
    have hρpos := (lucasUPeriod_isPeriod_of_secondOrder params p hp.pos hc _
      (lucasU_add_two params)).2.1
    refine ⟨?_, ?_, restricted_dvd_period params hp.pos hc, ?_⟩
    · by_contra hle
      have h1 : lucasURestrictedPeriod params p = 1 := by omega
      have := (restricted_dvd_iff params hp.pos hc 1).1 (by rw [h1])
      rw [lucasU_one] at this
      exact hp'.not_dvd_one this
    · have hd := (restricted_dvd_iff params hp.pos hc _).2 (H.2.1 p hp hp2 hq)
      rw [← toNat_sub_jacobiSym hp]
      exact_mod_cast hd
    · have h1 := period_dvd_mul_restricted params hp hc
      obtain ⟨k, hk⟩ := restricted_dvd_period params hp.pos hc
      rw [hk, Nat.mul_div_cancel_left _ hρpos]
      rw [hk, mul_comm (p - 1)] at h1
      exact (Nat.mul_dvd_mul_iff_left hρpos).1 h1
  · -- (i), the prime `2`
    rintro rfl h2
    have hD : ¬ (2 : ℤ) ∣ params.p ^ 2 - 4 * params.q := fun hd => h2 (dvd_mul_of_dvd_right hd _)
    have hq : ¬ (2 : ℤ) ∣ params.q := fun hd => h2 (dvd_mul_of_dvd_left hd _)
    have hP : ¬ (2 : ℤ) ∣ params.p := fun hd =>
      hD (dvd_sub (dvd_pow hd two_ne_zero) ⟨2 * params.q, by ring⟩)
    obtain ⟨a, ha⟩ := Int.not_even_iff_odd.mp (fun he => hP (even_iff_two_dvd.mp he))
    obtain ⟨b, hb⟩ := Int.not_even_iff_odd.mp (fun he => hq (even_iff_two_dvd.mp he))
    have hU3 : lucasU params 3 = params.p ^ 2 - params.q := by simp [lucasU]; ring
    have hU4 : lucasU params 4 = params.p ^ 3 - 2 * params.p * params.q := by simp [lucasU]; ring
    have h3 : lucasUPeriod params 2 ∣ 3 := by
      rw [lucasUPeriod_dvd_iff, show 3 + 1 = 4 by rfl, hU3, hU4, ha, hb]
      push_cast
      exact ⟨⟨2 * a ^ 2 + 2 * a - b, by ring⟩,
        ⟨4 * a ^ 3 + 6 * a ^ 2 + a - 4 * a * b - 2 * b - 1, by ring⟩⟩
    have h1 : lucasUPeriod params 2 ≠ 1 := by
      intro h
      have := ((lucasUPeriod_dvd_iff params 2 1).1 (by rw [h])).1
      rw [lucasU_one] at this
      norm_num at this
    rcases (Nat.dvd_prime Nat.prime_three).1 h3 with h | h
    · exact absurd h h1
    · exact h
  · -- (ii)
    intro h
    have hq := hqof _ h
    have hc := cop hq
    rw [← H.2.2.2.1 p hp h, ← restricted_dvd_iff params hp.pos hc,
      show ((p : ℤ) - jacobiSym (params.p ^ 2 - 4 * params.q) p) / 2 =
        ((((p : ℤ) - jacobiSym (params.p ^ 2 - 4 * params.q) p).toNat / 2 : ℕ) : ℤ) by
        rw [Int.natCast_div, toNat_sub_jacobiSym hp]
        rfl]
    exact Int.natCast_dvd_natCast
  · -- (iii)
    intro hq hD
    have hc := cop hq
    have hρ : lucasURestrictedPeriod params p = p := by
      rw [restricted_eq_rank params hc]
      exact H.2.2.1 p hp hD hq
    refine ⟨hρ, ?_⟩
    have := period_dvd_mul_restricted params hp hc
    rwa [hρ, mul_comm] at this
  · -- (iv)
    intro h hD
    have hp2 : p ≠ 2 := hp2of _ h
    have hq : ¬ (p : ℤ) ∣ params.q := fun hd => h (dvd_mul_of_dvd_right hd 2)
    rw [lucasUPeriod_dvd_iff]
    constructor
    · have := H.2.1 p hp hp2 hq
      rwa [show ((p : ℤ) - jacobiSym (params.p ^ 2 - 4 * params.q) p).toNat = p - 1 by
        rw [hD]; omega] at this
    · rw [show p - 1 + 1 = p by have := hp.two_le; omega]
      exact lucasU_prime_modEq_one params hp hp2 hq hD
  · -- (v)
    intro h hD
    have hp2 : p ≠ 2 := hp2of _ h
    have hq : ¬ (p : ℤ) ∣ params.q := fun hd => h (dvd_mul_of_dvd_right hd 2)
    have hc := cop hq
    have hρ : lucasURestrictedPeriod params p ∣ p + 1 := by
      apply (restricted_dvd_iff params hp.pos hc _).2
      have := H.2.1 p hp hp2 hq
      rwa [show ((p : ℤ) - jacobiSym (params.p ^ 2 - 4 * params.q) p).toNat = p + 1 by
        rw [hD]; omega] at this
    have hπ : lucasUPeriod params p ∣ (p - 1) * (p + 1) :=
      (period_dvd_mul_restricted params hp hc).trans (Nat.mul_dvd_mul_left _ hρ)
    have hsq : p ^ 2 - 1 = (p - 1) * (p + 1) := by
      obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
      rw [Nat.add_sub_cancel, show (r + 1) ^ 2 = r * (r + 1 + 1) + 1 by ring, Nat.add_sub_cancel]
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    have h3 : 3 ≤ p := by have := hp.two_le; omega
    refine ⟨hsq ▸ hπ, fun ℓ hℓ hℓd => ?_⟩
    by_cases hl2 : ℓ = 2
    · subst hl2
      omega
    · have hcop2 : Nat.Coprime 2 ℓ := (Nat.coprime_primes Nat.prime_two hℓ).2 (Ne.symm hl2)
      rcases (Nat.Prime.dvd_mul hℓ).1 (hℓd.trans hπ) with h1 | h1
      · have := Nat.le_of_dvd (by omega) (hcop2.mul_dvd_of_dvd_of_dvd (by omega) h1)
        omega
      · have := Nat.le_of_dvd (by omega) (hcop2.mul_dvd_of_dvd_of_dvd (by omega) h1)
        omega
  · -- (vi)
    intro hq hD
    have hc := cop hq
    have hρ : lucasURestrictedPeriod params p = p := by
      rw [restricted_eq_rank params hc]
      exact H.2.2.1 p hp hD hq
    have hπ : lucasUPeriod params p ∣ (p - 1) * p := by
      have := period_dvd_mul_restricted params hp hc
      rwa [hρ] at this
    have hpπ := restricted_dvd_period params hp.pos hc
    rw [hρ] at hpπ
    refine ⟨hpπ, fun ℓ hℓ hℓd => ?_⟩
    rcases (Nat.Prime.dvd_mul hℓ).1 (hℓd.trans hπ) with h1 | h1
    · have := Nat.le_of_dvd (by have := hp.two_le; omega) h1
      omega
    · exact Nat.le_of_dvd hp.pos h1
  · -- (ix)
    have hpos := (lucasUPeriod_isPeriod_of_secondOrder params 1 one_pos
      (by simpa using isCoprime_one_left) _ (lucasU_add_two params)).2.1
    exact le_antisymm (lucasURestrictedPeriod_le_of_return params 1 1 one_pos (by simp)
      (by simpa using isCoprime_one_right)) hpos
  · exact Function.minimalPeriod_eq_one_iff_isFixedPt.mpr (Subsingleton.elim _ _)

end

end MetaMathlibExt
