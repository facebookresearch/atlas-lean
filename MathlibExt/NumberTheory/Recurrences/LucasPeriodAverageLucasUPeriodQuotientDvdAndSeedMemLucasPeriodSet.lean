/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Period quotients and seeds of `S(U)`

This module proves `lucasUPeriod_quotient_dvd_and_seed_mem_lucasPeriodSet`: for a
nondegenerate Lucas sequence with `Q = -1`, `Q = 1`, or `Q` odd and `P = -Q - 1`, the
restricted period divides the full period at every prime not dividing `Q`, with quotient
dividing `4` if `Q = -1` and dividing `2` otherwise, and the seeds `1`, `6`, `24`, `12`
and `2` lie in the period set under the stated congruence conditions. The proof iterates
the restricted-period shift, bounds the multiplier order with Cassini's identity when
`Q = -1` or `Q = 1` and with the shift of the solution `(-1)^j` when `Q` is odd and
`P = -Q - 1`, and checks each seed by a closed residue-orbit computation.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 4.3.
-/

namespace MetaMathlibExt

/-- Iterating the restricted-period shift multiplies by powers of the multiplier. -/
private theorem lucasU_shift_pow (params : LucasSequenceParams) (m ρ : ℕ) (M : ℤ)
    (hshift : ∀ n, lucasU params (n + ρ) ≡ M * lucasU params n [ZMOD m]) :
    ∀ a b : ℕ, lucasU params (ρ * a + b) ≡ M ^ a * lucasU params b [ZMOD m] := by
  intro a b
  induction a with
  | zero => simp
  | succ a ih =>
    calc lucasU params (ρ * (a + 1) + b)
        ≡ M * lucasU params (ρ * a + b) [ZMOD m] := by
          rw [show ρ * (a + 1) + b = (ρ * a + b) + ρ by ring]
          exact hshift _
      _ ≡ M * (M ^ a * lucasU params b) [ZMOD m] := (Int.ModEq.refl M).mul ih
      _ ≡ M ^ (a + 1) * lucasU params b [ZMOD m] := by
          have heq : M * (M ^ a * lucasU params b) =
              M ^ (a + 1) * lucasU params b := by
            rw [pow_succ']; ring
          rw [heq]

/-- A full return of the Lucas pair is a multiple of the restricted period. -/
private theorem restrictedPeriod_dvd_of_full_return (params : LucasSequenceParams)
    (m ρ : ℕ) (M : ℤ) (hρpos : 0 < ρ)
    (hiter : ∀ a b : ℕ, lucasU params (ρ * a + b) ≡ M ^ a * lucasU params b [ZMOD m])
    (hM1 : IsCoprime M (m : ℤ))
    (hmin : ∀ b : ℕ, 0 < b → (m : ℤ) ∣ lucasU params b →
      IsCoprime (lucasU params (b + 1)) (m : ℤ) → ρ ≤ b)
    (r : ℕ) (hzero : (m : ℤ) ∣ lucasU params r)
    (hone : (m : ℤ) ∣ lucasU params (r + 1) - 1) : ρ ∣ r := by
  have hMcop : ∀ a : ℕ, IsCoprime (M ^ a) (m : ℤ) := fun a => hM1.pow_left
  have hmod0 : r % ρ = 0 := by
    by_contra hne
    have hpos : 0 < r % ρ := Nat.pos_of_ne_zero hne
    have hlt : r % ρ < ρ := Nat.mod_lt _ hρpos
    have hUb : (m : ℤ) ∣ lucasU params (r % ρ) := by
      have h := hiter (r / ρ) (r % ρ)
      rw [Nat.div_add_mod] at h
      have h0 : lucasU params r ≡ 0 [ZMOD (m : ℤ)] := Int.modEq_zero_iff_dvd.mpr hzero
      have hmul : M ^ (r / ρ) * lucasU params (r % ρ) ≡ 0 [ZMOD (m : ℤ)] :=
        h.symm.trans h0
      have hdvd : (m : ℤ) ∣ M ^ (r / ρ) * lucasU params (r % ρ) :=
        Int.modEq_zero_iff_dvd.mp hmul
      rw [mul_comm (M ^ (r / ρ)) _] at hdvd
      exact IsCoprime.dvd_of_dvd_mul_right (hMcop (r / ρ)).symm hdvd
    have hcopb : IsCoprime (lucasU params (r % ρ + 1)) (m : ℤ) := by
      have h := hiter (r / ρ) (r % ρ + 1)
      have heq : ρ * (r / ρ) + (r % ρ + 1) = r + 1 := by
        rw [← add_assoc, Nat.div_add_mod r ρ]
      rw [heq] at h
      have h1 : lucasU params (r + 1) ≡ 1 [ZMOD (m : ℤ)] :=
        (Int.modEq_of_dvd hone).symm
      have hmul1 : M ^ (r / ρ) * lucasU params (r % ρ + 1) ≡ 1 [ZMOD (m : ℤ)] :=
        h.symm.trans h1
      have hdvd1 : (m : ℤ) ∣ 1 - M ^ (r / ρ) * lucasU params (r % ρ + 1) :=
        Int.modEq_iff_dvd.mp hmul1
      obtain ⟨t, ht⟩ := hdvd1
      refine ⟨M ^ (r / ρ), t, ?_⟩
      linear_combination -ht
    have hle := hmin _ hpos hUb hcopb
    omega
  have hdivmod := Nat.div_add_mod r ρ
  rw [hmod0, add_zero] at hdivmod
  exact ⟨r / ρ, hdivmod.symm⟩

/-- The period divides the modulus when the Lucas pair returns there. -/
private theorem period_dvd_of_orbit_return (params : LucasSequenceParams) (m : ℕ)
    (cP cQ : ZMod m) (hPc : (params.p : ZMod m) = cP) (hQc : (params.q : ZMod m) = cQ)
    (hret : (fun x : ZMod m × ZMod m => (x.2, cP * x.2 - cQ * x.1))^[m] (0, 1) =
      (0, 1)) : lucasUPeriod params m ∣ m := by
  unfold lucasUPeriod
  rw [hPc, hQc]
  exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hret

/-- **Period quotients and seeds of $S(U)$.** Let $U = U(P, Q)$ be a nondegenerate Lucas
sequence with $Q = -1$, or $Q = 1$, or $Q$ odd and $P = -Q - 1$. Write $\pi_U(m)$ and
$\rho_U(m)$ for the least period and the least restricted period of $U$ modulo $m$, and $S(U)$
for the set of positive integers $n$ coprime to $Q$ with $\pi_U(n) \mid n$. For every prime
$p \nmid Q$, $\rho_U(p)$ divides $\pi_U(p)$, and the quotient $\pi_U(p) / \rho_U(p)$ divides $4$
if $Q = -1$ and divides $2$ if $Q \ne -1$. Moreover, each of the following numbers $s_0$ lies in
$S(U)$: $s_0 = 1$; $s_0 = 6$ if $P \equiv 3 \pmod 6$ and $Q = -1$, or if $P \equiv \pm 1 \pmod 6$
and $Q = 1$; $s_0 = 24$ if $P \equiv \pm 1 \pmod 6$ and $Q = -1$; $s_0 = 12$ if
$P \equiv 3 \pmod 6$ and $Q = 1$; $s_0 = 2$ if $Q$ is odd and $P = -Q - 1$.

In the paper's notation $W(n + 2) = a W(n + 1) + b W(n)$ one has $a = P$ and $b = -Q$. The
paper also characterizes $S(U)$ by chains $n_0 = s_0$, $n_i = n_{i-1} s_i 2^{\varepsilon(s_i)}$
with primes $s_i \mid D U_{n_{i-1}}$, where $D = P^2 - 4Q$ and
$\varepsilon(s_i) = \max(\nu_2(\pi_U(s_i)) - \nu_2(n_{i-1}), 0)$; that characterization is
false as printed in both directions and is omitted. For $(P, Q) = (-10, 1)$ only $s_0 = 1$ is
admissible and $\pi_U(2) = 2$, so $2 \in S(U)$, but the only chain that could end at $2$ has
$s_1 = 2$, and then $\varepsilon(2) = \nu_2(\pi_U(2)) = 1$ gives $n_1 = 4$. For
$(P, Q) = (-11, 1)$, where $D = 117$, the chain $s_0 = 1$, $s_1 = 13$,
$s_2 = 53 \mid U_{13} = 2862615066961$ gives $\varepsilon(53) = \nu_2(26) = 1$ and
$n_2 = 1378$, while $\pi_U(1378) = 78 \nmid 1378$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 4.3
(`integers-2024-A36-thm-4-3`). -/
public theorem lucasUPeriod_quotient_dvd_and_seed_mem_lucasPeriodSet
    (params : LucasSequenceParams) (hnd : IsNondegenerateLucasPair params.p params.q)
    (hcase : params.q = -1 ∨ params.q = 1 ∨ (Odd params.q ∧ params.p = -params.q - 1)) :
    (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ params.q →
      lucasURestrictedPeriod params p ∣ lucasUPeriod params p ∧
      (params.q = -1 → lucasUPeriod params p / lucasURestrictedPeriod params p ∣ 4) ∧
      (params.q ≠ -1 → lucasUPeriod params p / lucasURestrictedPeriod params p ∣ 2)) ∧
    (∀ s₀ : ℕ, (s₀ = 1 ∨
        ((params.p ≡ 3 [ZMOD 6] ∧ params.q = -1 ∨
            (params.p ≡ 1 [ZMOD 6] ∨ params.p ≡ -1 [ZMOD 6]) ∧ params.q = 1) ∧ s₀ = 6) ∨
        ((params.p ≡ 1 [ZMOD 6] ∨ params.p ≡ -1 [ZMOD 6]) ∧ params.q = -1 ∧ s₀ = 24) ∨
        (params.p ≡ 3 [ZMOD 6] ∧ params.q = 1 ∧ s₀ = 12) ∨
        (Odd params.q ∧ params.p = -params.q - 1 ∧ s₀ = 2)) →
      s₀ ∈ lucasPeriodSet params) := by
  -- Nondegeneracy is not needed for either conclusion.
  have _ := hnd
  constructor
  · intro p hp hpQ
    have hcop : IsCoprime (p : ℤ) params.q :=
      (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hpQ
    have hppos : 0 < p := hp.pos
    obtain ⟨hπpos, hρpos, -, hρshift⟩ :=
      lucasUPeriod_isPeriod_of_secondOrder params p hppos hcop _ (lucasU_add_two params)
    have hiter := lucasU_shift_pow params p _ _ hρshift
    obtain ⟨hπzero, hπone⟩ := (lucasUPeriod_dvd_iff params p _).mp dvd_rfl
    have hmem : lucasUPeriod params p ∈ {s : ℕ | 0 < s ∧ (p : ℤ) ∣ lucasU params s ∧
        IsCoprime (lucasU params (s + 1)) (p : ℤ)} := by
      refine ⟨hπpos, hπzero, ?_⟩
      have h := IsCoprime.add_one_left_of_dvd hπone
      rwa [sub_add_cancel] at h
    obtain ⟨-, hρdvd, hM1⟩ := Nat.sInf_mem ⟨_, hmem⟩
    have hρπ : lucasURestrictedPeriod params p ∣ lucasUPeriod params p :=
      restrictedPeriod_dvd_of_full_return params p _ _ hρpos hiter hM1
        (fun b hb hd hc => lucasURestrictedPeriod_le_of_return params p b hb hd hc)
        _ hπzero hπone
    have ⟨e, he⟩ := hρπ
    have hdiv : lucasUPeriod params p / lucasURestrictedPeriod params p = e := by
      rw [he]
      exact Nat.mul_div_cancel_left e hρpos
    have hdvd_exp : ∀ a : ℕ,
        (lucasU params (lucasURestrictedPeriod params p + 1)) ^ a ≡ 1 [ZMOD p] →
        e ∣ a := by
      intro a hMa
      have hzero' : (p : ℤ) ∣
          lucasU params (lucasURestrictedPeriod params p * a) := by
        have h := hiter a 0
        rw [add_zero, lucasU_zero, mul_zero] at h
        exact Int.modEq_zero_iff_dvd.mp h
      have hone' : (p : ℤ) ∣
          lucasU params (lucasURestrictedPeriod params p * a + 1) - 1 := by
        have h := hiter a 1
        rw [lucasU_one, mul_one] at h
        exact (h.trans hMa).symm.dvd
      have hπdvd : lucasUPeriod params p ∣ lucasURestrictedPeriod params p * a :=
        (lucasUPeriod_dvd_iff params p _).mpr ⟨hzero', hone'⟩
      have hedvd : e ∣ a := by
        rw [he] at hπdvd
        exact (Nat.mul_dvd_mul_iff_left hρpos).mp hπdvd
      exact hedvd
    have hcass : (lucasU params (lucasURestrictedPeriod params p + 1)) ^ 2 ≡
        params.q ^ lucasURestrictedPeriod params p [ZMOD p] := by
      have h := lucasU_cassini params (lucasURestrictedPeriod params p)
      rw [Int.modEq_iff_dvd]
      have hexpand : params.q ^ lucasURestrictedPeriod params p -
          (lucasU params (lucasURestrictedPeriod params p + 1)) ^ 2 =
          -(lucasU params (lucasURestrictedPeriod params p) *
            lucasU params (lucasURestrictedPeriod params p + 2)) := by
        linear_combination -h
      rw [hexpand]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left hρdvd _)
    refine ⟨hρπ, ?_, ?_⟩
    · intro hQ
      rw [hdiv]
      have hM4 : (lucasU params (lucasURestrictedPeriod params p + 1)) ^ 4 ≡ 1 [ZMOD p] := by
        have h2 := hcass
        rw [hQ] at h2
        have h4 := h2.pow 2
        have e1 : ((lucasU params (lucasURestrictedPeriod params p + 1)) ^ 2) ^ 2 =
            (lucasU params (lucasURestrictedPeriod params p + 1)) ^ 4 := by ring
        have e2 : ((-1 : ℤ) ^ lucasURestrictedPeriod params p) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
        rw [e1, e2] at h4
        exact h4
      exact hdvd_exp 4 hM4
    · intro hQne
      rw [hdiv]
      rcases hcase with hQ | hQ | ⟨-, hP⟩
      · exact absurd hQ hQne
      · have hM2 : (lucasU params (lucasURestrictedPeriod params p + 1)) ^ 2 ≡
            1 [ZMOD p] := by
          have h2 := hcass
          rw [hQ] at h2
          simpa using h2
        exact hdvd_exp 2 hM2
      · have hwrec : ∀ k : ℕ, (fun j => (-1 : ℤ) ^ j) (k + 2) =
            params.p * (fun j => (-1 : ℤ) ^ j) (k + 1) -
              params.q * (fun j => (-1 : ℤ) ^ j) k := by
          intro k
          change (-1 : ℤ) ^ (k + 2) = params.p * (-1 : ℤ) ^ (k + 1) - params.q * (-1 : ℤ) ^ k
          have e1 : (-1 : ℤ) ^ (k + 2) = (-1 : ℤ) ^ k := by rw [pow_add]; norm_num
          have e2 : (-1 : ℤ) ^ (k + 1) = -(-1 : ℤ) ^ k := by rw [pow_succ]; ring
          rw [e1, e2, hP]
          ring
        have hMw : (lucasU params (lucasURestrictedPeriod params p + 1)) ≡
            (-1 : ℤ) ^ lucasURestrictedPeriod params p [ZMOD p] := by
          have h0 := (lucasUPeriod_isPeriod_of_secondOrder params p hppos hcop
            (fun j => (-1 : ℤ) ^ j) hwrec).2.2.2 0
          simpa using h0.symm
        have hM2 : (lucasU params (lucasURestrictedPeriod params p + 1)) ^ 2 ≡
            1 [ZMOD p] := by
          have h2 := hMw.pow 2
          have e2 : ((-1 : ℤ) ^ lucasURestrictedPeriod params p) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm, pow_mul]
            norm_num
          rw [e2] at h2
          exact h2
        exact hdvd_exp 2 hM2
  · intro s₀ hs₀
    rcases hs₀ with rfl | h6 | h24 | h12 | h2
    · change 0 < 1 ∧ IsCoprime ((1 : ℕ) : ℤ) params.q ∧ lucasUPeriod params 1 ∣ 1
      refine ⟨by norm_num, ?_, ?_⟩
      · rw [Nat.cast_one]
        exact isCoprime_one_left
      · rw [lucasUPeriod_dvd_iff]
        constructor
        · rw [Nat.cast_one]
          exact one_dvd _
        · rw [Nat.cast_one]
          exact one_dvd _
    · obtain ⟨hPQ, rfl⟩ := h6
      change 0 < 6 ∧ IsCoprime ((6 : ℕ) : ℤ) params.q ∧ lucasUPeriod params 6 ∣ 6
      refine ⟨by norm_num, ?_, ?_⟩
      · rcases hPQ with ⟨-, hq⟩ | ⟨-, hq⟩
        · have h1 : (-1 : ℤ).natAbs = 1 := rfl
          rw [hq, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, h1]
          exact Nat.coprime_one_right _
        · have h1 : (1 : ℤ).natAbs = 1 := rfl
          rw [hq, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, h1]
          exact Nat.coprime_one_right _
      · rcases hPQ with ⟨hP, hq⟩ | ⟨hP, hq⟩
        · have hPmod : params.p % 6 = 3 := by
            have hdvd := Int.modEq_iff_dvd.mp hP
            omega
          have hPc : (params.p : ZMod 6) = 3 := by
            have hcast :=
              (ZMod.intCast_eq_intCast_iff_dvd_sub params.p 3 6).mpr ⟨-(params.p / 6), by omega⟩
            simpa using hcast
          have hQc : (params.q : ZMod 6) = -1 := by rw [hq]; simp
          have hret : (fun x : ZMod 6 × ZMod 6 =>
              (x.2, (3 : ZMod 6) * x.2 - (-1 : ZMod 6) * x.1))^[6] (0, 1) =
              (0, 1) := by decide
          exact period_dvd_of_orbit_return params 6 3 (-1) hPc hQc hret
        · rcases hP with hP | hP
          · have hPmod : params.p % 6 = 1 := by
              have hdvd := Int.modEq_iff_dvd.mp hP
              omega
            have hPc : (params.p : ZMod 6) = 1 := by
              have hcast :=
                (ZMod.intCast_eq_intCast_iff_dvd_sub params.p 1 6).mpr ⟨-(params.p / 6), by omega⟩
              simpa using hcast
            have hQc : (params.q : ZMod 6) = 1 := by rw [hq]; simp
            have hret : (fun x : ZMod 6 × ZMod 6 =>
                (x.2, (1 : ZMod 6) * x.2 - (1 : ZMod 6) * x.1))^[6] (0, 1) =
                (0, 1) := by decide
            exact period_dvd_of_orbit_return params 6 1 1 hPc hQc hret
          · have hPmod : params.p % 6 = 5 := by
              have hdvd := Int.modEq_iff_dvd.mp hP
              omega
            have hPc : (params.p : ZMod 6) = 5 := by
              have hcast :=
                (ZMod.intCast_eq_intCast_iff_dvd_sub params.p 5 6).mpr ⟨-(params.p / 6), by omega⟩
              simpa using hcast
            have hQc : (params.q : ZMod 6) = 1 := by rw [hq]; simp
            have hret : (fun x : ZMod 6 × ZMod 6 =>
                (x.2, (5 : ZMod 6) * x.2 - (1 : ZMod 6) * x.1))^[6] (0, 1) =
                (0, 1) := by decide
            exact period_dvd_of_orbit_return params 6 5 1 hPc hQc hret
    · obtain ⟨hP, hq, rfl⟩ := h24
      rcases hP with hP | hP
      · change 0 < 24 ∧ IsCoprime ((24 : ℕ) : ℤ) params.q ∧ lucasUPeriod params 24 ∣ 24
        refine ⟨by norm_num, ?_, ?_⟩
        · have h1 : (-1 : ℤ).natAbs = 1 := rfl
          rw [hq, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, h1]
          exact Nat.coprime_one_right _
        · have hQc : (params.q : ZMod 24) = -1 := by rw [hq]; simp
          have hPmod : params.p % 6 = 1 := by
            have hdvd := Int.modEq_iff_dvd.mp hP
            omega
          have hsplit : params.p % 24 = 1 ∨ params.p % 24 = 7 ∨ params.p % 24 = 13 ∨
              params.p % 24 = 19 := by omega
          rcases hsplit with h | h | h | h
          · have hPc : (params.p : ZMod 24) = 1 := by
              have hcast :=
                (ZMod.intCast_eq_intCast_iff_dvd_sub params.p 1 24).mpr ⟨-(params.p / 24), by omega⟩
              simpa using hcast
            have hret : (fun x : ZMod 24 × ZMod 24 =>
                (x.2, (1 : ZMod 24) * x.2 - (-1 : ZMod 24) * x.1))^[24] (0, 1) =
                (0, 1) := by decide
            exact period_dvd_of_orbit_return params 24 1 (-1) hPc hQc hret
          · have hPc : (params.p : ZMod 24) = 7 := by
              have hcast :=
                (ZMod.intCast_eq_intCast_iff_dvd_sub params.p 7 24).mpr ⟨-(params.p / 24), by omega⟩
              simpa using hcast
            have hret : (fun x : ZMod 24 × ZMod 24 =>
                (x.2, (7 : ZMod 24) * x.2 - (-1 : ZMod 24) * x.1))^[24] (0, 1) =
                (0, 1) := by decide
            exact period_dvd_of_orbit_return params 24 7 (-1) hPc hQc hret
          · have hPc : (params.p : ZMod 24) = 13 := by
              have hcast :=
                (ZMod.intCast_eq_intCast_iff_dvd_sub params.p 13 24).mpr
                  ⟨-(params.p / 24), by omega⟩
              simpa using hcast
            have hret : (fun x : ZMod 24 × ZMod 24 =>
                (x.2, (13 : ZMod 24) * x.2 - (-1 : ZMod 24) * x.1))^[24] (0, 1) =
                (0, 1) := by decide
            exact period_dvd_of_orbit_return params 24 13 (-1) hPc hQc hret
          · have hPc : (params.p : ZMod 24) = 19 := by
              have hcast :=
                (ZMod.intCast_eq_intCast_iff_dvd_sub params.p 19 24).mpr
                  ⟨-(params.p / 24), by omega⟩
              simpa using hcast
            have hret : (fun x : ZMod 24 × ZMod 24 =>
                (x.2, (19 : ZMod 24) * x.2 - (-1 : ZMod 24) * x.1))^[24] (0, 1) =
                (0, 1) := by decide
            exact period_dvd_of_orbit_return params 24 19 (-1) hPc hQc hret
      · change 0 < 24 ∧ IsCoprime ((24 : ℕ) : ℤ) params.q ∧ lucasUPeriod params 24 ∣ 24
        refine ⟨by norm_num, ?_, ?_⟩
        · have h1 : (-1 : ℤ).natAbs = 1 := rfl
          rw [hq, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, h1]
          exact Nat.coprime_one_right _
        · have hQc : (params.q : ZMod 24) = -1 := by rw [hq]; simp
          have hPmod : params.p % 6 = 5 := by
            have hdvd := Int.modEq_iff_dvd.mp hP
            omega
          have hsplit : params.p % 24 = 5 ∨ params.p % 24 = 11 ∨ params.p % 24 = 17 ∨
              params.p % 24 = 23 := by omega
          rcases hsplit with h | h | h | h
          · have hPc : (params.p : ZMod 24) = 5 := by
              have hcast :=
                (ZMod.intCast_eq_intCast_iff_dvd_sub params.p 5 24).mpr ⟨-(params.p / 24), by omega⟩
              simpa using hcast
            have hret : (fun x : ZMod 24 × ZMod 24 =>
                (x.2, (5 : ZMod 24) * x.2 - (-1 : ZMod 24) * x.1))^[24] (0, 1) =
                (0, 1) := by decide
            exact period_dvd_of_orbit_return params 24 5 (-1) hPc hQc hret
          · have hPc : (params.p : ZMod 24) = 11 := by
              have hcast :=
                (ZMod.intCast_eq_intCast_iff_dvd_sub params.p 11 24).mpr
                  ⟨-(params.p / 24), by omega⟩
              simpa using hcast
            have hret : (fun x : ZMod 24 × ZMod 24 =>
                (x.2, (11 : ZMod 24) * x.2 - (-1 : ZMod 24) * x.1))^[24] (0, 1) =
                (0, 1) := by decide
            exact period_dvd_of_orbit_return params 24 11 (-1) hPc hQc hret
          · have hPc : (params.p : ZMod 24) = 17 := by
              have hcast :=
                (ZMod.intCast_eq_intCast_iff_dvd_sub params.p 17 24).mpr
                  ⟨-(params.p / 24), by omega⟩
              simpa using hcast
            have hret : (fun x : ZMod 24 × ZMod 24 =>
                (x.2, (17 : ZMod 24) * x.2 - (-1 : ZMod 24) * x.1))^[24] (0, 1) =
                (0, 1) := by decide
            exact period_dvd_of_orbit_return params 24 17 (-1) hPc hQc hret
          · have hPc : (params.p : ZMod 24) = 23 := by
              have hcast :=
                (ZMod.intCast_eq_intCast_iff_dvd_sub params.p 23 24).mpr
                  ⟨-(params.p / 24), by omega⟩
              simpa using hcast
            have hret : (fun x : ZMod 24 × ZMod 24 =>
                (x.2, (23 : ZMod 24) * x.2 - (-1 : ZMod 24) * x.1))^[24] (0, 1) =
                (0, 1) := by decide
            exact period_dvd_of_orbit_return params 24 23 (-1) hPc hQc hret
    · obtain ⟨hP, hq, rfl⟩ := h12
      change 0 < 12 ∧ IsCoprime ((12 : ℕ) : ℤ) params.q ∧ lucasUPeriod params 12 ∣ 12
      refine ⟨by norm_num, ?_, ?_⟩
      · have h1 : (1 : ℤ).natAbs = 1 := rfl
        rw [hq, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, h1]
        exact Nat.coprime_one_right _
      · have hQc : (params.q : ZMod 12) = 1 := by rw [hq]; simp
        have hPmod : params.p % 6 = 3 := by
          have hdvd := Int.modEq_iff_dvd.mp hP
          omega
        have hsplit : params.p % 12 = 3 ∨ params.p % 12 = 9 := by omega
        rcases hsplit with h | h
        · have hPc : (params.p : ZMod 12) = 3 := by
            have hcast :=
              (ZMod.intCast_eq_intCast_iff_dvd_sub params.p 3 12).mpr ⟨-(params.p / 12), by omega⟩
            simpa using hcast
          have hret : (fun x : ZMod 12 × ZMod 12 =>
              (x.2, (3 : ZMod 12) * x.2 - (1 : ZMod 12) * x.1))^[12] (0, 1) =
              (0, 1) := by decide
          exact period_dvd_of_orbit_return params 12 3 1 hPc hQc hret
        · have hPc : (params.p : ZMod 12) = 9 := by
            have hcast :=
              (ZMod.intCast_eq_intCast_iff_dvd_sub params.p 9 12).mpr ⟨-(params.p / 12), by omega⟩
            simpa using hcast
          have hret : (fun x : ZMod 12 × ZMod 12 =>
              (x.2, (9 : ZMod 12) * x.2 - (1 : ZMod 12) * x.1))^[12] (0, 1) =
              (0, 1) := by decide
          exact period_dvd_of_orbit_return params 12 9 1 hPc hQc hret
    · obtain ⟨hqodd, hP, rfl⟩ := h2
      change 0 < 2 ∧ IsCoprime ((2 : ℕ) : ℤ) params.q ∧ lucasUPeriod params 2 ∣ 2
      refine ⟨by norm_num, ?_, ?_⟩
      · rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
        exact (Nat.coprime_two_right.mpr (Odd.natAbs hqodd)).symm
      · have hQmod : params.q % 2 = 1 := by
          have ⟨k, hk⟩ := hqodd
          omega
        have hQc : (params.q : ZMod 2) = 1 := by
          have hcast :=
            (ZMod.intCast_eq_intCast_iff_dvd_sub params.q 1 2).mpr ⟨-(params.q / 2), by omega⟩
          simpa using hcast
        have hPmod : params.p % 2 = 0 := by omega
        have hPc : (params.p : ZMod 2) = 0 := by
          have hcast :=
            (ZMod.intCast_eq_intCast_iff_dvd_sub params.p 0 2).mpr ⟨-(params.p / 2), by omega⟩
          simpa using hcast
        have hret : (fun x : ZMod 2 × ZMod 2 =>
            (x.2, (0 : ZMod 2) * x.2 - (1 : ZMod 2) * x.1))^[2] (0, 1) =
            (0, 1) := by decide
        exact period_dvd_of_orbit_return params 2 0 1 hPc hQc hret

end MetaMathlibExt
