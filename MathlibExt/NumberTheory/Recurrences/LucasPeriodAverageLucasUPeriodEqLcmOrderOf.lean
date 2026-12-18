/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition
import Mathlib.Tactic.LinearCombination

/-!
# Wyler's theorem on the period of a Lucas sequence

For integers $P$ and $Q \ne 0$, let $U$ be the Lucas sequence $U_0 = 0$, $U_1 = 1$,
$U_{k+2} = P U_{k+1} - Q U_k$, and let $m \ge 1$ be coprime to $Q$. Write $\pi(m)$ and $\rho(m)$
for the period and the restricted period of $U$ modulo $m$, $h$ for the multiplicative order of
$Q$ modulo $m$, and $H = \operatorname{lcm}(h, \rho(m))$. This module proves that
$\pi(m) \in \{H, 2H\}$, and that for $m = \ell^i$ with $\ell$ an odd prime and $i \ge 1$,
$\pi(m) = 2H$ when the $2$-adic valuations of $h$ and $\rho(m)$ differ and $\pi(m) = H$ when they
are equal and positive.

## Implementation notes

With $\lambda = U_{\rho+1}$, the sequence satisfies $U_{k+\rho} \equiv \lambda U_k \pmod m$ and,
by Cassini's identity, $\lambda^2 \equiv Q^{\rho} \pmod m$. Both $h$ and $\rho$ divide $\pi$, and
$U_{2H} \equiv 0$, $U_{2H+1} \equiv Q^H \equiv 1$, so $H \mid \pi \mid 2H$; moreover $\pi = H$
exactly when $\lambda^{H/\rho} \equiv 1$. For an odd prime power $m$ and even $\rho = 2n$, the
doubling formula $U_{2n} = U_n V_n$ forces $m \mid V_n$, because $\ell$ cannot divide both $U_n$
and $V_n$ and $m \nmid U_n$ by the minimality of $\rho$; then
$U_{2n+1} + Q^n = U_{n+1} V_n$ gives $\lambda \equiv -Q^{\rho/2}$. The parity cases then follow
from the fact that $\pm 1$ are the only square roots of $1$ modulo an odd prime power.

The general theorem needs neither nondegeneracy nor $m \ge 2$;
`lucasUPeriod_eq_lcm_orderOf` keeps the page's hypotheses.

## References

* [Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of Second
  Order Linear Recurrences* (Theorem 3.1, pp. 31–32)][krizek2024periodlengths].
-/

namespace MetaMathlibExt

@[expose] public section

/- A residue congruent to `1` is coprime to the modulus. -/
private theorem isCoprime_of_modEq_one {x : ℤ} {m : ℤ} (h : x ≡ 1 [ZMOD m]) :
    IsCoprime x m := by
  obtain ⟨t, ht⟩ := (Int.modEq_iff_dvd.mp h.symm)
  exact ⟨1, -t, by linear_combination ht⟩

open MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted in
/- The odd-index doubling identity `U_{2n+1} + Q^n = U_{n+1} V_n`. -/
private theorem lucasU_two_mul_add_one_add_pow (params : LucasSequenceParams) (n : ℕ) :
    lucasU params (2 * n + 1) + params.q ^ n = lucasU params (n + 1) * lucasV params n := by
  have h2 := two_mul_lucasU_add params (n + 1) n
  have hv := lucasV_eq_two_mul_lucasU_add_one_sub params n
  have hv' := lucasV_eq_two_mul_lucasU_add_one_sub params (n + 1)
  have hc := lucasU_cassini params n
  have hidx : n + 1 + n = 2 * n + 1 := by ring
  rw [hidx] at h2
  rw [hv', show n + 1 + 1 = n + 2 by ring] at h2
  have h4 : 2 * (lucasU params (2 * n + 1) + params.q ^ n) =
      2 * (lucasU params (n + 1) * lucasV params n) := by
    linear_combination h2 - 2 * hc - lucasU params (n + 1) * hv
  exact mul_left_cancel₀ two_ne_zero h4

/- Over the integers, `±1` are the only square roots of `1` modulo a power of an odd prime. -/
private theorem modEq_one_or_neg_one_of_sq {ℓ i : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) {x : ℤ}
    (hx : x ^ 2 ≡ 1 [ZMOD ((ℓ ^ i : ℕ) : ℤ)]) :
    x ≡ 1 [ZMOD ((ℓ ^ i : ℕ) : ℤ)] ∨ x ≡ -1 [ZMOD ((ℓ ^ i : ℕ) : ℤ)] := by
  have hp : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have hdvd : ((ℓ : ℤ)) ^ i ∣ (x - 1) * (x + 1) := by
    have h := (Int.modEq_iff_dvd.mp hx.symm)
    push_cast at h
    rwa [show (x - 1) * (x + 1) = x ^ 2 - 1 by ring]
  have hnot : ¬ ((ℓ : ℤ) ∣ x - 1 ∧ (ℓ : ℤ) ∣ x + 1) := by
    rintro ⟨h1, h2⟩
    have h22 : (ℓ : ℤ) ∣ 2 := by
      have := dvd_sub h2 h1
      ring_nf at this
      exact this
    have : ℓ ∣ 2 := by exact_mod_cast h22
    exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp this)
  by_cases h1 : (ℓ : ℤ) ∣ x - 1
  · have h2 : ¬ (ℓ : ℤ) ∣ x + 1 := fun h2 => hnot ⟨h1, h2⟩
    have := hp.pow_dvd_of_dvd_mul_right i h2 hdvd
    left
    exact (Int.modEq_iff_dvd.mpr (by push_cast; simpa using this)).symm
  · have := hp.pow_dvd_of_dvd_mul_left i h1 hdvd
    right
    exact (Int.modEq_iff_dvd.mpr (by push_cast; simpa [sub_neg_eq_add] using this)).symm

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

/- The restricted period is a return index with a coprime multiplier. -/
private theorem restricted_mem (params : LucasSequenceParams) (m : ℕ) (hm : 0 < m)
    (hmb : IsCoprime (m : ℤ) params.q) :
    (m : ℤ) ∣ lucasU params (lucasURestrictedPeriod params m) ∧
      IsCoprime (lucasU params (lucasURestrictedPeriod params m + 1)) (m : ℤ) := by
  obtain ⟨-, hρpos, -, -⟩ :=
    lucasUPeriod_isPeriod_of_secondOrder params m hm hmb _ (lucasU_add_two params)
  exact (Nat.sInf_mem (Nat.nonempty_of_pos_sInf hρpos)).2

/- Cassini's identity at the restricted period: `U_{ρ+1}^2 ≡ Q^ρ`. -/
private theorem multiplier_sq_modEq (params : LucasSequenceParams) (m : ℕ) (hm : 0 < m)
    (hmb : IsCoprime (m : ℤ) params.q) :
    lucasU params (lucasURestrictedPeriod params m + 1) ^ 2 ≡
      params.q ^ lucasURestrictedPeriod params m [ZMOD m] := by
  have h0 := Int.modEq_zero_iff_dvd.mpr (restricted_mem params m hm hmb).1
  have hc := lucasU_cassini params (lucasURestrictedPeriod params m)
  calc lucasU params (lucasURestrictedPeriod params m + 1) ^ 2
      = lucasU params (lucasURestrictedPeriod params m + 1) ^ 2 -
          0 * lucasU params (lucasURestrictedPeriod params m + 2) := by ring
    _ ≡ lucasU params (lucasURestrictedPeriod params m + 1) ^ 2 -
          lucasU params (lucasURestrictedPeriod params m) *
            lucasU params (lucasURestrictedPeriod params m + 2) [ZMOD m] :=
        Int.ModEq.sub_left _ (h0.symm.mul_right _)
    _ = params.q ^ lucasURestrictedPeriod params m := hc

/- The period divides `t ρ` exactly when the `t`-th power of the multiplier is `1`. -/
private theorem period_dvd_mul_restricted_iff (params : LucasSequenceParams) (m : ℕ)
    (hm : 0 < m) (hmb : IsCoprime (m : ℤ) params.q) (t : ℕ) :
    lucasUPeriod params m ∣ t * lucasURestrictedPeriod params m ↔
      lucasU params (lucasURestrictedPeriod params m + 1) ^ t ≡ 1 [ZMOD m] := by
  have e0 := lucasU_add_mul_restricted_modEq params m hm hmb t 0
  have e1 := lucasU_add_mul_restricted_modEq params m hm hmb t 1
  rw [Nat.zero_add, lucasU_zero, mul_zero] at e0
  rw [lucasU_one, mul_one, Nat.add_comm 1] at e1
  rw [lucasUPeriod_dvd_iff]
  constructor
  · rintro ⟨-, h1⟩
    exact e1.symm.trans (Int.modEq_iff_dvd.mpr h1).symm
  · intro h
    exact ⟨Int.modEq_zero_iff_dvd.mp e0, Int.modEq_iff_dvd.mp (h.symm.trans e1.symm)⟩

/- The restricted period divides the period. -/
private theorem restricted_dvd_period (params : LucasSequenceParams) (m : ℕ) (hm : 0 < m)
    (hmb : IsCoprime (m : ℤ) params.q) :
    lucasURestrictedPeriod params m ∣ lucasUPeriod params m := by
  obtain ⟨-, hρpos, -, -⟩ :=
    lucasUPeriod_isPeriod_of_secondOrder params m hm hmb _ (lucasU_add_two params)
  obtain ⟨-, hM⟩ := restricted_mem params m hm hmb
  obtain ⟨h0, h1⟩ := (lucasUPeriod_dvd_iff params m (lucasUPeriod params m)).1 dvd_rfl
  set ρ := lucasURestrictedPeriod params m with hρ
  set π := lucasUPeriod params m with hπ
  obtain ⟨a, b, hab, hb⟩ : ∃ a b, b + a * ρ = π ∧ b < ρ :=
    ⟨π / ρ, π % ρ, by rw [mul_comm]; exact Nat.mod_add_div π ρ, Nat.mod_lt _ hρpos⟩
  rcases Nat.eq_zero_or_pos b with hb0 | hbpos
  · exact ⟨a, by rw [← hab, hb0, Nat.zero_add, mul_comm]⟩
  · exfalso
    have e0 := lucasU_add_mul_restricted_modEq params m hm hmb a b
    have e1 := lucasU_add_mul_restricted_modEq params m hm hmb a (b + 1)
    rw [hab] at e0
    rw [show b + 1 + a * ρ = π + 1 by omega] at e1
    have hMa : IsCoprime (lucasU params (ρ + 1) ^ a) (m : ℤ) := IsCoprime.pow_left hM
    have hbzero : (m : ℤ) ∣ lucasU params b := by
      have hd : (m : ℤ) ∣ lucasU params (ρ + 1) ^ a * lucasU params b := by
        have := dvd_add (Int.modEq_iff_dvd.mp e0) h0
        simpa using this
      exact hMa.symm.dvd_of_dvd_mul_left hd
    have hbcop : IsCoprime (lucasU params (b + 1)) (m : ℤ) := by
      have h1' : lucasU params (ρ + 1) ^ a * lucasU params (b + 1) ≡ 1 [ZMOD m] :=
        e1.symm.trans (Int.modEq_iff_dvd.mpr h1).symm
      exact (isCoprime_of_modEq_one h1').of_mul_left_right
    exact absurd (lucasURestrictedPeriod_le_of_return params m b hbpos hbzero hbcop)
      (not_le.mpr hb)

/- `Q^π ≡ 1` modulo `m`. -/
private theorem pow_period_modEq_one (params : LucasSequenceParams) (m : ℕ) :
    params.q ^ lucasUPeriod params m ≡ 1 [ZMOD m] := by
  obtain ⟨h0, h1⟩ := (lucasUPeriod_dvd_iff params m (lucasUPeriod params m)).1 dvd_rfl
  have e0 := Int.modEq_zero_iff_dvd.mpr h0
  have e1 := (Int.modEq_iff_dvd.mpr h1).symm
  have hc := lucasU_cassini params (lucasUPeriod params m)
  calc params.q ^ lucasUPeriod params m
      = lucasU params (lucasUPeriod params m + 1) ^ 2 -
          lucasU params (lucasUPeriod params m) *
            lucasU params (lucasUPeriod params m + 2) := hc.symm
    _ ≡ 1 ^ 2 - 0 * lucasU params (lucasUPeriod params m + 2) [ZMOD m] :=
        (e1.pow 2).sub (e0.mul_right _)
    _ = 1 := by ring

/- `Q^x ≡ 1` modulo `m` exactly when the order of `Q` modulo `m` divides `x`. -/
private theorem orderOf_dvd_iff_modEq (params : LucasSequenceParams) (m x : ℕ) :
    orderOf (params.q : ZMod m) ∣ x ↔ params.q ^ x ≡ 1 [ZMOD m] := by
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  rfl

/- A residue congruent to one coprime to the modulus is coprime to it. -/
private theorem isCoprime_of_modEq {a b m : ℤ} (h : a ≡ b [ZMOD m]) (hb : IsCoprime b m) :
    IsCoprime a m := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp h.symm
  obtain ⟨u, v, huv⟩ := hb
  exact ⟨u, v - u * t, by linear_combination huv + u * ht⟩

open MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted in
/- For a modulus `ℓ ^ i` with `ℓ` an odd prime and an even restricted period `ρ = 2n`, the
multiplier is `U_{ρ+1} ≡ -Q^n`. -/
private theorem multiplier_modEq_neg_pow (params : LucasSequenceParams) {ℓ i : ℕ}
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hi : 1 ≤ i) (hmb : IsCoprime ((ℓ ^ i : ℕ) : ℤ) params.q)
    (n : ℕ) (hn : lucasURestrictedPeriod params (ℓ ^ i) = 2 * n) :
    lucasU params (2 * n + 1) ≡ -params.q ^ n [ZMOD ((ℓ ^ i : ℕ) : ℤ)] := by
  have hm : 0 < ℓ ^ i := pow_pos hℓ.pos i
  obtain ⟨-, hρpos, -, -⟩ :=
    lucasUPeriod_isPeriod_of_secondOrder params _ hm hmb _ (lucasU_add_two params)
  obtain ⟨hρ0, -⟩ := restricted_mem params _ hm hmb
  rw [hn] at hρ0 hρpos
  have hnpos : 0 < n := by omega
  have hp : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have hcast : ((ℓ ^ i : ℕ) : ℤ) = (ℓ : ℤ) ^ i := by push_cast; ring
  have hℓQ : ¬ (ℓ : ℤ) ∣ params.q := by
    intro h
    have hℓm : (ℓ : ℤ) ∣ ((ℓ ^ i : ℕ) : ℤ) := by
      rw [hcast]
      exact dvd_pow_self _ (by omega)
    exact hp.not_isUnit (hmb.isUnit_of_dvd' hℓm h)
  have hv := lucasV_eq_two_mul_lucasU_add_one_sub params n
  have hc := lucasU_cassini params n
  have hnot : ¬ ((ℓ : ℤ) ∣ lucasU params n ∧ (ℓ : ℤ) ∣ lucasV params n) := by
    rintro ⟨hU, hV⟩
    have h2U : (ℓ : ℤ) ∣ 2 * lucasU params (n + 1) := by
      have e : 2 * lucasU params (n + 1) = lucasV params n + params.p * lucasU params n := by
        rw [hv]
        ring
      rw [e]
      exact dvd_add hV (dvd_mul_of_dvd_right hU _)
    have hU1 : (ℓ : ℤ) ∣ lucasU params (n + 1) := by
      rcases hp.dvd_or_dvd h2U with h | h
      · exfalso
        have : ℓ ∣ 2 := by exact_mod_cast h
        exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp this)
      · exact h
    have hQn : (ℓ : ℤ) ∣ params.q ^ n := by
      rw [← hc]
      exact dvd_sub (dvd_pow hU1 two_ne_zero) (dvd_mul_of_dvd_left hU _)
    exact hℓQ (hp.dvd_of_dvd_pow hQn)
  have hnotU : ¬ ((ℓ ^ i : ℕ) : ℤ) ∣ lucasU params n := by
    intro hU
    have hsq : lucasU params (n + 1) ^ 2 ≡ params.q ^ n [ZMOD ((ℓ ^ i : ℕ) : ℤ)] := by
      refine (Int.modEq_iff_dvd.mpr ?_).symm
      rw [show lucasU params (n + 1) ^ 2 - params.q ^ n =
        lucasU params n * lucasU params (n + 2) by linear_combination hc]
      exact dvd_mul_of_dvd_left hU _
    have hcop : IsCoprime (lucasU params (n + 1)) ((ℓ ^ i : ℕ) : ℤ) :=
      (IsCoprime.pow_left_iff two_pos).mp (isCoprime_of_modEq hsq hmb.symm.pow_left)
    have hle := lucasURestrictedPeriod_le_of_return params _ n hnpos hU hcop
    omega
  have hV : ((ℓ ^ i : ℕ) : ℤ) ∣ lucasV params n := by
    have hUV : ((ℓ ^ i : ℕ) : ℤ) ∣ lucasU params n * lucasV params n := by
      rw [← lucasU_two_mul_eq_lucasU_mul_lucasV]
      exact hρ0
    rw [hcast] at hUV hnotU ⊢
    by_cases hU : (ℓ : ℤ) ∣ lucasU params n
    · exact absurd (hp.pow_dvd_of_dvd_mul_right i (fun hV => hnot ⟨hU, hV⟩) hUV) hnotU
    · exact hp.pow_dvd_of_dvd_mul_left i hU hUV
  refine (Int.modEq_iff_dvd.mpr ?_).symm
  rw [sub_neg_eq_add, lucasU_two_mul_add_one_add_pow]
  exact dvd_mul_of_dvd_right hV _

/- The arithmetic core: the period `π`, the restricted period `ρ`, the order `h` of `Q` and the
multiplier `M` satisfy Wyler's dichotomy, and its refinement when `±1` are the only square roots
of `1`, `-1 ≢ 1` and `M ≡ -Q^n` whenever `ρ = 2n`. -/
private theorem wyler_core {m Q M : ℤ} {π ρ h : ℕ} (hπpos : 0 < π) (hρpos : 0 < ρ)
    (hF1 : ∀ t : ℕ, π ∣ t * ρ ↔ M ^ t ≡ 1 [ZMOD m])
    (hF2 : M ^ 2 ≡ Q ^ ρ [ZMOD m])
    (hF3 : ∀ x : ℕ, h ∣ x ↔ Q ^ x ≡ 1 [ZMOD m])
    (hhπ : h ∣ π) (hρπ : ρ ∣ π) :
    (π = Nat.lcm h ρ ∨ π = 2 * Nat.lcm h ρ) ∧
    ((∀ x : ℤ, x ^ 2 ≡ 1 [ZMOD m] → x ≡ 1 [ZMOD m] ∨ x ≡ -1 [ZMOD m]) →
      ¬ (-1 : ℤ) ≡ 1 [ZMOD m] → (∀ n, ρ = 2 * n → M ≡ -Q ^ n [ZMOD m]) →
      (padicValNat 2 h ≠ padicValNat 2 ρ → π = 2 * Nat.lcm h ρ) ∧
      (padicValNat 2 h = padicValNat 2 ρ → 0 < padicValNat 2 ρ → π = Nat.lcm h ρ)) := by
  have hhpos : 0 < h := Nat.pos_of_ne_zero (by rintro rfl; rw [zero_dvd_iff] at hhπ; omega)
  obtain ⟨k, r, hkr, hhk, hρr⟩ := Nat.exists_coprime h ρ
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd h ρ := ⟨_, rfl⟩
  have hgpos : 0 < g := hg ▸ Nat.gcd_pos_of_pos_left _ hhpos
  have hlcm := Nat.gcd_mul_lcm h ρ
  rw [← hg] at hhk hρr hlcm
  have hH : Nat.lcm h ρ = k * ρ := by
    apply Nat.eq_of_mul_eq_mul_left hgpos
    rw [hlcm, hhk]
    ring
  have hHπ : Nat.lcm h ρ ∣ π := Nat.lcm_dvd hhπ hρπ
  have hQH : Q ^ (k * ρ) ≡ 1 [ZMOD m] := (hF3 _).1 (hH ▸ Nat.dvd_lcm_left h ρ)
  have hπ2 : π ∣ 2 * Nat.lcm h ρ := by
    rw [hH, show 2 * (k * ρ) = (2 * k) * ρ by ring, hF1]
    calc M ^ (2 * k) = (M ^ 2) ^ k := by ring
      _ ≡ (Q ^ ρ) ^ k [ZMOD m] := hF2.pow k
      _ = Q ^ (k * ρ) := by ring
      _ ≡ 1 [ZMOD m] := hQH
  have hHpos : 0 < Nat.lcm h ρ := Nat.lcm_pos hhpos hρpos
  have hiffH : π = Nat.lcm h ρ ↔ M ^ k ≡ 1 [ZMOD m] := by
    rw [← hF1, ← hH]
    exact ⟨fun he => he ▸ dvd_rfl, fun hd => Nat.dvd_antisymm hd hHπ⟩
  have hi : π = Nat.lcm h ρ ∨ π = 2 * Nat.lcm h ρ := by
    obtain ⟨j, hj⟩ := hHπ
    have hj2 : j ∣ 2 := by
      rw [hj, mul_comm 2] at hπ2
      exact Nat.dvd_of_mul_dvd_mul_left hHpos hπ2
    rcases (Nat.dvd_prime Nat.prime_two).1 hj2 with rfl | rfl
    · left
      rw [hj, mul_one]
    · right
      rw [hj, mul_comm]
  refine ⟨hi, fun hsq hneg hhalf => ?_⟩
  have hkpos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hrpos : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hv (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
      padicValNat 2 (a * b) = padicValNat 2 a + padicValNat 2 b := by
    simp only [Nat.padicValNat_def]
    exact Nat.multiplicity_mul ha.ne' hb.ne'
  have hdvd2 (a : ℕ) (ha : 0 < a) : 2 ∣ a ↔ 0 < padicValNat 2 a := by
    simp only [Nat.padicValNat_def]
    exact ⟨fun h2 => one_le_multiplicity_of_dvd ha.ne' h2, fun h2 => dvd_of_one_le_multiplicity h2⟩
  have hvh : padicValNat 2 h = padicValNat 2 k + padicValNat 2 g := by
    rw [hhk]
    exact hv k g hkpos hgpos
  have hvρ : padicValNat 2 ρ = padicValNat 2 r + padicValNat 2 g := by
    rw [hρr]
    exact hv r g hrpos hgpos
  have hnotboth : ¬ (2 ∣ k ∧ 2 ∣ r) := by
    rintro ⟨h1, h2⟩
    have h21 := Nat.dvd_gcd h1 h2
    rw [hkr.gcd_eq_one] at h21
    omega
  -- If `ρ = 2n`, then `M^k ≡ -Q^{nk}` for odd `k`.
  have hMk (n : ℕ) (hn : ρ = 2 * n) (hk : ¬ 2 ∣ k) : M ^ k ≡ -Q ^ (n * k) [ZMOD m] := by
    have hodd : Odd k := Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hk)
    calc M ^ k ≡ (-Q ^ n) ^ k [ZMOD m] := (hhalf n hn).pow k
      _ = -Q ^ (n * k) := by rw [hodd.neg_pow, pow_mul]
  constructor
  · intro hne
    rcases hi with hπH | hπ2H
    · exfalso
      have hMk1 := hiffH.1 hπH
      by_cases hk2 : 2 ∣ k
      · obtain ⟨j, rfl⟩ := hk2
        have hQ1 : Q ^ (ρ * j) ≡ 1 [ZMOD m] :=
          calc Q ^ (ρ * j) = (Q ^ ρ) ^ j := by rw [pow_mul]
            _ ≡ (M ^ 2) ^ j [ZMOD m] := (hF2.symm).pow j
            _ = M ^ (2 * j) := by rw [← pow_mul]
            _ ≡ 1 [ZMOD m] := hMk1
        have hdiv : 2 * j * g ∣ r * g * j := by
          rw [← hhk, ← hρr]
          exact (hF3 _).2 hQ1
        have hjg : 0 < j * g := Nat.mul_pos (by omega) hgpos
        have h2r : 2 ∣ r := by
          have : 2 * (j * g) ∣ r * (j * g) := by
            rw [show 2 * (j * g) = 2 * j * g by ring, show r * (j * g) = r * g * j by ring]
            exact hdiv
          exact Nat.dvd_of_mul_dvd_mul_right hjg this
        exact hnotboth ⟨⟨j, rfl⟩, h2r⟩
      · have hr2 : 2 ∣ r := by
          by_contra hr2
          have hk0 : padicValNat 2 k = 0 := by
            have := (hdvd2 k hkpos).not.mp hk2
            omega
          have hr0 : padicValNat 2 r = 0 := by
            have := (hdvd2 r hrpos).not.mp hr2
            omega
          exact hne (by rw [hvh, hvρ, hk0, hr0])
        obtain ⟨s, rfl⟩ := hr2
        have hMk' := hMk (s * g) (by rw [hρr]; ring) hk2
        have hQ1 : Q ^ (s * g * k) ≡ 1 [ZMOD m] := by
          refine (hF3 _).1 ?_
          rw [hhk]
          exact ⟨s, by ring⟩
        exact hneg ((hQ1.neg.symm.trans hMk'.symm).trans hMk1)
    · exact hπ2H
  · intro heq hpos
    have hk0 : padicValNat 2 k = 0 := by
      by_contra hk0
      have hk2 : 2 ∣ k := (hdvd2 k hkpos).2 (Nat.pos_of_ne_zero hk0)
      have hr2 : 2 ∣ r := (hdvd2 r hrpos).2 (by omega)
      exact hnotboth ⟨hk2, hr2⟩
    have hr0 : padicValNat 2 r = 0 := by omega
    have hk2 : ¬ 2 ∣ k := fun h2 => by have := (hdvd2 k hkpos).1 h2; omega
    have hr2 : ¬ 2 ∣ r := fun h2 => by have := (hdvd2 r hrpos).1 h2; omega
    have hg2 : 2 ∣ g := (hdvd2 g hgpos).2 (by omega)
    obtain ⟨t, rfl⟩ := hg2
    have hMk' := hMk (r * t) (by rw [hρr]; ring) hk2
    -- `y = Q^{r t k}` squares to `1` but is not `1`, so it is `-1`.
    have hy2 : (Q ^ (r * t * k)) ^ 2 ≡ 1 [ZMOD m] := by
      rw [← pow_mul]
      refine (hF3 _).1 ?_
      rw [hhk]
      exact ⟨r, by ring⟩
    have hy1 : ¬ Q ^ (r * t * k) ≡ 1 [ZMOD m] := by
      intro hy
      have hdiv := (hF3 _).2 hy
      rw [hhk] at hdiv
      have htk : 0 < t * k := Nat.mul_pos (by omega) hkpos
      have : 2 * (t * k) ∣ r * (t * k) := by
        rw [show 2 * (t * k) = k * (2 * t) by ring, show r * (t * k) = r * t * k by ring]
        exact hdiv
      exact hr2 (Nat.dvd_of_mul_dvd_mul_right htk this)
    have hyneg : Q ^ (r * t * k) ≡ -1 [ZMOD m] := (hsq _ hy2).resolve_left hy1
    refine hiffH.2 ?_
    calc M ^ k ≡ -Q ^ (r * t * k) [ZMOD m] := hMk'
      _ ≡ -(-1) [ZMOD m] := hyneg.neg
      _ = 1 := by ring

/-- **Wyler's theorem for every Lucas sequence.** Let $P$ and $Q \ne 0$ be integers, let $U$ be
the Lucas sequence $U_0 = 0$, $U_1 = 1$, $U_{k+2} = P U_{k+1} - Q U_k$, let $m \ge 1$ with
$\gcd(m, Q) = 1$, and write $\pi(m)$ and $\rho(m)$ for the period and the restricted period of $U$
modulo $m$. Let $h$ be the multiplicative order of $Q$ modulo $m$, and put
$H = \operatorname{lcm}(h, \rho(m))$. Then $\pi(m) = H$ or $\pi(m) = 2H$. If moreover
$m = \ell^i$ for an odd prime $\ell$ and some $i \ge 1$, then $\pi(m) = 2H$ when the $2$-adic
valuations of $h$ and $\rho(m)$ differ, and $\pi(m) = H$ when they are equal and positive.

Source: [Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences* (Theorem 3.1, pp. 31–32)][krizek2024periodlengths], which is
stated there for nondegenerate Lucas sequences and $m \ge 2$; derived here for every pair
$(P, Q)$ with $Q \ne 0$ and every $m \ge 1$ coprime to $Q$. -/
public theorem lucasUPeriod_eq_lcm_orderOf_of_pos (params : LucasSequenceParams) (m : ℕ)
    (hm : 0 < m) (hmb : IsCoprime (m : ℤ) params.q) :
    (lucasUPeriod params m =
        Nat.lcm (orderOf (params.q : ZMod m)) (lucasURestrictedPeriod params m) ∨
      lucasUPeriod params m =
        2 * Nat.lcm (orderOf (params.q : ZMod m)) (lucasURestrictedPeriod params m)) ∧
    ∀ ℓ i : ℕ, ℓ.Prime → ℓ ≠ 2 → 1 ≤ i → m = ℓ ^ i →
      (padicValNat 2 (orderOf (params.q : ZMod m)) ≠
          padicValNat 2 (lucasURestrictedPeriod params m) →
        lucasUPeriod params m =
          2 * Nat.lcm (orderOf (params.q : ZMod m)) (lucasURestrictedPeriod params m)) ∧
      (padicValNat 2 (orderOf (params.q : ZMod m)) =
          padicValNat 2 (lucasURestrictedPeriod params m) →
        0 < padicValNat 2 (lucasURestrictedPeriod params m) →
        lucasUPeriod params m =
          Nat.lcm (orderOf (params.q : ZMod m)) (lucasURestrictedPeriod params m)) := by
  obtain ⟨hπpos, hρpos, -, -⟩ :=
    lucasUPeriod_isPeriod_of_secondOrder params m hm hmb _ (lucasU_add_two params)
  have core := wyler_core hπpos hρpos (period_dvd_mul_restricted_iff params m hm hmb)
    (multiplier_sq_modEq params m hm hmb) (orderOf_dvd_iff_modEq params m)
    ((orderOf_dvd_iff_modEq params m _).2 (pow_period_modEq_one params m))
    (restricted_dvd_period params m hm hmb)
  refine ⟨core.1, fun ℓ i hℓ hℓ2 hi hmℓ => core.2 ?_ ?_ ?_⟩
  · intro x hx
    subst hmℓ
    exact modEq_one_or_neg_one_of_sq hℓ hℓ2 hx
  · intro h1
    have h2 : (m : ℤ) ∣ 2 := by
      have := Int.modEq_iff_dvd.mp h1
      simpa using this
    have h2' : m ∣ 2 := by exact_mod_cast h2
    have hℓ3 : 3 ≤ ℓ := by
      have := hℓ.two_le
      omega
    have : 3 ≤ m := by
      rw [hmℓ]
      calc 3 ≤ ℓ := hℓ3
        _ = ℓ ^ 1 := (pow_one ℓ).symm
        _ ≤ ℓ ^ i := Nat.pow_le_pow_right hℓ.pos hi
    have := Nat.le_of_dvd two_pos h2'
    omega
  · intro n hn
    subst hmℓ
    rw [hn]
    exact multiplier_modEq_neg_pow params hℓ hℓ2 hi hmb n hn

-- The nondegeneracy hypothesis `hnd` is not needed: the statement is the case `m ≥ 2` of
-- `lucasUPeriod_eq_lcm_orderOf_of_pos`.
set_option linter.unusedVariables false in
/-- **Wyler's theorem on the period of a Lucas sequence.** Let $U$ be the Lucas sequence with
integer parameters $P$ and $Q$, where the pair $(P, Q)$ is nondegenerate, and write $\pi(m)$ and
$\rho(m)$ for the period and the restricted period of $U$ modulo $m$. Let $m \ge 2$ with
$\gcd(m, Q) = 1$, let $h$ be the multiplicative order of $Q$ modulo $m$, and put
$H = \operatorname{lcm}(h, \rho(m))$. Then $\pi(m) = H$ or $\pi(m) = 2H$. If moreover
$m = \ell^i$ for an odd prime $\ell$ and some $i \ge 1$, then $\pi(m) = 2H$ when the $2$-adic
valuations of $h$ and $\rho(m)$ differ, and $\pi(m) = H$ when they are equal and positive.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 3.1
(`integers-2024-A36-thm-3-1`). -/
@[nolint unusedArguments]
public theorem lucasUPeriod_eq_lcm_orderOf (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) (m : ℕ) (hm : 2 ≤
        m) (hmb : IsCoprime (m : ℤ) params.q) :
    (lucasUPeriod params m =
        Nat.lcm (orderOf (params.q : ZMod m)) (lucasURestrictedPeriod params m) ∨
      lucasUPeriod params m =
        2 * Nat.lcm (orderOf (params.q : ZMod m)) (lucasURestrictedPeriod params m)) ∧
    ∀ ℓ i : ℕ, ℓ.Prime → ℓ ≠ 2 → 1 ≤ i → m = ℓ ^ i →
      (padicValNat 2 (orderOf (params.q : ZMod m)) ≠
          padicValNat 2 (lucasURestrictedPeriod params m) →
        lucasUPeriod params m =
          2 * Nat.lcm (orderOf (params.q : ZMod m)) (lucasURestrictedPeriod params m)) ∧
      (padicValNat 2 (orderOf (params.q : ZMod m)) =
          padicValNat 2 (lucasURestrictedPeriod params m) →
        0 < padicValNat 2 (lucasURestrictedPeriod params m) →
        lucasUPeriod params m =
          Nat.lcm (orderOf (params.q : ZMod m)) (lucasURestrictedPeriod params m)) :=
  lucasUPeriod_eq_lcm_orderOf_of_pos params m (by omega) hmb

end

end MetaMathlibExt
