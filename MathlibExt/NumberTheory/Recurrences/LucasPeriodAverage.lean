/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LucasSequence
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Periods and sums of second-order recurrences

For a positive modulus coprime to $Q$, the recurrence step permutes pairs of residues.
The full Lucas period preserves every solution, and the restricted period multiplies every
solution by the same Lucas term. If the modulus is also coprime to $P-Q-1$, telescoping shows
that it divides the sum over any whole number of periods.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Period of a Lucas sequence modulo $m$.** For a Lucas sequence $U = U(P, Q)$ and a natural
number $m$, the least period $\pi_U(m)$ of $U$ modulo $m$ is the minimal period of the pair
$(0, 1)$ under the map $(x, y) \mapsto (y, P y - Q x)$ on pairs of residues modulo $m$, that is,
the least $r > 0$ with $U_r \equiv 0 \pmod m$ and $U_{r+1} \equiv 1 \pmod m$, and $0$ if there
is no such $r$.

For $m > 0$, $\pi_U(m) = 0$ exactly when $U$ is not purely periodic modulo $m$, that is, when
$\gcd(m, Q) > 1$. For $m = 0$ the residues are integers and the congruences are equalities; this
value has no meaning in the paper (for the Fibonacci sequence it is $0$).

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Section 1, equation
(1.11). -/
noncomputable def lucasUPeriod (params : LucasSequenceParams) (m : ℕ) : ℕ :=
  Function.minimalPeriod
    (fun x : ZMod m × ZMod m => (x.2, (params.p : ZMod m) * x.2 - (params.q : ZMod m) * x.1))
    (0, 1)

/-- **Restricted period of a Lucas sequence modulo $m$.** For a Lucas sequence $U = U(P, Q)$ and
a natural number $m$, the least restricted period $\rho_U(m)$ of $U$ modulo $m$ is the least
$s > 0$ such that $m \mid U_s$ and $U_{s+1}$ is coprime to $m$, and $0$ if there is no such $s$.

In the paper's terms, $U_{s+1} \equiv M \pmod m$ for a multiplier $M$ coprime to $m$; for
$s = \rho_U(m)$ this $U_{s+1}$ is the multiplier $M_U(m)$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Section 1, equations
(1.10) and (1.12). -/
noncomputable def lucasURestrictedPeriod (params : LucasSequenceParams) (m : ℕ) : ℕ :=
  sInf {s : ℕ | 0 < s ∧ (m : ℤ) ∣ lucasU params s ∧ IsCoprime (lucasU params (s + 1)) (m : ℤ)}

namespace lucasUPeriod_isPeriod_of_secondOrder

variable {R : Type*} [CommRing R]

private def step (p q : R) (x : R × R) : R × R := (x.2, p * x.2 - q * x.1)

private theorem iterate_pair {p q : R} (w : ℕ → R)
    (hw : ∀ k, w (k + 2) = p * w (k + 1) - q * w k) (r : ℕ) :
    (step p q)^[r] (w 0, w 1) = (w r, w (r + 1)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    exact Prod.ext rfl (hw r).symm

/-- If the Lucas pair returns up to a scalar, so does every initial pair. -/
private theorem scaled_pair {p q c : R} {r : ℕ} (hr : (step p q)^[r] (0, 1) = (0, c))
    (w : ℕ → R) (hw : ∀ k, w (k + 2) = p * w (k + 1) - q * w k) :
    (w r, w (r + 1)) = (c * w 0, c * w 1) := by
  -- This linear change of initial values sends (0, 1) to the initial pair of w.
  let g (x : R × R) := (w 0 * x.2 + (w 1 - p * w 0) * x.1, w 1 * x.2 - q * w 0 * x.1)
  have comm : Function.Commute g (step p q) := by
    intro x
    apply Prod.ext <;> dsimp [g, step] <;> ring
  have h := comm.iterate_right r (0, 1)
  rw [hr, show g (0, 1) = (w 0, w 1) by simp [g], iterate_pair w hw] at h
  simpa [g, mul_comm] using h.symm

private theorem period_pos (params : LucasSequenceParams) (m : ℕ) (hm : 0 < m)
    (hmb : IsCoprime (m : ℤ) params.q) : 0 < lucasUPeriod params m := by
  have : NeZero m := ⟨hm.ne'⟩
  have hq : IsUnit (params.q : ZMod m) := by
    simpa [ZMod.natCast_self, isCoprime_zero_left] using hmb.intCast (R := ZMod m)
  have hinj : Function.Injective (step (params.p : ZMod m) (params.q : ZMod m)) := by
    intro x y h
    have h₂ : x.2 = y.2 := congrArg Prod.fst h
    have h₁ := congrArg Prod.snd h
    dsimp [step] at h₁
    rw [h₂] at h₁
    exact Prod.ext (hq.mul_left_cancel (sub_right_inj.mp h₁)) h₂
  exact Function.minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts (0, 1))

end lucasUPeriod_isPeriod_of_secondOrder

open lucasUPeriod_isPeriod_of_secondOrder in
/-- **Periods of second-order recurrences modulo $m$.** Let $U$ be the Lucas sequence with
integer parameters $P$ and $Q \neq 0$, let $m$ be a positive integer with $\gcd(m, Q) = 1$, and
write $\pi(m)$ and $\rho(m)$ for the period and the restricted period of $U$ modulo $m$. Then
$\pi(m) > 0$ and $\rho(m) > 0$, and every integer sequence $w$ with
$w_{k+2} = P w_{k+1} - Q w_k$ for all $k$ satisfies $w_{n + \pi(m)} \equiv w_n \pmod m$ and
$w_{n + \rho(m)} \equiv U_{\rho(m) + 1} w_n \pmod m$ for every natural number $n$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 1.1
(`integers-2024-A36-thm-1-1`). -/
theorem lucasUPeriod_isPeriod_of_secondOrder (params : LucasSequenceParams)
    (m : ℕ) (hm : 0 < m) (hmb : IsCoprime (m : ℤ) params.q) (w : ℕ → ℤ)
    (hw : ∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) :
    0 < lucasUPeriod params m ∧ 0 < lucasURestrictedPeriod params m ∧
    (∀ n, w (n + lucasUPeriod params m) ≡ w n [ZMOD m]) ∧
    (∀ n, w (n + lucasURestrictedPeriod params m) ≡
      lucasU params (lucasURestrictedPeriod params m + 1) * w n [ZMOD m]) := by
  let π := lucasUPeriod params m
  let ρ := lucasURestrictedPeriod params m
  let u (k : ℕ) : ZMod m := lucasU params k
  let f := step (params.p : ZMod m) (params.q : ZMod m)
  have orbit (k : ℕ) : f^[k] (0, 1) = (u k, u (k + 1)) := by
    have hu (j : ℕ) : u (j + 2) = params.p * u (j + 1) - params.q * u j := by
      simp [u, lucasU_add_two]
    simpa [u, lucasU, f] using iterate_pair u hu k
  have hπ : f^[π] (0, 1) = (0, 1) := Function.iterate_minimalPeriod
  have hπpos := period_pos params m hm hmb
  obtain ⟨hu₀, hu₁⟩ := Prod.mk.inj ((orbit π).symm.trans hπ)
  -- The full period witnesses nonemptiness in the definition of the restricted period.
  have hcop : IsCoprime (lucasU params (π + 1)) (m : ℤ) := by
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (lucasU params (π + 1)) m).mp
      (by simpa [u] using hu₁.symm)
    simpa using IsCoprime.add_one_left_of_dvd hd
  have hmem : π ∈ {s : ℕ | 0 < s ∧ (m : ℤ) ∣ lucasU params s ∧
      IsCoprime (lucasU params (s + 1)) (m : ℤ)} :=
    ⟨hπpos, (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hu₀, hcop⟩
  obtain ⟨hρpos, hρdvd, -⟩ := Nat.sInf_mem ⟨π, hmem⟩
  have shift (r : ℕ) (c : ZMod m) (hr : f^[r] (0, 1) = (0, c)) (n : ℕ) :
      (w (n + r) : ZMod m) = c * w n := by
    let v (k : ℕ) : ZMod m := w (n + k)
    have hv (k : ℕ) : v (k + 2) = params.p * v (k + 1) - params.q * v k := by
      simp [v, ← Nat.add_assoc, hw]
    exact congrArg Prod.fst (scaled_pair hr v hv)
  refine ⟨hπpos, hρpos, fun n => ?_, fun n => ?_⟩
  · exact (ZMod.intCast_eq_intCast_iff _ _ m).mp (by simpa using shift π 1 hπ n)
  · have hρ : f^[ρ] (0, 1) = (0, u (ρ + 1)) := by
      rw [orbit, show u ρ = 0 from (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hρdvd]
    exact (ZMod.intCast_eq_intCast_iff _ _ m).mp (by simpa [u] using shift ρ _ hρ n)

namespace secondOrder_sum_dvd_of_period_dvd

variable {R : Type*} [CommRing R]

private theorem mul_sum {p q : R} (w : ℕ → R)
    (hw : ∀ k, w (k + 2) = p * w (k + 1) - q * w k) (r : ℕ) :
    (p - q - 1) * ∑ i ∈ Finset.Icc 1 r, w i = w (r + 1) - w 1 - q * (w r - w 0) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 r), mul_add, ih, hw r]
    ring

end secondOrder_sum_dvd_of_period_dvd

/-!
## Lucas sum identities

For integer parameters $P$ and $Q \ne 0$, the two identities for the sum of the first $n$
Lucas terms hold for every $n \ge 0$. They use $P-Q-1$ when it is nonzero and $Q-1$ when
$P-Q-1=0$. The identities clear denominators, so the second also applies to the repeated
root case $(P,Q)=(2,1)$.

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, pp. 1–41,
  Corollary 2.1 (i)–(ii), p. 10, and Theorem 2.2, equations (2.1)–(2.2), p. 9.
  <https://math.colgate.edu/~integers/y36/y36.pdf#page=10>
* Dan Kalman and Robert Mena, *The Fibonacci Numbers—Exposed*, Mathematics Magazine 76
  (2003), pp. 167–181, especially pp. 176–177, is the source cited there for the
  general recurrence sums. The proof below instead telescopes the recurrence directly.
-/

open secondOrder_sum_dvd_of_period_dvd in
/-- **Sum of the first $n$ terms of a Lucas sequence.** Let $U$ be the Lucas sequence
$U_0 = 0$, $U_1 = 1$, $U_{j+2} = P U_{j+1} - Q U_j$ with integer parameters $P$ and $Q \ne 0$,
and let $B(n) = U_1 + \cdots + U_n$. For every $n \ge 0$: if $P - Q - 1 \ne 0$, then
$(P - Q - 1) B(n) = U_{n+1} - 1 - Q U_n$; if $P - Q - 1 = 0$, then
$(Q - 1) B(n) = U_{n+1} - 1 - n$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Corollary 2.1
(`integers-2024-A36-cor-2-1`). -/
public theorem lucasU_sum_formula (params : LucasSequenceParams) (n : ℕ) :
    (params.p - params.q - 1 ≠ 0 →
      (params.p - params.q - 1) * ∑ i ∈ Finset.Icc 1 n, lucasU params i =
        lucasU params (n + 1) - 1 - params.q * lucasU params n) ∧
    (params.p - params.q - 1 = 0 →
      (params.q - 1) * ∑ i ∈ Finset.Icc 1 n, lucasU params i = lucasU params (n + 1) - 1 - n) := by
  have hzero : lucasU params 0 = 0 := rfl
  have hone : lucasU params 1 = 1 := rfl
  have htel (k : ℕ) := mul_sum (lucasU params) (lucasU_add_two params) k
  simp only [hzero, hone, sub_zero] at htel
  constructor
  · intro _
    exact htel n
  · intro hab
    simp only [hab, zero_mul] at htel
    induction n with
    | zero => simp [hone]
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), mul_add, ih, Nat.cast_succ]
      linear_combination htel (n + 1)

-- The source assumes the factor is nonzero. Coprimality already suffices for cancellation.
set_option linter.unusedVariables false in
open secondOrder_sum_dvd_of_period_dvd lucasUPeriod_isPeriod_of_secondOrder in
/-- **Sums of a second-order recurrence over whole periods.** Let $P, Q$ be integers with $Q \ne 0$,
let $U = U(P, Q)$ be their Lucas sequence, write $a = P$ and $b = -Q$, and suppose
$a + b - 1 \ne 0$. Let $n > 0$ be coprime to $b(a + b - 1)$, and let $\pi_U(n)$ be the period of
$U$ modulo $n$: the least $r > 0$ with $U_r \equiv 0$ and $U_{r+1} \equiv 1 \pmod n$, or $0$ if
there is none. Then $\pi_U(n) > 0$, and for every $r \ge 0$ divisible by $\pi_U(n)$ and every
integer sequence $w$ with $w_{k+2} = a w_{k+1} + b w_k$ for all $k \ge 0$, $n$ divides
$w_1 + \dots + w_r$.

Part (ii) of the corollary is false as printed and is omitted: for $(a, b) = (-6, 7)$, so that
$a + b - 1 = 0$, the number $n = 3$ is coprime to $7 \cdot (-8)$ and $\pi_U(3) = 2$, but
$U_1 + U_2 = 1 - 6 = -5$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Corollary 2.2
(`integers-2024-A36-cor-2-2`). -/
theorem secondOrder_sum_dvd_of_period_dvd (params : LucasSequenceParams)
    (hab : params.p - params.q - 1 ≠ 0) (n : ℕ) (hn : 0 < n)
    (hcop : IsCoprime (n : ℤ) (params.q * (params.p - params.q - 1))) :
    0 < lucasUPeriod params n ∧
    ∀ r, lucasUPeriod params n ∣ r → ∀ w : ℕ → ℤ,
      (∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) →
      (n : ℤ) ∣ ∑ i ∈ Finset.Icc 1 r, w i := by
  refine ⟨period_pos params n hn hcop.of_mul_right_left, ?_⟩
  intro r hr w hw
  let v (k : ℕ) : ZMod n := w k
  have hv (k : ℕ) : v (k + 2) = params.p * v (k + 1) - params.q * v k := by
    simp [v, hw k]
  have hperiod := Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr hr
  have hreturn : (v r, v (r + 1)) = (v 0, v 1) := by
    simpa using scaled_pair (c := 1) hperiod v hv
  obtain ⟨h₀, h₁⟩ := Prod.mk.inj hreturn
  apply hcop.of_mul_right_right.dvd_of_dvd_mul_left
  rw [mul_sum w hw]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp
  push_cast
  change v (r + 1) - v 1 - params.q * (v r - v 0) = 0
  simp [h₀, h₁]

-- The discriminant hypothesis is retained from the source, but the identities do not need it.
set_option linter.unusedVariables false in
open secondOrder_sum_dvd_of_period_dvd lucasUPeriod_isPeriod_of_secondOrder in
/-- **Sum formula for second-order recurrences.** Let $P, Q$ be integers with $Q \ne 0$ and
$P^2 - 4Q \ne 0$, let $U = U(P, Q)$ be their Lucas sequence, write $a = P$ and $b = -Q$, and let
$w$ be an integer sequence with $w_{k+2} = a w_{k+1} + b w_k$ for all $k \ge 0$. For $n \ge 0$
let $B(n) = w_1 + \dots + w_n$, and for $n > 0$ let $\pi_U(n)$ be the period of $U$ modulo $n$:
the least $r > 0$ with $U_r \equiv 0$ and $U_{r+1} \equiv 1 \pmod n$, or $0$ if there is none.
If $a + b - 1 \ne 0$, then for every $n \ge 0$

$$(a + b - 1) B(n) = w_{n+1} - w_1 + b (w_n - w_0),$$

and for every $n > 0$ coprime to $b$ and every $r \ge 0$ divisible by $\pi_U(n)$, $n$ divides
$w_{r+1} - w_1 + b (w_r - w_0)$. If $a + b - 1 = 0$, then for every $n \ge 0$

$$(-b - 1) B(n) = (w_1 - w_0) U_{n+1} - n (w_1 + b w_0) + w_0 - w_1.$$

The congruence $K(s) \equiv 0 \pmod n$ claimed in part (ii) of the source, for the source's
quantity $K(s)$, is false as printed and is omitted: for $(a, b) = (-6, 7)$, $w = U$ and $n = 3$
one has $\gcd(3, 7) = 1$ and $\pi_U(3) = 2$, but $K(2) = 40$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.2
(`integers-2024-A36-thm-2-2`). -/
public theorem secondOrder_sum_formula (params : LucasSequenceParams)
    (hD : params.p ^ 2 - 4 * params.q ≠ 0) (w : ℕ → ℤ)
    (hw : ∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) :
    (params.p - params.q - 1 ≠ 0 →
      (∀ n, (params.p - params.q - 1) * ∑ i ∈ Finset.Icc 1 n, w i =
        w (n + 1) - w 1 - params.q * (w n - w 0)) ∧
      ∀ n r : ℕ, 0 < n → IsCoprime (n : ℤ) params.q → lucasUPeriod params n ∣ r →
        (n : ℤ) ∣ w (r + 1) - w 1 - params.q * (w r - w 0)) ∧
    (params.p - params.q - 1 = 0 →
      ∀ n : ℕ, (params.q - 1) * ∑ i ∈ Finset.Icc 1 n, w i =
        (w 1 - w 0) * lucasU params (n + 1) - n * (w 1 - params.q * w 0) + w 0 - w 1) := by
  constructor
  · intro _
    refine ⟨mul_sum w hw, ?_⟩
    intro n r _ _ hr
    let v (k : ℕ) : ZMod n := w k
    have hv (k : ℕ) : v (k + 2) = params.p * v (k + 1) - params.q * v k := by
      simp [v, hw k]
    have hperiod := Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr hr
    have hreturn : (v r, v (r + 1)) = (v 0, v 1) := by
      simpa using scaled_pair (c := 1) hperiod v hv
    obtain ⟨h₀, h₁⟩ := Prod.mk.inj hreturn
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp
    push_cast
    change v (r + 1) - v 1 - params.q * (v r - v 0) = 0
    simp [h₀, h₁]
  · intro hab n
    have hu (k : ℕ) : lucasU params (k + 1) - params.q * lucasU params k = 1 := by
      have htel := mul_sum (lucasU params) (lucasU_add_two params) k
      simp only [hab, zero_mul, lucasU, sub_zero] at htel
      linear_combination -htel
    have hlinear (k : ℕ) : w k = (w 1 - w 0) * lucasU params k + w 0 := by
      induction k using Nat.twoStepInduction with
      | zero => simp [lucasU]
      | one => simp [lucasU]
      | more k ih₀ ih₁ =>
        rw [hw k, lucasU_add_two, ih₀, ih₁]
        linear_combination w 0 * hab
    induction n with
    | zero => simp [lucasU]
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), mul_add, ih, hlinear (n + 1)]
      simp only [Nat.cast_add, Nat.cast_one]
      linear_combination -(w 1 - w 0) * hu (n + 1)

end

end MetaMathlibExt
