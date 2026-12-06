/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `S`-Diophantine tuples and the Case III and IV bounds

In Case III with positive initial `q`-adic valuation, the factorizations
force incompatible divisibility and size bounds on a reduced difference.

The Case IV factorizations give two estimates for the ratio `c / b` and hence an upper
bound on `d`. The pure `q`-power `ad + 1` then gives the bound on `b`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **$S$-Diophantine tuples.** Let $S$ be a finite set of natural numbers. A finite set $s$ of
natural numbers is an $S$-Diophantine tuple if all its elements are positive and, for all
distinct $a, b \in s$, every prime factor of $ab + 1$ lies in $S$. A tuple $(a_1, \dots, a_m)$ of
distinct positive integers is encoded by the set of its entries, which has $m$ elements.

Source: Volker Ziegler, *On the Existence of `{p, q}`-Diophantine Quadruples and Quintuples*,
INTEGERS 25 (2025), Article A92, Section 1 (definition of `S`-Diophantine `m`-tuples). -/
def IsSDiophantineTuple (S s : Finset ℕ) : Prop :=
  (∀ a ∈ s, 0 < a) ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (a * b + 1).primeFactors ⊆ S

end

private theorem eq_pow_padicValNat_mul_pow_padicValNat {p q n : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hn : n ≠ 0) (hs : n.primeFactors ⊆ {p, q}) :
    n = p ^ padicValNat p n * q ^ padicValNat q n := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp,
    Nat.multiplicity_eq_factorization hq]
  calc
    n = n.factorization.prod (· ^ ·) := (Nat.prod_factorization_pow_eq_self hn).symm
    _ = ∏ r ∈ ({p, q} : Finset ℕ), r ^ n.factorization r :=
      n.factorization.prod_of_support_subset hs (· ^ ·) (fun _ _ ↦ pow_zero _)
    _ = _ := Finset.prod_pair hpq

-- Only the five products that occur in the ratio and divisibility estimates are needed.
private theorem caseIV_bound_of_products {a b c d G T U : ℕ} (ha : 0 < a) (hbc : b < c)
    (hcd : c < d) (hT : 0 < T) (hs₁ : 35 ≤ a * b + 1) (hs₂ : a * c + 1 = (a * b + 1) * T)
    (hs₃ : 125 ≤ a * d + 1) (hs₅ : b * d + 1 = G * T) (hs₆ : c * d + 1 = G * U) :
    (b : ℝ) < 1042 / 1000 * T := by
  -- Cancel the common divisor G from cd + 1 and bd + 1: it is coprime to their shared d.
  have hUT : T < U := by
    have h : b * d + 1 < c * d + 1 := by
      exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hbc (by omega)) 1
    rw [hs₅, hs₆] at h
    exact Nat.lt_of_mul_lt_mul_left h
  have hG : G ∣ b * d + 1 := hs₅ ▸ dvd_mul_right G T
  have hcop : d.Coprime G := Nat.Coprime.of_dvd_right hG (by simp)
  have hdvd : d ∣ U - T := by
    apply hcop.dvd_of_dvd_mul_left
    rw [Nat.mul_sub, ← hs₆, ← hs₅, Nat.add_sub_add_right, ← Nat.sub_mul]
    exact dvd_mul_left d (c - b)
  have hdU : d < U := by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hUT) hdvd
    omega
  -- Cross-multiply both estimates for c / b, without introducing division.
  have har : 0 < (a : ℝ) := by exact_mod_cast ha
  have hTr : 0 < (T : ℝ) := by exact_mod_cast hT
  have hbcr : (b : ℝ) < c := by exact_mod_cast hbc
  have h₁ : (35 : ℝ) ≤ (a : ℝ) * b + 1 := by exact_mod_cast hs₁
  have h₂ : (a : ℝ) * c + 1 = ((a : ℝ) * b + 1) * T := by exact_mod_cast hs₂
  have h₅ : (b : ℝ) * d + 1 = (G : ℝ) * T := by exact_mod_cast hs₅
  have h₆ : (c : ℝ) * d + 1 = (G : ℝ) * U := by exact_mod_cast hs₆
  have hlower : (b : ℝ) * U < (c : ℝ) * T := by
    apply lt_of_mul_lt_mul_left ?_ (Nat.cast_nonneg G)
    calc
      _ = (b : ℝ) * ((c : ℝ) * d + 1) := by rw [h₆]; ring
      _ < (c : ℝ) * ((b : ℝ) * d + 1) := by nlinarith only [hbcr]
      _ = _ := by rw [h₅]; ring
  have hupper : (c : ℝ) < 103 / 100 * b * T := by
    have hab' : (1 : ℝ) < 3 / 100 * ((a : ℝ) * b) := by linarith only [h₁]
    apply lt_of_mul_lt_mul_left ?_ har.le
    nlinarith only [h₂, mul_lt_mul_of_pos_right hab' hTr]
  have hU : (U : ℝ) < 103 / 100 * (T : ℝ) ^ 2 := by
    apply lt_of_mul_lt_mul_left ?_ (Nat.cast_nonneg b)
    nlinarith only [hlower, mul_lt_mul_of_pos_right hupper hTr]
  have hd : (d : ℝ) < 103 / 100 * (T : ℝ) ^ 2 :=
    (show (d : ℝ) < (U : ℝ) by exact_mod_cast hdU).trans hU
  -- Since ad + 1 ≥ 125 and ad > ac, we have ad > (124/125) * (ac + 1).
  have h₃ : (125 : ℝ) ≤ (a : ℝ) * d + 1 := by exact_mod_cast hs₃
  have had : (124 / 125 : ℝ) * ((a : ℝ) * d + 1) ≤ (a : ℝ) * d := by
    linarith only [h₃]
  have hcdr : (c : ℝ) < d := by exact_mod_cast hcd
  have hacd : (a : ℝ) * c + 1 < (a : ℝ) * d + 1 :=
    add_lt_add_left (mul_lt_mul_of_pos_left hcdr har) 1
  have hac : (124 / 125 : ℝ) * ((a : ℝ) * c + 1) < (a : ℝ) * d :=
    (mul_lt_mul_of_pos_left hacd (by norm_num)).trans_le had
  have hb : (124 / 125 : ℝ) * b < 103 / 100 * T := by
    rw [h₂] at hac
    apply lt_of_mul_lt_mul_left ?_ (mul_nonneg har.le hTr.le)
    nlinarith only [hac, hTr, mul_lt_mul_of_pos_left hd har]
  linarith only [hb, hTr]

/-- **Bound on $b$ in Case IV for $\{p, q\}$-Diophantine quadruples.** Let $p$ and $q$ be
primes with $p \equiv 3 \pmod 4$, $p \ge 7$ and $q \equiv 1 \pmod 4$, and let $a < b < c < d$
be natural numbers such that $\{a, b, c, d\}$ is a $\{p, q\}$-Diophantine tuple. Write
$s_1, \dots, s_6$ for $ab + 1, ac + 1, ad + 1, bc + 1, bd + 1, cd + 1$, and let $\alpha_i$ and
$\beta_i$ be the exponents of $p$ and $q$ in the prime factorization of $s_i$. Suppose that
$0 = \alpha_3 = \alpha_4 < \alpha_1 = \alpha_2 < \alpha_5 < \alpha_6$ and
$0 < \beta_1 = \beta_6 < \beta_2 = \beta_5$, $\beta_5 < \beta_3$, $\beta_5 < \beta_4$. Then
$b < 1.042 \, q^{\beta_2 - \beta_1}$.

The assumptions on the exponents are Case IV of Table 1 of the source together with
$\beta_1 > 0$.

Source: Volker Ziegler, *On the Existence of `{p, q}`-Diophantine Quadruples and Quintuples*,
INTEGERS 25 (2025), Article A92, Lemma 7 (`integers-2025-A92-lem-7`). -/
public theorem sDiophantine_quadruple_caseIV_bound {p q a b c d : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp3 : p % 4 = 3) (hp7 : 7 ≤ p) (hq1 : q % 4 = 1) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hS : IsSDiophantineTuple {p, q} {a, b, c, d})
    (hcase : padicValNat p (a * d + 1) = 0 ∧ padicValNat p (b * c + 1) = 0 ∧
      0 < padicValNat p (a * b + 1) ∧ padicValNat p (a * b + 1) = padicValNat p (a * c + 1) ∧
      padicValNat p (a * c + 1) < padicValNat p (b * d + 1) ∧
      padicValNat p (b * d + 1) < padicValNat p (c * d + 1) ∧
      0 < padicValNat q (a * b + 1) ∧ padicValNat q (a * b + 1) = padicValNat q (c * d + 1) ∧
      padicValNat q (c * d + 1) < padicValNat q (a * c + 1) ∧
      padicValNat q (a * c + 1) = padicValNat q (b * d + 1) ∧
      padicValNat q (b * d + 1) < padicValNat q (a * d + 1) ∧
      padicValNat q (b * d + 1) < padicValNat q (b * c + 1)) :
    let β := padicValNat q (a * b + 1)
    let β' := padicValNat q (a * c + 1)
    (b : ℝ) < 1042 / 1000 * (q : ℝ) ^ (β' - β) := by
  dsimp only
  set α := padicValNat p (a * b + 1)
  set α₅ := padicValNat p (b * d + 1)
  set α₆ := padicValNat p (c * d + 1)
  set β := padicValNat q (a * b + 1)
  set β' := padicValNat q (a * c + 1)
  set β₃ := padicValNat q (a * d + 1)
  obtain ⟨hα₃, _, hα, hα₁₂, _, hα₅₆, hβ, hβ₁₆, hβ₆₂, hβ₂₅, hβ₅₃, _⟩ := hcase
  have hpq : p ≠ q := by
    rintro rfl
    omega
  have hq5 : 5 ≤ q := by have := hq.two_le; omega
  have ha : 0 < a := hS.1 a (by simp)
  have hd' : a < d := hab.trans (hbc.trans hcd)
  have factor {x y : ℕ} (hx : x ∈ ({a, b, c, d} : Finset ℕ)) (hy : y ∈ ({a, b, c, d} : Finset ℕ))
      (hxy : x < y) : x * y + 1 = p ^ padicValNat p (x * y + 1) * q ^ padicValNat q (x * y + 1) :=
    eq_pow_padicValNat_mul_pow_padicValNat hp hq hpq (Nat.succ_ne_zero _) (hS.2 x hx y hy hxy.ne)
  let T := q ^ (β' - β)
  let U := p ^ (α₆ - α₅)
  let G := p ^ α₅ * q ^ β
  have hqsplit : q ^ β' = q ^ β * T := by
    dsimp only [T]
    rw [← pow_add, Nat.add_sub_of_le (hβ₁₆.trans_lt hβ₆₂).le]
  have hpsplit : p ^ α₆ = p ^ α₅ * U := by
    dsimp only [U]
    rw [← pow_add, Nat.add_sub_of_le hα₅₆.le]
  have h₁ : a * b + 1 = p ^ α * q ^ β := factor (by simp) (by simp) hab
  have hs₁ : 35 ≤ a * b + 1 := by
    rw [h₁]
    calc
      35 ≤ p ^ 1 * q ^ 1 := by simpa only [pow_one] using Nat.mul_le_mul hp7 hq5
      _ ≤ p ^ α * q ^ β :=
        Nat.mul_le_mul (pow_le_pow_right₀ hp.one_lt.le hα) (pow_le_pow_right₀ hq.one_lt.le hβ)
  have hs₂ : a * c + 1 = (a * b + 1) * T := by
    rw [factor (by simp) (by simp) (hab.trans hbc), ← hα₁₂, hqsplit, h₁, mul_assoc]
  have hs₃ : 125 ≤ a * d + 1 := by
    have heq : a * d + 1 = q ^ β₃ := by
      simpa only [hα₃, pow_zero, one_mul] using factor (by simp) (by simp) hd'
    rw [heq]
    calc
      125 = 5 ^ 3 := by decide
      _ ≤ q ^ 3 := Nat.pow_le_pow_left hq5 3
      _ ≤ q ^ β₃ := pow_le_pow_right₀ hq.one_lt.le (by omega)
  have hs₅ : b * d + 1 = G * T := by
    rw [factor (by simp) (by simp) (hbc.trans hcd), ← hβ₂₅, hqsplit]
    exact (mul_assoc _ _ _).symm
  have hs₆ : c * d + 1 = G * U := by
    rw [factor (by simp) (by simp) hcd, ← hβ₁₆, hpsplit]
    exact mul_right_comm _ _ _
  have hT : 0 < T := pow_pos hq.pos _
  simpa only [T, Nat.cast_pow] using caseIV_bound_of_products ha hbc hcd hT hs₁ hs₂ hs₃ hs₅ hs₆

private theorem lt_upper_product_quotient {a b c m u v : ℕ} (hab : a < b) (hc : 0 < c)
    (hu : a * c + 1 = m * u) (hv : b * c + 1 = m * v) : c < v := by
  have huv : u < v := by
    have h := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hab hc) 1
    rw [hu, hv] at h
    exact Nat.lt_of_mul_lt_mul_left h
  have hcop : c.Coprime m := Nat.Coprime.of_dvd_right ⟨u, hu⟩ (by simp)
  have hdvd : c ∣ v - u := by
    apply hcop.dvd_of_dvd_mul_left
    rw [Nat.mul_sub, ← hv, ← hu, Nat.add_sub_add_right, ← Nat.sub_mul]
    exact Nat.dvd_mul_left c (b - a)
  have hu' : 0 < u := by
    cases u with
    | zero => simp at hu
    | succ u => exact Nat.succ_pos u
  exact (Nat.le_of_dvd (Nat.sub_pos_of_lt huv) hdvd).trans_lt (by omega)

-- The quotient bound is sharp: (1 * 4 + 1) / 5 = 1 and (6 * 4 + 1) / 5 = 5.
example : 4 < 5 :=
  lt_upper_product_quotient (a := 1) (b := 6) (c := 4) (m := 5) (u := 1) (v := 5)
    (by decide) (by decide) rfl rfl

private theorem caseIII_impossible_of_products {a b c d P B K M L : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hP : 0 < P) (hB : 2 ≤ B)
    (h₁ : a * b + 1 = P * B) (h₂ : a * c + 1 = B * K * L)
    (h₃ : a * d + 1 = P * B * K) (h₄ : b * c + 1 = B * K * (P * M))
    (h₆ : P * M * B ∣ c * d + 1) : False := by
  have hc : 0 < c := ha.trans (hab.trans hbc)
  have hpb : 0 < P * B := Nat.mul_pos hP (by omega)
  -- Since c is coprime to B * K, it divides the positive difference of the two quotients.
  have hcD : c < P * M := lt_upper_product_quotient hab hc h₂ h₄
  have hBK : B * K ≤ b := by
    by_contra! h
    have hle := Nat.mul_le_mul (show b + 1 ≤ B * K by omega)
      (show c + 1 ≤ P * M by omega)
    rw [← h₄] at hle
    have hgt : b * c + 1 < (b + 1) * (c + 1) := by
      calc
        _ < b * c + 1 + (b + c) := by omega
        _ = _ := by ring
    exact (not_lt_of_ge hle) hgt
  -- Cancel the shared factors in the two differences to get positive quotients w and z.
  have habPB : P * B ∣ a * b + 1 := h₁ ▸ dvd_rfl
  have hbcPB : P * B ∣ b * c + 1 := ⟨M * K, by rw [h₄]; ring⟩
  have hcopb : (P * B).Coprime b := Nat.Coprime.of_dvd_left habPB (by simp)
  have hdiff₁ : P * B ∣ b * (c - a) := by
    rw [Nat.mul_sub, mul_comm b a]
    simpa only [Nat.add_sub_add_right] using Nat.dvd_sub hbcPB habPB
  obtain ⟨w, hw⟩ := hcopb.dvd_of_dvd_mul_left hdiff₁
  have hwpos : 0 < w := by
    by_contra! hn
    have hz : w = 0 := by omega
    rw [hz, mul_zero] at hw
    omega
  have hca : c = a + (P * B) * w := by omega
  have hbw : b * w + 1 = M * K := Nat.eq_of_mul_eq_mul_left hpb (calc
    _ = b * ((P * B) * w) + (a * b + 1) := by rw [h₁]; ring
    _ = b * c + 1 := by rw [hca]; ring
    _ = _ := by rw [h₄]; ring)
  have hwM : B * w < M := by
    apply Nat.lt_of_mul_lt_mul_left (a := K)
    calc
      _ = (B * K) * w := by ring
      _ ≤ b * w := Nat.mul_le_mul_right w hBK
      _ < M * K := by omega
      _ = _ := mul_comm M K
  have hbcPMB : P * M * B ∣ b * c + 1 := ⟨K, by rw [h₄]; ring⟩
  have hcopc : (P * M * B).Coprime c := Nat.Coprime.of_dvd_left hbcPMB (by simp)
  have hdiff₂ : P * M * B ∣ (d - b) * c := by
    rw [Nat.sub_mul, mul_comm d c]
    simpa only [Nat.add_sub_add_right] using Nat.dvd_sub h₆ hbcPMB
  obtain ⟨z, hz⟩ := hcopc.dvd_of_dvd_mul_right hdiff₂
  have hzpos : 0 < z := by
    by_contra! hn
    have hz' : z = 0 := by omega
    rw [hz', mul_zero] at hz
    omega
  have hdb : d = b + (P * M * B) * z := by omega
  have haz : a * M * z + 1 = K := Nat.eq_of_mul_eq_mul_left hpb (calc
    _ = a * ((P * M * B) * z) + (a * b + 1) := by rw [h₁]; ring
    _ = a * d + 1 := by rw [hdb]; ring
    _ = _ := h₃)
  have haMK : a * M < K := by
    have h : a * M ≤ a * M * z := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (a * M) (show 1 ≤ z from hzpos)
    omega
  have hcform : c = a * M * K + w := calc
    c = a + (P * B) * w := hca
    _ = a + (a * b + 1) * w := by rw [h₁]
    _ = a * (b * w + 1) + w := by ring
    _ = _ := by rw [hbw]; ring
  -- K divides ac + 1 and hence aw + 1, which lies strictly between 0 and K.
  have hKac : K ∣ a * c + 1 := h₂ ▸ dvd_mul_of_dvd_left (Nat.dvd_mul_left K B) L
  have heq : a * c + 1 = a * (a * M) * K + (a * w + 1) := by rw [hcform]; ring
  have hKaw : K ∣ a * w + 1 :=
    (Nat.dvd_add_iff_right (Nat.dvd_mul_left K (a * (a * M)))).mpr (heq ▸ hKac)
  have hlt : a * w + 1 < K := calc
    _ ≤ a * (B * w) := by
      have hw' := Nat.mul_le_mul_right w hB
      have h := Nat.mul_le_mul_left a (show w + 1 ≤ B * w by omega)
      rw [Nat.mul_add, mul_one] at h
      omega
    _ < a * M := Nat.mul_lt_mul_of_pos_left hwM ha
    _ < K := haMK
  exact (not_lt_of_ge (Nat.le_of_dvd (Nat.succ_pos _) hKaw)) hlt

/-- **Bounds in Case III for $\{p, q\}$-Diophantine quadruples.** Let $p$ and $q$ be primes with
$p \equiv 3 \pmod 4$, $p \ge 7$ and $q \equiv 1 \pmod 4$, and let $a < b < c < d$ be natural
numbers such that $\{a, b, c, d\}$ is a $\{p, q\}$-Diophantine tuple. Put $s_1 = ab + 1$,
$s_2 = ac + 1$, $s_3 = ad + 1$, $s_4 = bc + 1$, $s_5 = bd + 1$, $s_6 = cd + 1$, and let
$\alpha_i$ and $\beta_i$ be the $p$-adic and $q$-adic valuations of $s_i$. Suppose that
$0 = \alpha_2 = \alpha_5 < \alpha_1 = \alpha_3 \le \alpha_4 < \alpha_6$ and
$0 < \beta_1 = \beta_6 < \beta_3 = \beta_4 < \beta_2 < \beta_5$ (Case III of Table 1, with
$\beta_1 > 0$). Then, with $\beta = \beta_1$ and $\beta' = \beta_3$, we have
$d < 1.03\, q^{2(\beta' - \beta)}$ and $b < 1.03\, q^{\beta' - \beta}$.

Source: Volker Ziegler, *On the Existence of `{p, q}`-Diophantine Quadruples and Quintuples*,
INTEGERS 25 (2025), Article A92, Lemma 6 (`integers-2025-A92-lem-6`). -/
public theorem sDiophantine_quadruple_caseIII_bounds {p q a b c d : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp3 : p % 4 = 3) (hp7 : 7 ≤ p) (hq1 : q % 4 = 1) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hS : IsSDiophantineTuple {p, q} {a, b, c, d})
    (hcase : padicValNat p (a * c + 1) = 0 ∧ padicValNat p (b * d + 1) = 0 ∧
      0 < padicValNat p (a * b + 1) ∧ padicValNat p (a * b + 1) = padicValNat p (a * d + 1) ∧
      padicValNat p (a * d + 1) ≤ padicValNat p (b * c + 1) ∧
      padicValNat p (b * c + 1) < padicValNat p (c * d + 1) ∧
      0 < padicValNat q (a * b + 1) ∧ padicValNat q (a * b + 1) = padicValNat q (c * d + 1) ∧
      padicValNat q (c * d + 1) < padicValNat q (a * d + 1) ∧
      padicValNat q (a * d + 1) = padicValNat q (b * c + 1) ∧
      padicValNat q (b * c + 1) < padicValNat q (a * c + 1) ∧
      padicValNat q (a * c + 1) < padicValNat q (b * d + 1)) :
    let β := padicValNat q (a * b + 1)
    let β' := padicValNat q (a * d + 1)
    (d : ℝ) < 103 / 100 * (q : ℝ) ^ (2 * (β' - β)) ∧ (b : ℝ) < 103 / 100 * (q : ℝ) ^ (β' - β) := by
  set α := padicValNat p (a * b + 1)
  set α' := padicValNat p (b * c + 1)
  set α₆ := padicValNat p (c * d + 1)
  set β := padicValNat q (a * b + 1)
  set β' := padicValNat q (a * d + 1)
  set γ := padicValNat q (a * c + 1)
  obtain ⟨hα₂, _, _, hα₁₃, hα₃₄, hα₄₆, hβ, hβ₁₆, hβ₆₃, hβ₃₄, hβ₄₂, _⟩ := hcase
  have hpq : p ≠ q := by
    intro h
    omega
  have ha : 0 < a := hS.1 a (by simp)
  have factor {x y : ℕ} (hx : x ∈ ({a, b, c, d} : Finset ℕ)) (hy : y ∈ ({a, b, c, d} : Finset ℕ))
      (hxy : x < y) : x * y + 1 = p ^ padicValNat p (x * y + 1) * q ^ padicValNat q (x * y + 1) :=
    eq_pow_padicValNat_mul_pow_padicValNat hp hq hpq (Nat.succ_ne_zero _) (hS.2 x hx y hy hxy.ne)
  let P := p ^ α
  let B := q ^ β
  let K := q ^ (β' - β)
  let M := p ^ (α' - α)
  let L := q ^ (γ - β')
  have hβle : β ≤ β' := (hβ₁₆.trans_lt hβ₆₃).le
  have hβ'le : β' ≤ γ := (hβ₃₄.trans_lt hβ₄₂).le
  have hαle : α ≤ α' := hα₁₃.trans_le hα₃₄
  have hP : 0 < P := pow_pos (lt_of_lt_of_le (by decide : 0 < (7 : ℕ)) hp7) _
  have hB : 2 ≤ B := hq.two_le.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ hq.one_lt.le hβ)
  have hqsplit : q ^ β' = B * K := by
    dsimp only [B, K]
    rw [← pow_add, Nat.add_sub_of_le hβle]
  have hqsplit' : q ^ γ = B * K * L := by
    rw [← hqsplit]
    dsimp only [L]
    rw [← pow_add, Nat.add_sub_of_le hβ'le]
  have hpsplit : p ^ α' = P * M := by
    dsimp only [P, M]
    rw [← pow_add, Nat.add_sub_of_le hαle]
  have h₁ : a * b + 1 = P * B := factor (by simp) (by simp) hab
  have h₂ : a * c + 1 = B * K * L := by
    rw [factor (by simp) (by simp) (hab.trans hbc), hα₂, pow_zero, one_mul, hqsplit']
  have h₃ : a * d + 1 = P * B * K := by
    rw [factor (by simp) (by simp) (hab.trans (hbc.trans hcd)), ← hα₁₃, hqsplit]
    exact (mul_assoc _ _ _).symm
  have h₄ : b * c + 1 = B * K * (P * M) := by
    rw [factor (by simp) (by simp) hbc, ← hβ₃₄, hpsplit, hqsplit, mul_comm]
  have h₆ : P * M * B ∣ c * d + 1 := by
    rw [factor (by simp) (by simp) hcd, ← hβ₁₆, ← hpsplit]
    exact Nat.mul_dvd_mul_right (pow_dvd_pow p hα₄₆.le) B
  -- The factorizations and the ordering are themselves inconsistent.
  exact (caseIII_impossible_of_products ha hab hbc hcd hP hB h₁ h₂ h₃ h₄ h₆).elim

end MetaMathlibExt
