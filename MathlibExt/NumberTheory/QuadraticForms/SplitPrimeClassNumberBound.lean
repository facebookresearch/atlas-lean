/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletCharacter.Quadratic
public import MathlibExt.NumberTheory.ImaginaryQuadraticDiscriminant
public import MathlibExt.NumberTheory.QuadraticForms.FormClassGroupCard
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A split prime to the power of the class number is at least $|D|/4$

For a negative discriminant $D$ and a prime $p$ with $\left(\frac{D}{p}\right) = 1$, this file
proves $p^{h(D)} \ge |D|/4$, in the form $|D| \le 4 p^{h(D)}$
(`natAbs_le_four_mul_pow_gaussClassNumber_of_neg_of_emod_four_of_prime_of_kroneckerSym_eq_one`).
This is a generalization of Oesterlé's inequality, which he states for fundamental
discriminants; his statement is
`natAbs_div_four_le_pow_gaussClassNumber_of_isFundamentalImaginaryQuadraticDiscriminant`.

The proof uses binary quadratic forms instead of ideals. A square root $b$ of $D$ modulo
$4 p^{h}$ (from Hensel's lemma in $\mathbb{Z}_p$) gives the forms
$g_n = (p^n, b, (b^2 - D)/4p^n)$, $1 \le n \le h$, with $[g_1]^n = [g_n]$ in the form class
group; as $h$ is the order of the group of classes of positive definite forms, $g_h$ is properly
equivalent to the principal form $(1, \varepsilon, (\varepsilon - D)/4)$,
$\varepsilon \in \{0, 1\}$, which therefore takes the value $p^h$ at a coprime pair $(x, y)$.
Then $4 p^h = (2x + \varepsilon y)^2 + |D| y^2$, and $y \ne 0$ since $p^h \ne 1$.
-/

@[expose] public section

set_option autoImplicit false

open BinaryQuadraticForm BinaryQuadraticForm.FormClass Polynomial

namespace MetaMathlibExt

section SquareRoot

/-- A Kronecker symbol $1$ at $2$ forces $D \equiv 1 \pmod 8$ when $D \equiv 0, 1 \pmod 4$. -/
private theorem emod_eight_of_kroneckerAtTwo_eq_one {D : ℤ} (h4 : D % 4 = 0 ∨ D % 4 = 1)
    (h : kroneckerAtTwo D = 1) : D % 8 = 1 := by
  unfold kroneckerAtTwo at h
  split_ifs at h <;> omega

/-- **Hensel's lemma for square roots.** Let $p$ be a prime and $D$ an integer. If
$a \in \mathbb{Z}_p$ satisfies $\|a^2 - D\| < \|2a\|^2$, then $D$ is a square in
$\mathbb{Z}_p$. -/
private theorem exists_padicInt_sq_eq_of_norm_lt {p : ℕ} [Fact p.Prime] {D : ℤ} {a : ℤ_[p]}
    (h : ‖a ^ 2 - (D : ℤ_[p])‖ < ‖2 * a‖ ^ 2) : ∃ z : ℤ_[p], z ^ 2 = D := by
  let F : ℤ[X] := X ^ 2 - C D
  have hF : ∀ a : ℤ_[p], aeval a F = a ^ 2 - D := fun a => by simp [F]
  have hF' : ∀ a : ℤ_[p], aeval a (derivative F) = 2 * a := fun a => by simp [F, map_ofNat]
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := F) (a := a) (by rw [hF, hF']; exact h)
  exact ⟨z, by rw [hF] at hz; linear_combination hz⟩

/-- For an odd prime $p$ with $\left(\frac{D}{p}\right) = 1$, $D$ is a square in $\mathbb{Z}_p$. -/
private theorem exists_padicInt_sq_eq_of_legendreSym_eq_one {p : ℕ} [Fact p.Prime] {D : ℤ}
    (hp2 : p ≠ 2) (hk : legendreSym p D = 1) : ∃ z : ℤ_[p], z ^ 2 = D := by
  have hD0 : (D : ZMod p) ≠ 0 := by
    intro h0
    rw [(legendreSym.eq_zero_iff p D).2 h0] at hk
    exact zero_ne_one hk
  obtain ⟨x, hx⟩ := (legendreSym.eq_one_iff p hD0).1 hk
  set n : ℤ := (x.val : ℤ) with hn_def
  have hnx : (n : ZMod p) = x := by simp [hn_def]
  have hdvd : (p : ℤ) ∣ n ^ 2 - D := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ?_
    push_cast
    rw [hnx, hx, sq, sub_self]
  have hn2 : ¬ (p : ℤ) ∣ 2 * n := by
    intro h
    have h0 : ((2 * n : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h
    push_cast at h0
    rw [hnx] at h0
    rcases mul_eq_zero.1 h0 with h2 | h2
    · have h2' : ((2 : ℤ) : ZMod p) = 0 := by exact_mod_cast h2
      have h2'' : (p : ℤ) ∣ ((2 : ℕ) : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h2'
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
        (Int.natCast_dvd_natCast.1 h2''))
    · exact hD0 (by rw [hx, h2, mul_zero])
  refine exists_padicInt_sq_eq_of_norm_lt (a := (n : ℤ_[p])) ?_
  have h1 : ‖((n ^ 2 - D : ℤ) : ℤ_[p])‖ < 1 := (PadicInt.norm_int_lt_one_iff_dvd _).2 hdvd
  have h2 : ‖((2 * n : ℤ) : ℤ_[p])‖ = 1 :=
    le_antisymm (PadicInt.norm_le_one _)
      (not_lt.1 fun h => hn2 ((PadicInt.norm_int_lt_one_iff_dvd _).1 h))
  push_cast at h1 h2
  rw [h2, one_pow]
  exact h1

/-- For $D \equiv 1 \pmod 8$, $D$ is a square in $\mathbb{Z}_2$. -/
private theorem exists_padicInt_two_sq_eq {D : ℤ} (h8 : D % 8 = 1) : ∃ z : ℤ_[2], z ^ 2 = D := by
  have hdvd : ((2 : ℕ) : ℤ) ^ 3 ∣ (1 - D) := ⟨(1 - D) / 8, by push_cast; omega⟩
  refine exists_padicInt_sq_eq_of_norm_lt (a := 1) ?_
  rw [mul_one]
  have h1 := (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (k := 1 - D) (n := 3)).2 hdvd
  have h2 : ‖(2 : ℤ_[2])‖ = 2⁻¹ := by
    have := PadicInt.norm_p (p := 2)
    exact_mod_cast this
  rw [h2]
  push_cast at h1
  calc ‖(1 : ℤ_[2]) ^ 2 - D‖ = ‖(1 : ℤ_[2]) - D‖ := by rw [one_pow]
    _ ≤ (2 : ℝ) ^ (-(3 : ℤ)) := h1
    _ < (2⁻¹ : ℝ) ^ 2 := by norm_num

/-- A square root of $D$ in $\mathbb{Z}_p$ gives an integer square root of $D$ modulo $p^k$. -/
private theorem exists_pow_dvd_sq_sub_of_padicInt {p : ℕ} [Fact p.Prime] {D : ℤ} {z : ℤ_[p]}
    (hz : z ^ 2 = D) (k : ℕ) : ∃ b : ℤ, (p : ℤ) ^ k ∣ b ^ 2 - D := by
  set y := PadicInt.toZModPow k z
  have hy : y ^ 2 = (D : ZMod (p ^ k)) := by rw [← map_pow, hz, map_intCast]
  refine ⟨(y.val : ℤ), ?_⟩
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ((y.val : ℤ) ^ 2 - D) (p ^ k)).1 (by
    push_cast
    rw [ZMod.natCast_zmod_val, hy, sub_self])
  exact_mod_cast h

/-- If $b \equiv D \pmod 2$ and $D \equiv 0, 1 \pmod 4$, then $b^2 \equiv D \pmod 4$. -/
private theorem four_dvd_sq_sub {b D : ℤ} (h4 : D % 4 = 0 ∨ D % 4 = 1) (hb : (b - D) % 2 = 0) :
    4 ∣ b ^ 2 - D := by
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' b
  · have hD : (4 : ℤ) ∣ D := ⟨D / 4, by omega⟩
    rw [show (2 * m) ^ 2 - D = 4 * m ^ 2 - D by ring]
    exact dvd_sub (dvd_mul_right _ _) hD
  · have hD : (4 : ℤ) ∣ 1 - D := ⟨(1 - D) / 4, by omega⟩
    rw [show (2 * m + 1) ^ 2 - D = 4 * (m ^ 2 + m) + (1 - D) by ring]
    exact dvd_add (dvd_mul_right _ _) hD

/-- For a prime $p$ and an integer $D$, if `kroneckerSym D p = 1`, then either $p = 2$ and
`kroneckerAtTwo D = 1`, or $p \ne 2$ and the Legendre symbol `legendreSym p D = 1`. -/
private theorem kroneckerSym_eq_one_cases {D : ℤ} {p : ℕ} [Fact p.Prime]
    (hk : kroneckerSym D p = 1) :
    (p = 2 ∧ kroneckerAtTwo D = 1) ∨ (p ≠ 2 ∧ legendreSym p D = 1) := by
  rw [kroneckerSym_prime D p Fact.out] at hk
  rcases eq_or_ne p 2 with rfl | hp2
  · exact Or.inl ⟨rfl, by simpa [kroneckerAtPrime] using hk⟩
  · exact Or.inr ⟨hp2, by simpa [kroneckerAtPrime, hp2, Fact.out] using hk⟩

/-- **A square root of `D` modulo `4p^k` at a prime with Kronecker symbol `1`.** Let
`D ≡ 0, 1 (mod 4)` and let `p` be a prime with `(D/p) = 1`. Then for every `k ≥ 0` there is an
integer `b` with `b² ≡ D (mod 4p^k)`.

For odd `p`, `D` is a nonzero square modulo `p` and Hensel's lemma lifts its square root to
`ℤ_p`; for `p = 2`, `D ≡ 1 (mod 8)` and Hensel's lemma applies in `ℤ_2` to the approximate
root `1`. Reducing modulo `p^k` (or `2^(k + 2)`), and for odd `p` adjusting `b` by `p^k` to
have `b ≡ D (mod 2)`, gives `b`. -/
theorem exists_four_mul_pow_dvd_sq_sub_of_kroneckerSym_eq_one {D : ℤ}
    (h4 : D % 4 = 0 ∨ D % 4 = 1) {p : ℕ} (hp : p.Prime) (hk : kroneckerSym D p = 1) (k : ℕ) :
    ∃ b : ℤ, 4 * (p : ℤ) ^ k ∣ b ^ 2 - D := by
  have := Fact.mk hp
  rcases kroneckerSym_eq_one_cases hk with ⟨rfl, hk2⟩ | ⟨hp2, hkp⟩
  · obtain ⟨z, hz⟩ := exists_padicInt_two_sq_eq (emod_eight_of_kroneckerAtTwo_eq_one h4 hk2)
    obtain ⟨b, hb⟩ := exists_pow_dvd_sq_sub_of_padicInt hz (k + 2)
    refine ⟨b, ?_⟩
    rw [show (4 : ℤ) * ((2 : ℕ) : ℤ) ^ k = ((2 : ℕ) : ℤ) ^ (k + 2) by push_cast; ring]
    exact hb
  · obtain ⟨z, hz⟩ := exists_padicInt_sq_eq_of_legendreSym_eq_one hp2 hkp
    obtain ⟨b₀, hb₀⟩ := exists_pow_dvd_sq_sub_of_padicInt hz k
    have hP : ((p : ℤ) ^ k) % 2 = 1 := by
      have : Odd ((p : ℤ) ^ k) :=
        (show Odd (p : ℤ) by exact_mod_cast hp.odd_of_ne_two hp2).pow
      exact Int.odd_iff.1 this
    obtain ⟨b, hb1, hb2⟩ : ∃ b : ℤ, (p : ℤ) ^ k ∣ b ^ 2 - D ∧ 4 ∣ b ^ 2 - D := by
      by_cases hpar : (b₀ - D) % 2 = 0
      · exact ⟨b₀, hb₀, four_dvd_sq_sub h4 hpar⟩
      · refine ⟨b₀ + (p : ℤ) ^ k, ?_, four_dvd_sq_sub h4 (by omega)⟩
        rw [show (b₀ + (p : ℤ) ^ k) ^ 2 - D = (b₀ ^ 2 - D) + (p : ℤ) ^ k * (2 * b₀ + (p : ℤ) ^ k)
          by ring]
        exact dvd_add hb₀ (dvd_mul_right _ _)
    have hcop : IsCoprime (4 : ℤ) ((p : ℤ) ^ k) := by
      have h2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
      have := Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow 2 k h2p)
      push_cast at this
      exact this
    exact ⟨b, hcop.mul_dvd hb2 hb1⟩

end SquareRoot

/-- A prime with Kronecker symbol $1$ at $D$ does not divide $D$. -/
private theorem not_dvd_of_kroneckerSym_eq_one {D : ℤ} (h4 : D % 4 = 0 ∨ D % 4 = 1) {p : ℕ}
    (hp : p.Prime) (hk : kroneckerSym D p = 1) : ¬ (p : ℤ) ∣ D := by
  have := Fact.mk hp
  rcases kroneckerSym_eq_one_cases hk with ⟨rfl, hk2⟩ | ⟨-, hkp⟩
  · have := emod_eight_of_kroneckerAtTwo_eq_one h4 hk2
    intro h
    push_cast at h
    omega
  · intro h
    have h0 : (D : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h
    rw [(legendreSym.eq_zero_iff p D).2 h0] at hkp
    exact zero_ne_one hkp

/-- A common divisor of $a$, $b$, $c$ divides $a$ and $b^2 - 4ac$. -/
private theorem gcd_gcd_eq_one_of_gcd_discrim {a b c : ℤ} (h : Int.gcd a (discrim a b c) = 1) :
    Int.gcd (Int.gcd a b : ℤ) c = 1 := by
  set g := Int.gcd (Int.gcd a b : ℤ) c
  have hab : (g : ℤ) ∣ (Int.gcd a b : ℤ) := Int.gcd_dvd_left _ _
  have ha : (g : ℤ) ∣ a := hab.trans (Int.gcd_dvd_left _ _)
  have hb : (g : ℤ) ∣ b := hab.trans (Int.gcd_dvd_right _ _)
  have hc : (g : ℤ) ∣ c := Int.gcd_dvd_right _ _
  have hd : (g : ℤ) ∣ discrim a b c := by
    rw [discrim]
    exact dvd_sub (dvd_pow hb two_ne_zero) (dvd_mul_of_dvd_right hc _)
  have := Int.dvd_gcd ha hd
  rw [h] at this
  exact Nat.dvd_one.1 this

/-- **A split prime to the power of the class number is at least $|D|/4$.** Let $D < 0$ with
$D \equiv 0, 1 \pmod 4$, let $h(D)$ be its Gauss class number (`MetaMathlibExt.gaussClassNumber`,
the number of primitive reduced forms of discriminant $D$) and let $p$ be a prime with
$\left(\frac{D}{p}\right) = 1$ (the Kronecker symbol `MetaMathlibExt.kroneckerSym`). Then

$$|D| \le 4\, p^{h(D)}, \qquad \text{that is,} \qquad p^{h(D)} \ge \frac{|D|}{4}.$$

This is a generalization of Oesterlé's inequality §1.4 a), which he states for fundamental
discriminants: if $D < 0$ is the discriminant of $K = \mathbb{Q}(\sqrt D)$, a prime $p$ with
$\left(\frac{D}{p}\right) = 1$ splits in $K$ (`NumberField.primeDecomposition_kroneckerSym_discr`),
and $h(D)$ is the class number of $K$
(`NumberField.natCard_classGroup_integralClosure_eq_gaussClassNumber`). The statement does not need
$D$ to be fundamental.

The proof uses forms instead of ideals. With $b^2 \equiv D \pmod{4p^h}$ (from Hensel's lemma in
$\mathbb{Z}_p$), the primitive forms
$g_n = (p^n, b, (b^2 - D)/4p^n)$ for $1 \le n \le h$ are aligned with $g_1$, so
$[g_1]^n = [g_n]$ (`BinaryQuadraticForm.FormClass.mk_mul_mk`). The class of $g_1$ lies in the
group of classes of positive definite forms, of order $h$
(`BinaryQuadraticForm.FormClass.card_posDefSubgroup`), so $g_h$ is properly equivalent to the
principal form $(1, \varepsilon, (\varepsilon - D)/4)$, $\varepsilon \in \{0, 1\}$. Hence
$p^h = x^2 + \varepsilon xy + \frac{\varepsilon - D}{4} y^2$ for the first column $(x, y)$ of an
element of $\mathrm{SL}_2(\mathbb{Z})$, that is, $4p^h = (2x + \varepsilon y)^2 + |D| y^2$.
If $y = 0$ then $x = \pm 1$ and $p^h = 1$, which is impossible; so $y \ne 0$ and $4p^h \ge |D|$.

Source: Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire
Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §1.4 a), p. 312, with
§§1.1–1.3, pp. 311–312. -/
theorem natAbs_le_four_mul_pow_gaussClassNumber_of_neg_of_emod_four_of_prime_of_kroneckerSym_eq_one
    {D : ℤ} (hD : D < 0) (h4 : D % 4 = 0 ∨ D % 4 = 1) {p : ℕ} (hp : p.Prime)
    (hk : kroneckerSym D p = 1) :
    D.natAbs ≤ 4 * p ^ gaussClassNumber D := by
  have : Fact (¬ IsSquare D) := ⟨fun ⟨r, hr⟩ => by nlinarith [mul_self_nonneg r]⟩
  have : Fact (D % 4 = 0 ∨ D % 4 = 1) := ⟨h4⟩
  set h := gaussClassNumber D with hh
  have hpos : 1 ≤ h := by
    rw [hh, ← card_posDefSubgroup hD]
    have := finite_posDefSubgroup hD
    exact Nat.card_pos
  have hpD : ¬ (p : ℤ) ∣ D := not_dvd_of_kroneckerSym_eq_one h4 hp hk
  obtain ⟨b, N, hbN⟩ : ∃ b N : ℤ, b ^ 2 - D = 4 * (p : ℤ) ^ h * N := by
    obtain ⟨b, N, hN⟩ := exists_four_mul_pow_dvd_sq_sub_of_kroneckerSym_eq_one h4 hp hk h
    exact ⟨b, N, hN⟩
  have hd : ∀ n, n ≤ h → discrim ((p : ℤ) ^ n) b (N * (p : ℤ) ^ (h - n)) = D := by
    intro n hn
    have e : (p : ℤ) ^ n * (p : ℤ) ^ (h - n) = (p : ℤ) ^ h := by
      rw [← pow_add, Nat.add_sub_cancel' hn]
    rw [discrim]
    linear_combination hbN - 4 * N * e
  have hgcd : ∀ n, n ≤ h →
      Int.gcd (Int.gcd ((p : ℤ) ^ n) b : ℤ) (N * (p : ℤ) ^ (h - n)) = 1 := by
    intro n hn
    apply gcd_gcd_eq_one_of_gcd_discrim
    rw [hd n hn]
    exact Int.isCoprime_iff_gcd_eq_one.1
      (((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hp)).2 hpD).pow_left)
  have hpow : ∀ n (hn1 : 1 ≤ n) (hn : n ≤ h),
      mk ((p : ℤ) ^ 1) b (N * (p : ℤ) ^ (h - 1)) (hd 1 hpos) (hgcd 1 hpos) ^ n =
        mk ((p : ℤ) ^ n) b (N * (p : ℤ) ^ (h - n)) (hd n hn) (hgcd n hn) := by
    intro n hn1
    induction n, hn1 using Nat.le_induction with
    | base => intro _; rw [pow_one]
    | succ n hn1 ih =>
      intro hn
      rw [pow_succ, ih (by omega)]
      have hj₁ : N * (p : ℤ) ^ (h - n) = N * (p : ℤ) ^ (h - (n + 1)) * (p : ℤ) ^ 1 := by
        rw [mul_assoc, ← pow_add]
        congr 2
        omega
      have hj₂ : N * (p : ℤ) ^ (h - 1) = N * (p : ℤ) ^ (h - (n + 1)) * (p : ℤ) ^ n := by
        rw [mul_assoc, ← pow_add]
        congr 2
        omega
      rw [mk_mul_mk hj₁ hj₂ (hd := by rw [← pow_add]; exact hd (n + 1) hn)
        (hp := by rw [← pow_add]; exact hgcd (n + 1) hn)]
      exact mk_eq_mk_iff.2 (by rw [← pow_add]; exact ProperlyEquivalent.refl _)
  have hone : mk ((p : ℤ) ^ h) b (N * (p : ℤ) ^ (h - h)) (hd h le_rfl) (hgcd h le_rfl) = 1 := by
    rw [← hpow h hpos le_rfl]
    have hmem : mk ((p : ℤ) ^ 1) b (N * (p : ℤ) ^ (h - 1)) (hd 1 hpos) (hgcd 1 hpos) ∈
        posDefSubgroup D hD :=
      (mk_mem_posDefSubgroup hD).2 (pow_pos (by exact_mod_cast hp.pos) 1)
    have := pow_card_eq_one' (G := posDefSubgroup D hD) (x := ⟨_, hmem⟩)
    rw [card_posDefSubgroup hD] at this
    simpa using congrArg Subtype.val this
  rw [one_def, mk_eq_mk_iff] at hone
  obtain ⟨γ, hγ⟩ := hone.symm
  have h1 := congrArg Prod.fst hγ
  simp only [substitute] at h1
  set x := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  set y := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  have hε : D % 2 = 0 ∨ D % 2 = 1 := by omega
  have he : 4 * ((D % 2 - D) / 4) = D % 2 - D := by omega
  have hεε : (D % 2) ^ 2 = D % 2 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have key : 4 * (p : ℤ) ^ h = (2 * x + D % 2 * y) ^ 2 - D * y ^ 2 := by
    linear_combination 4 * h1 + y ^ 2 * he - y ^ 2 * hεε
  have hp1 : (2 : ℤ) ≤ (p : ℤ) ^ h := by
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    calc (2 : ℤ) ≤ p := this
      _ = (p : ℤ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℤ) ^ h := pow_le_pow_right₀ (by linarith) hpos
  have hy : y ≠ 0 := by
    intro hy0
    have hdet := Matrix.SpecialLinearGroup.det_coe γ
    rw [Matrix.det_fin_two] at hdet
    change x * _ - _ * y = 1 at hdet
    rw [hy0, mul_zero, sub_zero] at hdet
    have hx : x ^ 2 = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with hx | hx <;> rw [hx] <;> norm_num
    rw [hy0] at key
    nlinarith
  have hy2 : 1 ≤ y ^ 2 := by
    have : 0 < y ^ 2 := by positivity
    omega
  have hle : -D ≤ 4 * (p : ℤ) ^ h := by nlinarith [sq_nonneg (2 * x + D % 2 * y)]
  have : ((D.natAbs : ℕ) : ℤ) ≤ ((4 * p ^ h : ℕ) : ℤ) := by
    push_cast
    rw [abs_of_neg hD]
    exact hle
  exact_mod_cast this

/-- **A split prime to the power of the class number is at least $|D|/4$ (Oesterlé).** Let
$D < 0$ be a fundamental discriminant
(`ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant`), let $h(D)$ be its
Gauss class number (`MetaMathlibExt.gaussClassNumber`) and let $p$ be a prime with
$\left(\frac{D}{p}\right) = 1$ (the Kronecker symbol `MetaMathlibExt.kroneckerSym`). Then

$$p^{h(D)} \ge \frac{|D|}{4}.$$

It follows from
`natAbs_le_four_mul_pow_gaussClassNumber_of_neg_of_emod_four_of_prime_of_kroneckerSym_eq_one`,
since a negative fundamental discriminant is congruent to $0$ or $1$ modulo $4$.

Source: Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire
Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §1.4 a), p. 312, with
§§1.1–1.3, pp. 311–312. -/
theorem natAbs_div_four_le_pow_gaussClassNumber_of_isFundamentalImaginaryQuadraticDiscriminant
    {D : ℤ} (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant D)
    {p : ℕ} (hp : p.Prime) (hk : kroneckerSym D p = 1) :
    (D.natAbs : ℝ) / 4 ≤ (p : ℝ) ^ gaussClassNumber D := by
  obtain ⟨hneg, h4⟩ :=
    ImaginaryQuadraticDiscriminant.isFundamentalImaginaryQuadraticDiscriminant_isImaginary hD
  have h : (D.natAbs : ℝ) ≤ 4 * (p : ℝ) ^ gaussClassNumber D := by
    exact_mod_cast
      natAbs_le_four_mul_pow_gaussClassNumber_of_neg_of_emod_four_of_prime_of_kroneckerSym_eq_one
        hneg h4 hp hk
  linarith

end MetaMathlibExt
