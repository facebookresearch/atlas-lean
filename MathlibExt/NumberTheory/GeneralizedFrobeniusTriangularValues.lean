/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedFrobeniusTriangular
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.GeneralizedFrobeniusTriangularIsGenFrobeniusNumberConsMulOfGcd

/-! # Generalized Frobenius numbers and consecutive differences for triangular triples

For `n ≥ 1` and `s : ℕ` satisfying `triangularFrobeniusBound n s < n`, writing `s = k * (k + 1) + i`
with `0 ≤ i ≤ 2 * k + 1` according to whether `s < r^2 + r` (where `r = Nat.sqrt s`) yields the
exact closed-form formula for the generalized Frobenius number of `(t_n, t_{n+1}, t_{n+2})` at `s`
by combining the reduced-triple theorem (`isGenFrobeniusNumber_triangular_reduced`) with the
Beck–Kifer common-factor reduction (`isGenFrobeniusNumber_cons_mul_of_gcd`). Comparing
consecutive levels `s` and `s + 1` then establishes Komatsu's conjecture
(`isGenFrobeniusNumber_triangularTriple_succ_sub`).
-/

@[expose] public section

namespace MetaMathlibExt

private theorem coprime_two_mul_add_one_add_three (p : ℕ) :
    Nat.Coprime (2 * p + 1) (2 * p + 3) := by
  let g := Nat.gcd (2 * p + 1) (2 * p + 3)
  have h1 : g ∣ 2 * p + 1 := Nat.gcd_dvd_left ..
  have h2 : g ∣ 2 * p + 3 := Nat.gcd_dvd_right ..
  have hd2 : g ∣ 2 := by simpa using Nat.dvd_sub h2 h1
  have hpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd2
  change g = 1
  by_contra h
  have htwo : g = 2 := by omega
  rw [htwo] at h1
  omega

private theorem coprime_succ_self (p : ℕ) : Nat.Coprime (p + 1) (p + 2) := by
  change Nat.gcd (p + 1) (p + 2) = 1
  apply Nat.dvd_one.mp
  simpa using Nat.dvd_sub (Nat.gcd_dvd_right (p + 1) (p + 2)) (Nat.gcd_dvd_left (p + 1) (p + 2))

private theorem restoreTriangularRow (n s x y : ℕ) (hn : 1 ≤ n) :
    let t : ℕ → ℕ := fun j => j * (j + 1) / 2
    let d := Nat.gcd (t (n + 1)) (t (n + 2))
    let a := t (n + 1) / d
    let b := t (n + 2) / d
    IsGenFrobeniusNumber ![t n, a, b] s
        (((x : ℤ) + 1) * a * b - b - a + (y : ℤ) * t n) →
      ∃ g : ℤ, IsGenFrobeniusNumber (triangularTriple n) s g ∧
        4 * (g + 1) = (n + 1) * (n + 2) *
          (if Even n then (2 * (x : ℤ) + y + 3) * n + 6 * x
           else ((x : ℤ) + 2 * y + 3) * n + (3 * x - 3)) := by
  intro t d a b h
  let g' : ℤ := ((x : ℤ) + 1) * a * b - b - a + (y : ℤ) * t n
  have h₁ : d * a = t (n + 1) := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have h₂ : d * b = t (n + 2) := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have ht : 0 < t n := Nat.div_pos (by
    have := Nat.le_mul_of_pos_left (n + 1) hn
    omega) (by decide)
  have data : (0 < d ∧ 0 < a ∧ 0 < b ∧ a.Coprime b ∧ (t n).Coprime d) ∧
      4 * ((d : ℤ) * g' + (t n : ℤ) * ((d : ℤ) - 1) + 1) = (n + 1) * (n + 2) *
        (if Even n then (2 * (x : ℤ) + y + 3) * n + 6 * x
         else ((x : ℤ) + 2 * y + 3) * n + (3 * x - 3)) := by
    dsimp only [g', a, b, d, t]
    rcases Nat.even_or_odd n with ⟨p, hp⟩ | ⟨p, hp⟩
    · have hn' : n = 2 * p := by omega
      have hp1 : 1 ≤ p := by omega
      have ht₀ : 2 * p * (2 * p + 1) = 2 * ((2 * p + 1) * p) := by ring
      have ht₁ : (2 * p + 1) * (2 * p + 1 + 1) = 2 * ((2 * p + 1) * (p + 1)) := by ring
      have ht₂ : (2 * p + 2) * (2 * p + 2 + 1) = 2 * ((2 * p + 3) * (p + 1)) := by ring
      have hc : 2 * p * (2 * p + 1) / 2 = (2 * p + 1) * p := by omega
      have hc₁ : (2 * p + 1) * (2 * p + 1 + 1) / 2 = (2 * p + 1) * (p + 1) := by omega
      have hc₂ : (2 * p + 2) * (2 * p + 2 + 1) / 2 = (2 * p + 3) * (p + 1) := by omega
      have hab : Nat.Coprime (2 * p + 1) (2 * p + 3) := coprime_two_mul_add_one_add_three p
      have hd : Nat.gcd ((2 * p + 1) * (p + 1)) ((2 * p + 3) * (p + 1)) = p + 1 := by
        rw [Nat.gcd_mul_right, hab.gcd_eq_one, one_mul]
      have ha : (2 * p + 1) * (p + 1) / (p + 1) = 2 * p + 1 :=
        Nat.mul_div_cancel _ (by omega)
      have hb : (2 * p + 3) * (p + 1) / (p + 1) = 2 * p + 3 :=
        Nat.mul_div_cancel _ (by omega)
      rw [hn', hc, hc₁, hc₂, hd, ha, hb, ite_eq_left (even_two_mul p)]
      have hcop : p.Coprime (p + 1) := by simp
      have hcop' : (2 * p + 1).Coprime (p + 1) := by
        rw [show 2 * p + 1 = p + 1 * (p + 1) by omega, Nat.coprime_add_mul_right_left]
        exact hcop
      refine ⟨⟨by omega, by omega, by omega, hab, hcop'.mul_left hcop⟩, ?_⟩
      push_cast
      ring
    · have hn' : n = 2 * p + 1 := by omega
      have ht₀ : (2 * p + 1) * (2 * p + 1 + 1) = 2 * ((p + 1) * (2 * p + 1)) := by ring
      have ht₁ : (2 * p + 1 + 1) * (2 * p + 1 + 1 + 1) = 2 * ((p + 1) * (2 * p + 3)) := by ring
      have ht₂ : (2 * p + 1 + 2) * (2 * p + 1 + 2 + 1) = 2 * ((p + 2) * (2 * p + 3)) := by ring
      have hc : (2 * p + 1) * (2 * p + 1 + 1) / 2 = (p + 1) * (2 * p + 1) := by omega
      have hc₁ : (2 * p + 1 + 1) * (2 * p + 1 + 1 + 1) / 2 = (p + 1) * (2 * p + 3) := by omega
      have hc₂ : (2 * p + 1 + 2) * (2 * p + 1 + 2 + 1) / 2 = (p + 2) * (2 * p + 3) := by omega
      have hab : Nat.Coprime (p + 1) (p + 2) := coprime_succ_self p
      have hcop : Nat.Coprime (2 * p + 1) (2 * p + 3) := coprime_two_mul_add_one_add_three p
      have hd : Nat.gcd ((p + 1) * (2 * p + 3)) ((p + 2) * (2 * p + 3)) = 2 * p + 3 := by
        rw [Nat.gcd_mul_right, hab.gcd_eq_one, one_mul]
      have ha : (p + 1) * (2 * p + 3) / (2 * p + 3) = p + 1 :=
        Nat.mul_div_cancel _ (by omega)
      have hb : (p + 2) * (2 * p + 3) / (2 * p + 3) = p + 2 :=
        Nat.mul_div_cancel _ (by omega)
      have hne : ¬ Even (2 * p + 1) := by rintro ⟨m, hm⟩; omega
      rw [hn', hc, hc₁, hc₂, hd, ha, hb, ite_eq_right hne]
      have hcop' : (p + 1).Coprime (2 * p + 3) := by
        rw [show 2 * p + 3 = 1 + 2 * (p + 1) by omega, Nat.coprime_add_mul_right_right]
        simp
      refine ⟨⟨by omega, by omega, by omega, hab, hcop'.mul_left hcop⟩, ?_⟩
      push_cast
      ring
  obtain ⟨⟨hd, ha, hb, hab, hcop⟩, hL⟩ := data
  have hpair : Finset.univ.gcd (![a, b] : Fin 2 → ℕ) = 1 := by
    rw [Fin.univ_succ, Finset.gcd_cons, Finset.map_eq_image, Finset.gcd_image]
    have hu : (Finset.univ : Finset (Fin 1)) = {0} := by decide
    simpa [hu, gcd_eq_nat_gcd] using hab.gcd_eq_one
  have htriple : Finset.univ.gcd (Fin.cons (t n) (fun j => d * (![a, b] : Fin 2 → ℕ) j)) = 1 := by
    rw [Fin.univ_succ, Finset.gcd_cons, Finset.map_eq_image, Finset.gcd_image]
    change Nat.gcd (t n) (Finset.univ.gcd (fun j => d * (![a, b] : Fin 2 → ℕ) j)) = 1
    rw [Finset.gcd_mul_left, hpair, mul_one]
    simpa using hcop.gcd_eq_one
  have heq : Fin.cons (t n) (fun j => d * (![a, b] : Fin 2 → ℕ) j) = triangularTriple n :=
    funext (Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_two.mpr ⟨h₁, h₂⟩⟩)
  refine ⟨(d : ℤ) * g' + (t n : ℤ) * ((d : ℤ) - 1), ?_, hL⟩
  rw [← heq]
  exact isGenFrobeniusNumber_cons_mul_of_gcd 1 (t n) d ![a, b] ht
    (Fin.forall_fin_two.mpr ⟨ha, hb⟩) hd hpair htriple s g' h

/-- **Generalized Frobenius number formula for consecutive triangular numbers.**
For natural numbers `n` and `s` exceeding the threshold `triangularFrobeniusBound n s`, let
`r = Nat.sqrt s`, `δ = 1` if `r^2 + r ≤ s` and `0` otherwise, `q = 2r + 2 + δ`, and
`c = s - r^2 - δr`. Then `g(t_n, t_{n+1}, t_{n+2}; s)` exists and satisfies
`4(g + 1) = (n + 1)(n + 2)(q n + 6 c)` for even `n` and
`4(g + 1) = (n + 1)(n + 2)(q n + 6 c - 3 δ)` for odd `n`.

Source: Kittipong Subwattanachai, *Formulas for the Generalized Frobenius Number of Triangular
Numbers*, INTEGERS 26 (2026), Article A63, Theorem 1 (`integers-2026-A63-thm-1`). -/
public theorem isGenFrobeniusNumber_triangularTriple (n s : ℕ)
    (hn : triangularFrobeniusBound n s < n) :
    let r : ℤ := Nat.sqrt s
    let δ : ℤ := if r * r + r ≤ s then 1 else 0
    let q : ℤ := 2 * r + 2 + δ
    let c : ℤ := s - r * r - δ * r
    ∃ g : ℤ, IsGenFrobeniusNumber (triangularTriple n) s g ∧
      4 * (g + 1) = (n + 1) * (n + 2) * (q * n + 6 * c - if Even n then 0 else 3 * δ) := by
  have hn₀ : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have hroot : 1 ≤ Nat.sqrt (s + 1) := Nat.le_sqrt.mpr (by omega)
      have h0 : Even (0 : ℕ) := ⟨0, rfl⟩
      simp only [triangularFrobeniusBound, ite_eq_left h0, Nat.cast_zero] at hn
      omega
    · exact hpos
  let r0 : ℕ := Nat.sqrt s
  have hr_le : r0 * r0 ≤ s := Nat.sqrt_le s
  have hr_lt : s < (r0 + 1) * (r0 + 1) := Nat.lt_succ_sqrt s
  have hexp : (r0 + 1) * (r0 + 1) = r0 * r0 + 2 * r0 + 1 := by ring
  have hr_lt' : s < r0 * r0 + 2 * r0 + 1 := by rw [← hexp]; exact hr_lt
  by_cases hδ : r0 * r0 + r0 ≤ s
  · let i := s - (r0 * r0 + r0)
    have hik : i ≤ r0 := by omega
    have hi : i ≤ 2 * r0 + 1 := by omega
    have hs : r0 * (r0 + 1) + i = s := by
      have hmul : r0 * (r0 + 1) = r0 * r0 + r0 := by ring
      rw [hmul]
      omega
    have hn' : triangularFrobeniusBound n (r0 * (r0 + 1) + i) < n := by rwa [hs]
    have hred := (isGenFrobeniusNumber_triangular_reduced n r0 i hi hn').2
    rw [hs] at hred
    obtain ⟨g, hg, hform⟩ := restoreTriangularRow n s
      (triangularFrobeniusX n r0 i) (triangularFrobeniusY n r0 i) hn₀ hred
    refine ⟨g, hg, ?_⟩
    have hδz : (Nat.sqrt s : ℤ) * Nat.sqrt s + Nat.sqrt s ≤ s := by
      change (r0 : ℤ) * r0 + r0 ≤ s
      exact_mod_cast hδ
    rw [ite_eq_left hδz]
    let B := r0 * r0 + r0
    have hsz : (s : ℤ) = (B : ℤ) + i := by
      dsimp [B]
      exact_mod_cast (by omega : s = r0 * r0 + r0 + i)
    have hBz : (Nat.sqrt s : ℤ) * Nat.sqrt s + Nat.sqrt s = B := by
      change (r0 : ℤ) * r0 + r0 = B
      dsimp [B]
      push_cast
    by_cases he : Even n
    · have hx : triangularFrobeniusX n r0 i = i := by
        simp only [triangularFrobeniusX, ite_eq_left he, ite_eq_left hik]
      have hy : triangularFrobeniusY n r0 i = 2 * (r0 - i) := by
        simp only [triangularFrobeniusY, ite_eq_left he, ite_eq_left hik]
      rw [ite_eq_left he, hx, hy] at hform
      rw [ite_eq_left he]
      have h1 : 2 * (i : ℤ) + ((2 * (r0 - i) : ℕ) : ℤ) + 3 =
          2 * (Nat.sqrt s : ℤ) + 2 + 1 := by
        change 2 * (i : ℤ) + ((2 * (r0 - i) : ℕ) : ℤ) + 3 = 2 * (r0 : ℤ) + 2 + 1
        omega
      have h2 : (6 : ℤ) * i =
          6 * ((s : ℤ) - (Nat.sqrt s : ℤ) * Nat.sqrt s - 1 * Nat.sqrt s) := by
        rw [show (s : ℤ) - (Nat.sqrt s : ℤ) * Nat.sqrt s - 1 * Nat.sqrt s =
          (s : ℤ) - ((Nat.sqrt s : ℤ) * Nat.sqrt s + Nat.sqrt s) by ring, hBz, hsz]
        ring
      rw [hform, h1, h2]
      ring
    · have hx : triangularFrobeniusX n r0 i = 2 * i := by
        simp only [triangularFrobeniusX, ite_eq_right he, ite_eq_left hik]
      have hy : triangularFrobeniusY n r0 i = r0 - i := by
        simp only [triangularFrobeniusY, ite_eq_right he, ite_eq_left hik]
      rw [ite_eq_right he, hx, hy] at hform
      rw [ite_eq_right he]
      have h1 : ((2 * i : ℕ) : ℤ) + 2 * ((r0 - i : ℕ) : ℤ) + 3 =
          2 * (Nat.sqrt s : ℤ) + 2 + 1 := by
        change ((2 * i : ℕ) : ℤ) + 2 * ((r0 - i : ℕ) : ℤ) + 3 = 2 * (r0 : ℤ) + 2 + 1
        omega
      have h2 : 3 * ((2 * i : ℕ) : ℤ) - 3 =
          6 * ((s : ℤ) - (Nat.sqrt s : ℤ) * Nat.sqrt s - 1 * Nat.sqrt s) - 3 * 1 := by
        rw [show (s : ℤ) - (Nat.sqrt s : ℤ) * Nat.sqrt s - 1 * Nat.sqrt s =
          (s : ℤ) - ((Nat.sqrt s : ℤ) * Nat.sqrt s + Nat.sqrt s) by ring, hBz, hsz]
        push_cast
        ring
      rw [hform, h1, h2]
      ring
  · have hr0_ne : r0 ≠ 0 := by intro h; rw [h] at hδ; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hr0_ne
    have hk' : r0 = k + 1 := hk
    let i := s - k * (k + 1)
    have hr0sq : r0 * r0 = k * (k + 1) + (k + 1) := by rw [hk']; ring
    have hr_le' : k * (k + 1) + (k + 1) ≤ s := by rw [← hr0sq]; exact hr_le
    have h_lt' : s < k * (k + 1) + (k + 1) + (k + 1) := by
      rw [← hr0sq, ← hk']
      omega
    have h_not_ik : ¬ i ≤ k := by omega
    have hi : i ≤ 2 * k + 1 := by omega
    have hs : k * (k + 1) + i = s := by omega
    have hn' : triangularFrobeniusBound n (k * (k + 1) + i) < n := by rwa [hs]
    have hred := (isGenFrobeniusNumber_triangular_reduced n k i hi hn').2
    rw [hs] at hred
    obtain ⟨g, hg, hform⟩ := restoreTriangularRow n s
      (triangularFrobeniusX n k i) (triangularFrobeniusY n k i) hn₀ hred
    refine ⟨g, hg, ?_⟩
    have hδz : ¬ ((Nat.sqrt s : ℤ) * Nat.sqrt s + Nat.sqrt s ≤ s) := by
      change ¬ ((r0 : ℤ) * r0 + r0 ≤ s)
      intro h
      apply hδ
      exact_mod_cast h
    rw [ite_eq_right hδz]
    let B := k * (k + 1)
    have hsz : (s : ℤ) = (B : ℤ) + i := by dsimp [B]; exact_mod_cast hs.symm
    have hBz : (Nat.sqrt s : ℤ) * Nat.sqrt s = (B : ℤ) + k + 1 := by
      change (r0 : ℤ) * r0 = (B : ℤ) + k + 1
      dsimp [B]
      rw [hk']
      push_cast
      ring
    by_cases he : Even n
    · have hx : triangularFrobeniusX n k i = i - k - 1 := by
        simp only [triangularFrobeniusX, ite_eq_left he, ite_eq_right h_not_ik]
      have hy : triangularFrobeniusY n k i = 4 * k + 3 - 2 * i := by
        simp only [triangularFrobeniusY, ite_eq_left he, ite_eq_right h_not_ik]
      rw [ite_eq_left he, hx, hy] at hform
      rw [ite_eq_left he]
      have h1 : 2 * ((i - k - 1 : ℕ) : ℤ) + ((4 * k + 3 - 2 * i : ℕ) : ℤ) + 3 =
          2 * (Nat.sqrt s : ℤ) + 2 + 0 := by
        change 2 * ((i - k - 1 : ℕ) : ℤ) + ((4 * k + 3 - 2 * i : ℕ) : ℤ) + 3 =
          2 * (r0 : ℤ) + 2 + 0
        omega
      have hi_sub : ((i - k - 1 : ℕ) : ℤ) = (i : ℤ) - k - 1 := by omega
      have h2 : 6 * ((i - k - 1 : ℕ) : ℤ) =
          6 * ((s : ℤ) - (Nat.sqrt s : ℤ) * Nat.sqrt s - 0 * Nat.sqrt s) := by
        rw [hi_sub, show (s : ℤ) - (Nat.sqrt s : ℤ) * Nat.sqrt s - 0 * Nat.sqrt s =
          (s : ℤ) - (Nat.sqrt s : ℤ) * Nat.sqrt s by ring, hBz, hsz]
        ring
      rw [hform, h1, h2]
      ring
    · have hx : triangularFrobeniusX n k i = 2 * (i - k) - 1 := by
        simp only [triangularFrobeniusX, ite_eq_right he, ite_eq_right h_not_ik]
      have hy : triangularFrobeniusY n k i = 2 * k + 1 - i := by
        simp only [triangularFrobeniusY, ite_eq_right he, ite_eq_right h_not_ik]
      rw [ite_eq_right he, hx, hy] at hform
      rw [ite_eq_right he]
      have h1 : ((2 * (i - k) - 1 : ℕ) : ℤ) + 2 * ((2 * k + 1 - i : ℕ) : ℤ) + 3 =
          2 * (Nat.sqrt s : ℤ) + 2 + 0 := by
        change ((2 * (i - k) - 1 : ℕ) : ℤ) + 2 * ((2 * k + 1 - i : ℕ) : ℤ) + 3 =
          2 * (r0 : ℤ) + 2 + 0
        omega
      have hi_sub : ((2 * (i - k) - 1 : ℕ) : ℤ) = 2 * (i : ℤ) - 2 * k - 1 := by omega
      have h2 : 3 * ((2 * (i - k) - 1 : ℕ) : ℤ) - 3 =
          6 * ((s : ℤ) - (Nat.sqrt s : ℤ) * Nat.sqrt s - 0 * Nat.sqrt s) - 3 * 0 := by
        rw [hi_sub, show (s : ℤ) - (Nat.sqrt s : ℤ) * Nat.sqrt s - 0 * Nat.sqrt s =
          (s : ℤ) - (Nat.sqrt s : ℤ) * Nat.sqrt s by ring, hBz, hsz]
        ring
      rw [hform, h1, h2]
      ring

private theorem eq_of_sq_eq_sq {a b : ℕ} (h : a * a = b * b) : a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have h1 : (a + 1) * (a + 1) ≤ b * b := Nat.mul_le_mul hlt hlt
    have h2 : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by ring
    omega
  · rfl
  · have h1 : (b + 1) * (b + 1) ≤ a * a := Nat.mul_le_mul hgt hgt
    have h2 : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by ring
    omega

private theorem eq_of_mul_succ_eq_mul_succ {a b : ℕ} (h : a * (a + 1) = b * b + b) :
    a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have h1 : (a + 1) * (a + 2) ≤ b * (b + 1) := Nat.mul_le_mul hlt (by omega)
    have h2 : (a + 1) * (a + 2) = a * (a + 1) + 2 * a + 2 := by ring
    have h3 : b * (b + 1) = b * b + b := by ring
    omega
  · rfl
  · have h1 : (b + 1) * (b + 2) ≤ a * (a + 1) := Nat.mul_le_mul hgt (by omega)
    have h2 : (b + 1) * (b + 2) = b * b + b + 2 * b + 2 := by ring
    omega

private theorem ne_sq_and_mul_succ_of_between_sq_and_mul_succ {m r : ℕ}
    (h1 : r * r < m) (h2 : m < r * r + r) (k : ℕ) :
    m ≠ k * k ∧ m ≠ k * (k + 1) := by
  rcases lt_trichotomy k r with hlt | rfl | hgt
  · have hk1 : k * k ≤ r * r := Nat.mul_le_mul hlt.le hlt.le
    have hk2 : k * (k + 1) ≤ r * r := Nat.mul_le_mul hlt.le hlt
    omega
  · have hk2 : k * (k + 1) = k * k + k := by ring
    omega
  · have hk1 : (r + 1) * (r + 1) ≤ k * k := Nat.mul_le_mul hgt hgt
    have hk2 : (r + 1) * (r + 1) ≤ k * (k + 1) := Nat.mul_le_mul hgt (by omega)
    have hexp : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by ring
    omega

private theorem ne_sq_and_mul_succ_of_between_mul_succ_and_sq {m r : ℕ}
    (h1 : r * r + r < m) (h2 : m < (r + 1) * (r + 1)) (k : ℕ) :
    m ≠ k * k ∧ m ≠ k * (k + 1) := by
  rcases le_or_gt k r with hle | hgt
  · have hk1 : k * k ≤ r * r := Nat.mul_le_mul hle hle
    have hk2 : k * (k + 1) ≤ r * (r + 1) := Nat.mul_le_mul hle (by omega)
    have hexp : r * (r + 1) = r * r + r := by ring
    omega
  · have hk1 : (r + 1) * (r + 1) ≤ k * k := Nat.mul_le_mul hgt hgt
    have hk2 : (r + 1) * (r + 1) ≤ k * (k + 1) := Nat.mul_le_mul hgt (by omega)
    omega

private theorem mul_succ_ne_sq {r k : ℕ} (hr : 1 ≤ r) : r * r + r ≠ k * k := by
  intro h
  rcases le_or_gt k r with hle | hgt
  · have hk : k * k ≤ r * r := Nat.mul_le_mul hle hle
    omega
  · have hk : (r + 1) * (r + 1) ≤ k * k := Nat.mul_le_mul hgt hgt
    have hexp : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by ring
    omega

private theorem sq_ne_mul_succ {r k : ℕ} : (r + 1) * (r + 1) ≠ k * (k + 1) := by
  intro h
  rcases le_or_gt k r with hle | hgt
  · have hk : k * (k + 1) ≤ r * (r + 1) := Nat.mul_le_mul hle (by omega)
    have hexp1 : r * (r + 1) = r * r + r := by ring
    have hexp2 : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by ring
    omega
  · have hk : (r + 1) * (r + 2) ≤ k * (k + 1) := Nat.mul_le_mul hgt (by omega)
    have hexp1 : (r + 1) * (r + 2) = r * r + 3 * r + 2 := by ring
    have hexp2 : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by ring
    omega

/-- **Komatsu's conjecture for consecutive generalized Frobenius numbers of triangular triples.**
Under the bound `triangularFrobeniusBound n (s + 1) < n`, if `g` and `g'` are the generalized
Frobenius numbers of `(t_n, t_{n+1}, t_{n+2})` at `s` and `s + 1` and `P = (n + 1)(n + 2)`, then:
(i) `4(g' - g) = 6P` when `s + 1` is neither `k^2` nor `k(k + 1)` for `k ≥ 1`;
(ii) `4(g' - g) = (n - 6k + 6)P` for even `n` when `s + 1 = k^2` or `s + 1 = k(k + 1)`;
(iii) for odd `n`, `4(g' - g) = (n - 6k + 9)P` when `s + 1 = k^2` and
`4(g' - g) = (n - 6k + 3)P` when `s + 1 = k(k + 1)`.

Source: Kittipong Subwattanachai, *Formulas for the Generalized Frobenius Number of Triangular
Numbers*, INTEGERS 26 (2026), Article A63, Theorem 2 (`integers-2026-A63-thm-2`). -/
public theorem isGenFrobeniusNumber_triangularTriple_succ_sub (n s : ℕ)
    (hn : triangularFrobeniusBound n (s + 1) < n) (g g' : ℤ)
    (hg : IsGenFrobeniusNumber (triangularTriple n) s g)
    (hg' : IsGenFrobeniusNumber (triangularTriple n) (s + 1) g') :
    ((∀ k : ℕ, 1 ≤ k → s + 1 ≠ k * k ∧ s + 1 ≠ k * (k + 1)) →
        4 * (g' - g) = 6 * ((n + 1) * (n + 2))) ∧
      (Even n → ∀ k : ℕ, 1 ≤ k → (s + 1 = k * k ∨ s + 1 = k * (k + 1)) →
        4 * (g' - g) = ((n : ℤ) - 6 * k + 6) * ((n + 1) * (n + 2))) ∧
      (¬ Even n → ∀ k : ℕ, 1 ≤ k →
        (s + 1 = k * k → 4 * (g' - g) = ((n : ℤ) - 6 * k + 9) * ((n + 1) * (n + 2))) ∧
        (s + 1 = k * (k + 1) → 4 * (g' - g) = ((n : ℤ) - 6 * k + 3) * ((n + 1) * (n + 2)))) := by
  have hn0 : triangularFrobeniusBound n s < n := by
    refine lt_of_le_of_lt ?_ hn
    by_cases he : Even n
    · simp only [triangularFrobeniusBound, ite_eq_left he]
      have hsq : Nat.sqrt (s + 1) ≤ Nat.sqrt (s + 1 + 1) := Nat.sqrt_le_sqrt (by omega)
      omega
    · simp only [triangularFrobeniusBound, ite_eq_right he]
      have hsq : Nat.sqrt (4 * s + 5) ≤ Nat.sqrt (4 * (s + 1) + 5) :=
        Nat.sqrt_le_sqrt (by omega)
      have hdiv : (Nat.sqrt (4 * s + 5) - 1) / 2 ≤ (Nat.sqrt (4 * (s + 1) + 5) - 1) / 2 :=
        Nat.div_le_div_right (Nat.sub_le_sub_right hsq 1)
      omega
  obtain ⟨g0, hg0, hform0⟩ := isGenFrobeniusNumber_triangularTriple n s hn0
  obtain ⟨g1, hg1, hform1⟩ := isGenFrobeniusNumber_triangularTriple n (s + 1) hn
  rw [← hg.unique hg0] at hform0
  rw [← hg'.unique hg1] at hform1
  let r := Nat.sqrt s
  have hr_le : r * r ≤ s := Nat.sqrt_le s
  have hr_lt : s < (r + 1) * (r + 1) := Nat.lt_succ_sqrt s
  have hexp : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by ring
  rcases lt_trichotomy (s + 1) (r * r + r) with hlt | heq | hgt
  · have hr1 : Nat.sqrt (s + 1) = r :=
      (Nat.eq_sqrt.mpr ⟨by omega, by rw [hexp]; omega⟩).symm
    have hδ0 : ¬ ((Nat.sqrt s : ℤ) * Nat.sqrt s + Nat.sqrt s ≤ s) := by
      change ¬ ((r : ℤ) * r + r ≤ s)
      intro h
      have : r * r + r ≤ s := by exact_mod_cast h
      omega
    have hδ1 : ¬ ((Nat.sqrt (s + 1) : ℤ) * Nat.sqrt (s + 1) + Nat.sqrt (s + 1) ≤ (s + 1 : ℕ)) := by
      rw [hr1]
      intro h
      have : r * r + r ≤ s + 1 := by exact_mod_cast h
      omega
    rw [ite_eq_right hδ0] at hform0
    rw [ite_eq_right hδ1, hr1] at hform1
    have hdiff : 4 * (g' - g) = 6 * ((n + 1) * (n + 2)) := by
      simp only [mul_zero, ite_self] at hform0 hform1
      calc
        4 * (g' - g) = 4 * (g' + 1) - 4 * (g + 1) := by ring
        _ = 6 * ((n + 1) * (n + 2)) := by
          rw [hform1, hform0]
          push_cast
          dsimp only [r]
          ring
    have hne := ne_sq_and_mul_succ_of_between_sq_and_mul_succ (by omega : r * r < s + 1) hlt
    refine ⟨fun _ => hdiff, fun _ k _ hk => ?_, fun _ k _ => ⟨fun hk => ?_, fun hk => ?_⟩⟩
    · rcases hk with hk | hk
      · exact absurd hk (hne k).1
      · exact absurd hk (hne k).2
    · exact absurd hk (hne k).1
    · exact absurd hk (hne k).2
  · have hr_pos : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · rw [h] at heq; omega
      · exact h
    have hr1 : Nat.sqrt (s + 1) = r :=
      (Nat.eq_sqrt.mpr ⟨by omega, by rw [hexp]; omega⟩).symm
    have hδ0 : ¬ ((Nat.sqrt s : ℤ) * Nat.sqrt s + Nat.sqrt s ≤ s) := by
      change ¬ ((r : ℤ) * r + r ≤ s)
      intro h
      have : r * r + r ≤ s := by exact_mod_cast h
      omega
    have hδ1 : (Nat.sqrt (s + 1) : ℤ) * Nat.sqrt (s + 1) + Nat.sqrt (s + 1) ≤ (s + 1 : ℕ) := by
      rw [hr1]
      exact_mod_cast (by omega : r * r + r ≤ s + 1)
    have hsz : (s : ℤ) = (r : ℤ) * r + r - 1 := by
      have h' : (s : ℤ) + 1 = (r : ℤ) * r + r := by exact_mod_cast heq
      omega
    rw [ite_eq_right hδ0] at hform0
    rw [ite_eq_left hδ1, hr1] at hform1
    refine ⟨fun h => ?_, fun he k _ hk => ?_, fun he k _ => ⟨fun hk => ?_, fun hk => ?_⟩⟩
    · exfalso
      exact (h r hr_pos).2 (by rw [heq]; ring)
    · rcases hk with hk | hk
      · exact absurd (heq.symm.trans hk) (mul_succ_ne_sq hr_pos)
      · have hk_eq : k = r := eq_of_mul_succ_eq_mul_succ (hk.symm.trans heq)
        rw [ite_eq_left he] at hform0 hform1
        rw [hk_eq]
        calc
          4 * (g' - g) = 4 * (g' + 1) - 4 * (g + 1) := by ring
          _ = ((n : ℤ) - 6 * r + 6) * ((n + 1) * (n + 2)) := by
            rw [hform1, hform0]; push_cast; rw [hsz]; dsimp only [r]; ring
    · exact absurd (heq.symm.trans hk) (mul_succ_ne_sq hr_pos)
    · have hk_eq : k = r := eq_of_mul_succ_eq_mul_succ (hk.symm.trans heq)
      rw [ite_eq_right he] at hform0 hform1
      rw [hk_eq]
      calc
        4 * (g' - g) = 4 * (g' + 1) - 4 * (g + 1) := by ring
        _ = ((n : ℤ) - 6 * r + 3) * ((n + 1) * (n + 2)) := by
          rw [hform1, hform0]; push_cast; rw [hsz]; dsimp only [r]; ring
  · have hδ0 : (Nat.sqrt s : ℤ) * Nat.sqrt s + Nat.sqrt s ≤ s := by
      change (r : ℤ) * r + r ≤ s
      exact_mod_cast (by omega : r * r + r ≤ s)
    have hle' : s + 1 ≤ (r + 1) * (r + 1) := Nat.succ_le_of_lt hr_lt
    rcases lt_or_eq_of_le hle' with hlt' | heq'
    · have hr1 : Nat.sqrt (s + 1) = r := (Nat.eq_sqrt.mpr ⟨by omega, hlt'⟩).symm
      have hδ1 : (Nat.sqrt (s + 1) : ℤ) * Nat.sqrt (s + 1) + Nat.sqrt (s + 1) ≤ (s + 1 : ℕ) := by
        rw [hr1]
        exact_mod_cast (by omega : r * r + r ≤ s + 1)
      rw [ite_eq_left hδ0] at hform0
      rw [ite_eq_left hδ1, hr1] at hform1
      have hdiff : 4 * (g' - g) = 6 * ((n + 1) * (n + 2)) := by
        calc
          4 * (g' - g) = 4 * (g' + 1) - 4 * (g + 1) := by ring
          _ = 6 * ((n + 1) * (n + 2)) := by
            rw [hform1, hform0]; push_cast; dsimp only [r]; ring
      have hne := ne_sq_and_mul_succ_of_between_mul_succ_and_sq hgt hlt'
      refine ⟨fun _ => hdiff, fun _ k _ hk => ?_, fun _ k _ => ⟨fun hk => ?_, fun hk => ?_⟩⟩
      · rcases hk with hk | hk
        · exact absurd hk (hne k).1
        · exact absurd hk (hne k).2
      · exact absurd hk (hne k).1
      · exact absurd hk (hne k).2
    · have hr1 : Nat.sqrt (s + 1) = r + 1 := by rw [heq']; exact Nat.sqrt_eq (r + 1)
      have hδ1 : ¬ ((Nat.sqrt (s + 1) : ℤ) * Nat.sqrt (s + 1) + Nat.sqrt (s + 1) ≤
          (s + 1 : ℕ)) := by
        rw [hr1]
        intro h
        have : (r + 1) * (r + 1) + (r + 1) ≤ s + 1 := by exact_mod_cast h
        omega
      have hsz : (s : ℤ) = (r : ℤ) * r + 2 * r := by
        have h' : (s : ℤ) + 1 = ((r + 1) * (r + 1) : ℕ) := by exact_mod_cast heq'
        push_cast at h'
        linarith
      rw [ite_eq_left hδ0] at hform0
      rw [ite_eq_right hδ1, hr1] at hform1
      refine ⟨fun h => ?_, fun he k _ hk => ?_, fun he k _ => ⟨fun hk => ?_, fun hk => ?_⟩⟩
      · exfalso
        exact (h (r + 1) (by omega)).1 heq'
      · rcases hk with hk | hk
        · have hk_eq : k = r + 1 := eq_of_sq_eq_sq (hk.symm.trans heq')
          rw [ite_eq_left he] at hform0 hform1
          rw [hk_eq]
          calc
            4 * (g' - g) = 4 * (g' + 1) - 4 * (g + 1) := by ring
            _ = ((n : ℤ) - 6 * ((r + 1 : ℕ) : ℤ) + 6) * ((n + 1) * (n + 2)) := by
              rw [hform1, hform0]; push_cast; rw [hsz]; dsimp only [r]; ring
        · exact absurd (heq'.symm.trans hk) sq_ne_mul_succ
      · have hk_eq : k = r + 1 := eq_of_sq_eq_sq (hk.symm.trans heq')
        rw [ite_eq_right he] at hform0 hform1
        rw [hk_eq]
        calc
          4 * (g' - g) = 4 * (g' + 1) - 4 * (g + 1) := by ring
          _ = ((n : ℤ) - 6 * ((r + 1 : ℕ) : ℤ) + 9) * ((n + 1) * (n + 2)) := by
            rw [hform1, hform0]; push_cast; rw [hsz]; dsimp only [r]; ring
      · exact absurd (heq'.symm.trans hk) sq_ne_mul_succ

end MetaMathlibExt
