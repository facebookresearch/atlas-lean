/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SDiophantineTuples
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import MathlibExt.NumberTheory.PQDiophantineTuples
import MathlibExt.NumberTheory.PadicValuationMinTwice

/-!
# Nonexistence of `{p, q}`-Diophantine quintuples

For natural primes `p < q`, no five-element set of positive natural numbers has every
prime factor of each pairwise product plus one in `{p, q}`. The proof combines divisibility
with the repeated minimum of complementary-product valuations. Four overlapping
quadruples give incompatible patterns for their `p`-adic and `q`-adic valuations.

Source: Volker Ziegler, *On the Existence of `{p, q}`-Diophantine Quadruples and Quintuples*,
INTEGERS 25 (2025), Article A92, Theorem 2 (`integers-2025-A92-thm-2`).
-/

namespace MetaMathlibExt

private theorem min_twice_eq (v : Fin 4 → ℕ)
    (h : ∃ i j, i ≠ j ∧ v i = v j ∧ ∀ k, v i ≤ v k)
    (i j : Fin 4) (hij : i ≠ j)
    (hlt : ∀ k, k ≠ i → k ≠ j → v i < v k) : v j = v i := by
  obtain ⟨a, b, hab, he, hmin⟩ := h
  have ha : a = i ∨ a = j := by
    by_contra! hne
    exact (not_lt_of_ge (hmin i)) (hlt a hne.1 hne.2)
  have hb : b = i ∨ b = j := by
    by_contra! hne
    exact (not_lt_of_ge (he ▸ hmin i)) (hlt b hne.1 hne.2)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · exact he.symm
  · exact he
  · exact (hab rfl).elim

private def RectanglePattern (x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℕ) : Prop :=
  (x₁ = x₀ ∧ y₃ = y₂ ∧ x₀ < x₂ ∧ y₀ < y₁ ∧ x₂ < x₃) ∨
  (x₃ = x₀ ∧ y₁ = y₂ ∧ x₀ < x₂ ∧ x₀ < x₁ ∧ y₂ < y₃) ∨
  (x₃ = x₂ ∧ y₁ = y₀ ∧ x₂ < x₀ ∧ y₂ < y₃ ∧ x₀ < x₁) ∨
  (x₁ = x₂ ∧ y₃ = y₀ ∧ x₂ < x₀ ∧ x₂ < x₃ ∧ y₀ < y₁)

private theorem rectangle_pattern {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℕ}
    (hx : ∃ i j : Fin 4, i ≠ j ∧ ![x₀, x₁, x₂, x₃] i = ![x₀, x₁, x₂, x₃] j ∧
      ∀ k, ![x₀, x₁, x₂, x₃] i ≤ ![x₀, x₁, x₂, x₃] k)
    (hy : ∃ i j : Fin 4, i ≠ j ∧ ![y₀, y₁, y₂, y₃] i = ![y₀, y₁, y₂, y₃] j ∧
      ∀ k, ![y₀, y₁, y₂, y₃] i ≤ ![y₀, y₁, y₂, y₃] k)
    (hc : (x₀ < x₂ ∧ y₂ < y₀) ∨ (x₂ < x₀ ∧ y₀ < y₂))
    (h₀ : x₀ < x₁ ∨ y₀ < y₁) (h₂ : x₂ < x₃ ∨ y₂ < y₃) :
    RectanglePattern x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ := by
  rcases hc with ⟨hx02, hy20⟩ | ⟨hx20, hy02⟩
  · rcases h₀ with hx01 | hy01
    · have hx30 : x₃ = x₀ := min_twice_eq _ hx 0 3 (by decide) (by
        intro k hk0 hk3
        fin_cases k <;> simp_all)
      have hy23 : y₂ < y₃ := by omega
      have hy12 : y₁ = y₂ := min_twice_eq _ hy 2 1 (by decide) (by
        intro k hk2 hk1
        fin_cases k <;> simp_all)
      exact Or.inr (Or.inl ⟨hx30, hy12, hx02, hx01, hy23⟩)
    · have hy32 : y₃ = y₂ := min_twice_eq _ hy 2 3 (by decide) (by
        intro k hk2 hk3
        fin_cases k <;> simp_all
        omega)
      have hx23 : x₂ < x₃ := by omega
      have hx10 : x₁ = x₀ := min_twice_eq _ hx 0 1 (by decide) (by
        intro k hk0 hk1
        fin_cases k <;> simp_all
        omega)
      exact Or.inl ⟨hx10, hy32, hx02, hy01, hx23⟩
  · rcases h₂ with hx23 | hy23
    · have hx12 : x₁ = x₂ := min_twice_eq _ hx 2 1 (by decide) (by
        intro k hk2 hk1
        fin_cases k <;> simp_all)
      have hy01 : y₀ < y₁ := by omega
      have hy30 : y₃ = y₀ := min_twice_eq _ hy 0 3 (by decide) (by
        intro k hk0 hk3
        fin_cases k <;> simp_all)
      exact Or.inr (Or.inr (Or.inr ⟨hx12, hy30, hx20, hx23, hy01⟩))
    · have hy10 : y₁ = y₀ := min_twice_eq _ hy 0 1 (by decide) (by
        intro k hk0 hk1
        fin_cases k <;> simp_all
        omega)
      have hx01 : x₀ < x₁ := by omega
      have hx32 : x₃ = x₂ := min_twice_eq _ hx 2 3 (by decide) (by
        intro k hk2 hk3
        fin_cases k <;> simp_all
        omega)
      exact Or.inr (Or.inr (Or.inl ⟨hx32, hy10, hx20, hy23, hx01⟩))

private theorem dvd_of_valuation_le {p q n m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hn : n ≠ 0) (hm : m ≠ 0) (hs : n.primeFactors ⊆ {p, q})
    (hα : padicValNat p n ≤ padicValNat p m) (hβ : padicValNat q n ≤ padicValNat q m) :
    n ∣ m := by
  apply (Nat.factorization_le_iff_dvd hn hm).mp
  intro r
  by_cases hrp : r = p
  · subst r
    simpa only [Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp] using hα
  by_cases hrq : r = q
  · subst r
    simpa only [Nat.padicValNat_def, Nat.multiplicity_eq_factorization hq] using hβ
  have hz : n.factorization r = 0 := by
    by_cases hr : r.Prime
    · apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      have hmem := hs (Nat.mem_primeFactors.mpr ⟨hr, hd, hn⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton, hrp, hrq, or_self] at hmem
    · exact Nat.factorization_eq_zero_of_not_prime n hr
  rw [hz]
  exact Nat.zero_le _

private theorem valuation_increases {p q n m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hn : n ≠ 0) (hm : m ≠ 0) (hs : m.primeFactors ⊆ {p, q}) (hlt : n < m) :
    padicValNat p n < padicValNat p m ∨ padicValNat q n < padicValNat q m := by
  by_contra! hle
  have hd := dvd_of_valuation_le hp hq hm hn hs hle.1 hle.2
  exact hlt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)

private theorem valuation_crosses {p q n m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hn : n ≠ 0) (hm : m ≠ 0) (hs : n.primeFactors ⊆ {p, q})
    (ht : m.primeFactors ⊆ {p, q}) (hlt : n < m) (hndvd : ¬n ∣ m) :
    (padicValNat p n < padicValNat p m ∧ padicValNat q m < padicValNat q n) ∨
    (padicValNat p m < padicValNat p n ∧ padicValNat q n < padicValNat q m) := by
  have hinc := valuation_increases hp hq hn hm ht hlt
  rcases hinc with hα | hβ
  · left
    refine ⟨hα, ?_⟩
    by_contra! hβ
    exact hndvd (dvd_of_valuation_le hp hq hn hm hs hα.le hβ)
  · right
    refine ⟨?_, hβ⟩
    by_contra! hα
    exact hndvd (dvd_of_valuation_le hp hq hn hm hs hα hβ.le)

private theorem product_rectangle {p q a b c d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hS : IsSDiophantineTuple {p, q} {a, b, c, d}) :
    RectanglePattern (padicValNat p (a * c + 1)) (padicValNat p (a * d + 1))
      (padicValNat p (b * c + 1)) (padicValNat p (b * d + 1))
      (padicValNat q (a * c + 1)) (padicValNat q (a * d + 1))
      (padicValNat q (b * c + 1)) (padicValNat q (b * d + 1)) := by
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans hbc
  have hfac (x y : ℕ) (hx : x ∈ ({a, b, c, d} : Finset ℕ))
      (hy : y ∈ ({a, b, c, d} : Finset ℕ)) (hxy : x < y) :
      (x * y + 1).primeFactors ⊆ {p, q} := hS.2 x hx y hy hxy.ne
  apply rectangle_pattern (padicValNat_two_smallest_eq hp a b c d).1
    (padicValNat_two_smallest_eq hq a b c d).1
  · exact valuation_crosses hp hq (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
      (hfac a c (by simp) (by simp) (hab.trans hbc))
      (hfac b c (by simp) (by simp) hbc)
      (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hab hc) 1)
      (not_mul_add_one_dvd_mul_add_one ha hab hbc)
  · exact valuation_increases hp hq (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
      (hfac a d (by simp) (by simp) (hab.trans (hbc.trans hcd)))
      (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hcd ha) 1)
  · exact valuation_increases hp hq (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
      (hfac b d (by simp) (by simp) (hbc.trans hcd))
      (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hcd hb) 1)

@[expose] public section

/-- **There is no $\{p, q\}$-Diophantine quintuple.** Let $p < q$ be primes. Then no five-element
set of natural numbers is a $\{p, q\}$-Diophantine tuple; that is, there is no
$\{p, q\}$-Diophantine quintuple.

Source: Volker Ziegler, *On the Existence of `{p, q}`-Diophantine Quadruples and Quintuples*,
INTEGERS 25 (2025), Article A92, Theorem 2 (`integers-2025-A92-thm-2`). -/
public theorem not_exists_sDiophantine_quintuple {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p < q) :
    ¬∃ s : Finset ℕ, s.card = 5 ∧ IsSDiophantineTuple {p, q} s := by
  by_cases heq : p = q
  · exact (hpq.ne heq).elim
  · rintro ⟨s, hcard, hS⟩
    let f := s.orderEmbOfFin hcard
    have hpos (i : Fin 5) : 0 < f i := hS.1 _ (s.orderEmbOfFin_mem hcard i)
    have hquad (i j k l : Fin 5) : IsSDiophantineTuple {p, q} {f i, f j, f k, f l} := by
      have hsub : ({f i, f j, f k, f l} : Finset ℕ) ⊆ s := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact s.orderEmbOfFin_mem hcard _
      exact ⟨fun x hx ↦ hS.1 x (hsub hx),
        fun x hx y hy hxy ↦ hS.2 x (hsub hx) y (hsub hy) hxy⟩
    have r₀ := product_rectangle hp hq (hpos 0) (f.strictMono (by decide : (0 : Fin 5) < 1))
      (f.strictMono (by decide : (1 : Fin 5) < 2))
      (f.strictMono (by decide : (2 : Fin 5) < 3)) (hquad 0 1 2 3)
    have r₁ := product_rectangle hp hq (hpos 0) (f.strictMono (by decide : (0 : Fin 5) < 1))
      (f.strictMono (by decide : (1 : Fin 5) < 2))
      (f.strictMono (by decide : (2 : Fin 5) < 4)) (hquad 0 1 2 4)
    have r₂ := product_rectangle hp hq (hpos 0) (f.strictMono (by decide : (0 : Fin 5) < 2))
      (f.strictMono (by decide : (2 : Fin 5) < 3))
      (f.strictMono (by decide : (3 : Fin 5) < 4)) (hquad 0 2 3 4)
    have r₃ := product_rectangle hp hq (hpos 1) (f.strictMono (by decide : (1 : Fin 5) < 2))
      (f.strictMono (by decide : (2 : Fin 5) < 3))
      (f.strictMono (by decide : (3 : Fin 5) < 4)) (hquad 1 2 3 4)
    unfold RectanglePattern at r₀ r₁ r₂ r₃
    omega

end

end MetaMathlibExt
