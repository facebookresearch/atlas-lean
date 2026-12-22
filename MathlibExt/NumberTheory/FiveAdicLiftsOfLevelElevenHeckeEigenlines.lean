/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Five-adic lifting of the eigenlines of the level-eleven Hecke operator
-/
namespace HeckeEigenlineLifts
open Finset
private def eig {R : Type*} [CommRing R] (x y z : R) : Prop :=
  ∃ l : R, 3 * x + y + z = l * x ∧ -2 * y = l * y ∧ -2 * z = l * z

private lemma first {R : Type*} [CommRing R] (s y : R) :
    eig 1 y (s - 5 - y) ↔ s * y = 0 ∧ s * s = 5 * s := by
  constructor
  · rintro ⟨l, hx, hy, hz⟩; have h : l = s - 2 := by linear_combination -hx
    subst l; exact ⟨by linear_combination -hy, by linear_combination -hy - hz⟩
  · rintro ⟨a, b⟩
    exact ⟨s - 2, by ring, by linear_combination -a, by linear_combination a - b⟩

private lemma second {R : Type*} [CommRing R] (u z : R) :
    eig (5 * u) 1 z ↔ z = -(25 * u + 1) := by
  constructor
  · rintro ⟨l, hx, hy, _⟩; have h : l = -2 := by linear_combination -hy
    subst l; linear_combination hx
  · rintro rfl; exact ⟨-2, by ring, by ring, rfl⟩

private lemma third {q : ℕ} (h : 5 ∣ q) (u v : ZMod q) : ¬eig (5 * u) (5 * v) 1 := by
  rintro ⟨l, hx, _, hz⟩; have hl : l = -2 := by linear_combination -hz
  subst l; have e : 25 * u + 5 * v + 1 = 0 := by linear_combination hx
  let f := ZMod.castHom h (ZMod 5)
  have p := congrArg f e
  simp only [map_add, map_mul, map_ofNat, map_one, map_zero] at p
  rw [show (25 : ZMod 5) = 0 by decide, show (5 : ZMod 5) = 0 by decide, zero_mul,
    zero_mul, zero_add, zero_add] at p
  exact (by decide : (1 : ZMod 5) ≠ 0) p

private def pairMap : (Σ _ : ℕ, ℕ) ↪ ℕ × ℕ :=
  ⟨fun x => (x.1, x.2), by
    rintro ⟨a, b⟩ ⟨c, d⟩ e; change (a, b) = (c, d) at e; cases e
    rfl⟩

private def affine (q : ℕ) : Finset (ℕ × ℕ) :=
  (((range q).filter fun r => r * r % q = 5 * r % q).sigma fun r =>
        (range q).filter fun y => r * y % q = 0).map
    pairMap

private lemma mem (q s y : ℕ) :
    (s, y) ∈ affine q ↔ s < q ∧ s * s % q = 5 * s % q ∧ y < q ∧ s * y % q = 0 := by
  constructor
  · rintro h; obtain ⟨⟨a, b⟩, h, e⟩ := Finset.mem_map.mp h; change (a, b) = (s, y) at e
    cases e
    simpa only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, and_assoc] using h
  · intro h; apply Finset.mem_map.mpr; refine ⟨⟨s, y⟩, ?_, rfl⟩
    simpa only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, and_assoc] using h

private lemma bridge (q s y : ℕ) (hs : s < q) (hy : y < q) :
    (s, y) ∈ affine q ↔ eig (1 : ZMod q) (y : ZMod q) ((s : ZMod q) - 5 - y) := by
  rw [first, mem]; simp only [hs, hy, true_and]
  have h₁ : ((s : ZMod q) * (y : ZMod q) = 0) ↔ s * y % q = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  have h₂ : ((s : ZMod q) * (s : ZMod q) = 5 * (s : ZMod q)) ↔ s * s % q = 5 * s % q := by
    change ((s : ℕ) : ZMod q) * s = ((5 : ℕ) : ZMod q) * s ↔ _
    rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
    rfl
  rw [h₁, h₂, and_comm]

private def child (q s y : ℕ) : ℕ :=
  ((range 5).product (range 5)).filter
      (fun u =>
        let a := s + q * u.1
        let b := y + q * u.2
        a * a % (5 * q) = 5 * a % (5 * q) ∧ a * b % (5 * q) = 0) |>.card

private def q (n : Fin 4) : ℕ :=
  5 ^ (n.val + 1)

private def total (n : Fin 4) : ℕ :=
  (affine (q n)).card + q n / 5

private def cnt (n : Fin 4) (k : ℕ) : ℕ :=
  ((affine (q n)).filter fun z => child (q n) z.1 z.2 = k).card +
    (if k = 5 then q n / 5 else 0)

private def overChart (n : Fin 4) (b : ℕ) : ℕ :=
  ((affine (q n)).filter fun z => z.1 % 5 = 0 ∧ z.2 % 5 = b).card

private lemma aff (n : Fin 4) :
    total n = ![6, 50, 275, 1275] n ∧
      overChart n 0 = ![1, 25, 150, 650] n ∧
        ∀ b : Fin 4, overChart n (b.val + 1) = 5 ^ n.val :=
  by fin_cases n <;> decide +kernel

private lemma fibers (n : Fin 3) :
    cnt ⟨n.val, by omega⟩ 0 = ![0, 19, 124] n ∧
      cnt ⟨n.val, by omega⟩ 5 = ![5, 25, 125] n ∧
        cnt ⟨n.val, by omega⟩ 25 = ![1, 6, 26] n :=
  by fin_cases n <;> decide +kernel

private lemma splitDigits (q s y : ℕ) (hq : 0 < q) (hs : s < q) (hy : y < q) (a b : ℕ) :
    ((a, b) ∈ affine (5 * q) ∧ a % q = s ∧ b % q = y) ↔
      ∃ i j : Fin 5,
        a = s + q * i.val ∧
          b = y + q * j.val ∧ a * a % (5 * q) = 5 * a % (5 * q) ∧ a * b % (5 * q) = 0 := by
  rw [mem]; constructor
  · rintro ⟨⟨ha, h₁, hb, h₂⟩, rfl, rfl⟩
    exact
      ⟨⟨a / q, (Nat.div_lt_iff_lt_mul hq).2 ha⟩, ⟨b / q, (Nat.div_lt_iff_lt_mul hq).2 hb⟩,
        (Nat.mod_add_div a q).symm, (Nat.mod_add_div b q).symm, h₁, h₂⟩
  · rintro ⟨i, j, rfl, rfl, h₁, h₂⟩; have hi := i.isLt; have hj := j.isLt
    refine ⟨⟨?_, h₁, ?_, h₂⟩, ?_, ?_⟩
    · nlinarith [Nat.mul_le_mul_left q (show i.val ≤ 4 by omega)]
    · nlinarith [Nat.mul_le_mul_left q (show j.val ≤ 4 by omega)]
    · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
    · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

/-- **Five-adic lifts of Hecke eigenlines at level eleven.**
In the three divisor coordinates of the level-eleven modular symbols, $T_2$ sends
$x,y,z$ to $3x+y+z,-2y,-2z$. Over $\mathbf Z/5^n\mathbf Z$ consider primitive
vectors up to multiplication by a unit. The numbers of invariant lines for
$n=1,2,3,4$ are $6,50,275,1275$. Above the line generated by the first basis
vector modulo five the respective counts are $1,25,150,650$. Each other invariant
line modulo five has $5^{n-1}$ lifts at level $n$.

From level one to two, five lines have five lifts each and one has 25. From level
two to three, 19 have no lift, 25 have five, and six have 25. From level three to
four, 124 have no lift, 125 have five, and 26 have 25.

Normalize the first invertible coordinate to one. In the chart $x=1$ set
$s=5+y+z$. The eigenline condition is $sy=0$ and $s^2=5s$; the eigenvalue
is $s-2$. If $x=5u$ and $y=1$, precisely $z=-25u-1$ works. If only the last
coordinate is invertible there is no invariant line. Thus the singular fiber
over the first basis vector is not accounted for by the two rational eigenspaces.

Source: posed as an exercise in Robert Pollack, [Overconvergent modular symbols](https://swc-math.github.io/aws/2011/2011PollackNotes.pdf#page=12),
§2.10, pp. 11–12, with the divisors in §2.6, pp. 7–8. The level-eleven operator
is from the lectures; the five-adic eigenline and lift counts are derived here. -/
public theorem five_adic_lifts_of_level_eleven_hecke_eigenlines :
    let E {R : Type} [CommRing R] (x y z : R) : Prop :=
      ∃ l : R, 3 * x + y + z = l * x ∧ -2 * y = l * y ∧ -2 * z = l * z
    ∃ F : ℕ → Finset (ℕ × ℕ),
      (∀ q s y : ℕ,
          (s, y) ∈ F q ↔ s < q ∧ s * s % q = 5 * s % q ∧ y < q ∧ s * y % q = 0) ∧
        (∀ n : Fin 4,
            let q := 5 ^ (n.val + 1)
            (∀ s y : ℕ,
                s < q →
                  y < q → ((s, y) ∈ F q ↔ E (1 : ZMod q) y ((s : ZMod q) - 5 - y))) ∧
              (∀ u z : ZMod q, E (5 * u) 1 z ↔ z = -(25 * u + 1)) ∧
                (∀ u v : ZMod q, ¬E (5 * u) (5 * v) 1) ∧
                  (F q).card + q / 5 = ![6, 50, 275, 1275] n ∧
                    (∀ b : Fin 5,
                      ((F q).filter fun z => z.1 % 5 = 0 ∧ z.2 % 5 = b.val).card =
                        if b = 0 then ![1, 25, 150, 650] n else 5 ^ n.val)) ∧
          (∀ q s y : ℕ,
              0 < q →
                s < q →
                  y < q →
                    ∀ a b : ℕ,
                      ((a, b) ∈ F (5 * q) ∧ a % q = s ∧ b % q = y) ↔
                        ∃ i j : Fin 5,
                          a = s + q * i.val ∧
                            b = y + q * j.val ∧
                              a * a % (5 * q) = 5 * a % (5 * q) ∧ a * b % (5 * q) = 0) ∧
            ∀ n : Fin 3,
              let q := 5 ^ (n.val + 1)
              let C (k : ℕ) :=
                (((F q).filter fun z =>
                      (((range 5).product (range 5)).filter fun u =>
                            let a := z.1 + q * u.1
                            let b := z.2 + q * u.2
                            a * a % (5 * q) = 5 * a % (5 * q) ∧
                              a * b % (5 * q) = 0).card =
                        k).card) +
                  (if k = 5 then q / 5 else 0)
              C 0 = ![0, 19, 124] n ∧ C 5 = ![5, 25, 125] n ∧ C 25 = ![1, 6, 26] n := by
  intro E; refine ⟨affine, mem, ?_, splitDigits, fibers⟩; intro n q
  have hq : 5 ∣ q := by dsimp [q]; exact dvd_pow_self _ (by omega)
  refine ⟨bridge q, second, third hq, (aff n).1, ?_⟩; intro b; by_cases e : b = 0
  · subst b; exact (aff n).2.1
  · have hb : 0 < b.val := by have h : b.val ≠ 0 := fun a => e (Fin.ext a); omega
    let j : Fin 4 := ⟨b.val - 1, by have := b.isLt; omega⟩
    have hj : j.val + 1 = b.val := by dsimp [j]; omega
    simp only [e, ↓reduceIte]; rw [← hj]; exact (aff n).2.2 j


end HeckeEigenlineLifts
