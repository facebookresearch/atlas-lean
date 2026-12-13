/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.NatDivisors
import Mathlib.Tactic

/-!
# Auxiliary-prime products on a finite divisor lattice
-/

namespace CyclotomicSieve
open Finset
open scoped Pointwise
private abbrev R : ℕ :=
  232792560

private def factors : List ℕ :=
  [16, 9, 5, 7, 11, 13, 17, 19]

private def divisorsSmall (a : ℕ) : List ℕ :=
  (List.range (a + 1)).filter (fun x => x ∣ a ∧ a ≠ 0)

private lemma smallMem (a x : ℕ) : x ∈ divisorsSmall a ↔ x ∈ a.divisors := by
  simp only [divisorsSmall, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Nat.mem_divisors]
  exact
    ⟨And.right, fun h =>
      ⟨by have := Nat.le_of_dvd (Nat.pos_of_ne_zero h.2) h.1; omega, h⟩⟩

private def ds : List ℕ → List ℕ
  | [] => [1]
  | a :: l => (divisorsSmall a).flatMap (fun x => (ds l).map (x * ·))

private lemma dsMem (l : List ℕ) (t : ℕ) : t ∈ ds l ↔ t ∈ l.prod.divisors := by
  induction l generalizing t with
  | nil => simp [ds]
  | cons a l ih =>
    simp only [ds, List.mem_flatMap, smallMem, List.mem_map, List.prod_cons,
      Nat.divisors_mul, Finset.mem_mul, ih]

private def grid : List ℕ :=
  ds factors

private lemma gridMem (r : ℕ) : r ∈ grid ↔ r ∣ R := by
  rw [grid, dsMem, show factors.prod = R by decide, Nat.mem_divisors]; simp

private def aux (r : ℕ) : Finset ℕ :=
  (r.divisors.filter (fun d => Nat.Prime (d + 1))).image (· + 1)

private def S (r : ℕ) : ℕ :=
  ∏ q ∈ aux r, q

private lemma auxMem {r q : ℕ} (hr : r ≠ 0) : q ∈ aux r ↔ q.Prime ∧ q - 1 ∣ r := by
  simp only [aux, mem_image, mem_filter, Nat.mem_divisors]; constructor
  · rintro ⟨d, ⟨⟨h, _⟩, p⟩, rfl⟩; exact ⟨p, by simpa using h⟩
  · rintro ⟨p, h⟩; refine ⟨q - 1, ⟨⟨h, hr⟩, ?_⟩, ?_⟩
    · simpa only [Nat.sub_add_cancel (by have := p.pos; omega : 1 ≤ q)] using p
    · have := p.pos; omega

private def checkPrime (q : ℕ) : Bool :=
  decide (2 ≤ q) &&
    (List.range (q.sqrt / 96 + 1)).all
      (fun b =>
        (List.range 96).all
          (fun c =>
            let d := 96 * b + c
            decide (d < 2 ∨ q.sqrt < d ∨ ¬d ∣ q)))

private lemma primeTest (q : ℕ) : checkPrime q = true ↔ q.Prime := by
  simp only [checkPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨lo, h⟩; refine ⟨lo, ?_⟩; intro d hd le
    have v := h (d / 96) (by omega) (d % 96) (by omega)
    simp only [show 96 * (d / 96) + d % 96 = d by
    omega] at v
    exact v.resolve_left (by omega) |>.resolve_left (by omega)
  · rintro ⟨lo, h⟩; refine ⟨lo, ?_⟩; intro b _ c _; by_cases a : 96 * b + c < 2
    · exact Or.inl a
    · by_cases e : q.sqrt < 96 * b + c
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (h _ (by omega) (by omega)))

private def qs : List ℕ :=
  [2, 3, 647, 443, 23, 419, 239, 4523, 58787, 2927, 2003, 38039, 11, 191, 131, 1871,
    35531, 461891, 71, 911, 17291, 3233231, 7, 103, 79, 1483, 1327, 67, 1123, 21319, 859,
    43, 13567, 547, 9283, 463, 8779, 6007, 102103, 1939939, 31, 571, 7411, 331, 6271,
    106591, 72931, 211, 3571, 2731, 51871, 46411, 2311, 43891, 19, 307, 4447, 75583, 199,
    48907, 43759, 127, 2143, 40699, 31123, 27847, 23563, 342343, 1531, 1171, 19891,
    377911, 991, 16831, 4157011, 631, 11971, 10711, 8191, 2645371, 131671, 117811,
    2238391, 5, 53, 29, 6917, 5237, 4421, 2861, 2381, 30941, 20021, 13, 229, 3877, 157,
    29173, 554269, 1597, 1429, 1093, 20749, 61, 1021, 19381, 14821, 251941, 661, 12541,
    213181, 8581, 163021, 145861, 2771341, 421, 135661, 92821, 4621, 78541, 1492261, 37,
    613, 8893, 397, 6733, 97813, 87517, 4789, 1058149, 895357, 36037, 612613, 181, 3061,
    2341, 25741, 489061, 406981, 16381, 235621, 4476781, 180181, 137, 89, 21737, 953,
    18089, 12377, 617, 8009, 41, 761, 521, 7481, 97241, 281, 52361, 680681, 457, 409,
    7753, 313, 3433, 1108537, 2857, 456457, 2281, 29641, 1321, 22441, 291721, 14281,
    207481, 185641, 9241, 157081, 2984521, 120121, 2282281, 73, 937, 15913, 302329, 6553,
    124489, 105337, 1790713, 72073, 1369369, 6841, 6121, 79561, 1279081, 51481, 2521,
    47881, 42841, 813961, 526681, 471241, 6846841, 17, 113, 2129, 1361, 25841, 17681, 881,
    217361, 9521, 2351441, 117041, 116689, 2217073, 337, 108529, 74257, 3697, 48049,
    816817, 241, 4561, 77521, 3121, 59281, 652081, 21841, 371281, 18481, 351121, 314161,
    4084081, 1873, 35569, 30097, 511633, 20593, 391249, 6651217, 1009, 17137, 4232593,
    46558513, 13681, 12241, 177841, 65521, 55441, 1053361, 17907121, 232792561]

set_option maxRecDepth 12000 in
private lemma primeTable : (grid.map (· + 1)).filter checkPrime = qs := by decide +kernel

private lemma qsMem (q : ℕ) : q ∈ qs ↔ q.Prime ∧ q - 1 ∣ R := by
  rw [← primeTable]; simp only [List.mem_filter, List.mem_map, primeTest, gridMem]
  constructor
  · rintro ⟨⟨d, h, rfl⟩, p⟩; exact ⟨p, by simpa using h⟩
  · rintro ⟨p, h⟩; exact ⟨⟨q - 1, h, by have := p.pos; omega⟩, p⟩

private def selected (r : ℕ) : List ℕ :=
  qs.filter (fun q => q - 1 ∣ r)

private lemma selectEq {r : ℕ} (h : r ∣ R) : (selected r).toFinset = aux r := by
  ext q
  rw [auxMem ((Nat.pos_of_dvd_of_pos h (by decide)).ne')]
  simp only [selected, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, qsMem]
  exact ⟨fun z => ⟨z.1.1, z.2⟩, fun z => ⟨⟨z.1, z.2.trans h⟩, z.2⟩⟩

private def val (r : ℕ) : ℕ :=
  (selected r).prod

set_option maxRecDepth 12000 in
private lemma fast {r : ℕ} (h : r ∣ R) : S r = val r := by
  rw [S, ← selectEq h]
  exact
    (List.prod_toFinset _ ((by decide +kernel : qs.Nodup).filter _)).trans
      (by simp [val, selected])

private def passing : Finset ℕ :=
  { 12252240, 13693680, 17907120, 21162960, 33256080, 38798760, 46558512, 58198140,
    77597520, 116396280, 232792560 }

private def small : Finset ℕ :=
  { 12252240, 13693680, 17907120, 21162960, 33256080, 38798760, 46558512, 58198140 }

set_option maxRecDepth 12000 in
private lemma thresholdTable :
    grid.all (fun r => decide ((10 ^ 440 < val r) ↔ r ∈ passing)) = true := by
  decide +kernel

private lemma cutoff {r : ℕ} (hr : r ∣ R) : 10 ^ 440 < S r ↔ r ∈ passing := by
  have h := List.all_eq_true.mp thresholdTable r ((gridMem r).mpr hr); rw [fast hr]
  exact of_decide_eq_true h

private lemma upwards (r : ℕ) (hr : r ∣ R) : r ∈ passing ↔ ∃ m ∈ small, m ∣ r := by
  have table : grid.all (fun r => decide (r ∈ passing ↔ ∃ m ∈ small, m ∣ r)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp table r ((gridMem r).mpr hr))

private lemma minimal (r : ℕ) : r ∈ small ↔ r ∈ passing ∧ ∀ t ∈ passing, t ∣ r → t = r := by
  have incl : small ⊆ passing := by decide +kernel
  by_cases h : r ∈ passing
  · exact
      (by decide +kernel :
          ∀ r ∈ passing, r ∈ small ↔ r ∈ passing ∧ ∀ t ∈ passing, t ∣ r → t = r)
        r h
  · exact ⟨fun e => (h (incl e)).elim, fun e => (h e.1).elim⟩

private lemma totals (r : ℕ) (h : r ∣ R) : (aux r).card = (selected r).length := by
  rw [← selectEq h, selected,
    List.toFinset_card_of_nodup ((by decide +kernel : qs.Nodup).filter _)]

private lemma divCount : R.divisors.card = 960 := by
  have e : R.divisors = grid.toFinset := by
    ext r
    rw [List.mem_toFinset, gridMem, Nat.mem_divisors]; simp
  rw [e]; decide +kernel

/-- **Minimal parameters for the cyclotomic auxiliary-prime product.**
For a positive integer $r$, multiply all primes $q$ for which $q-1$
divides $r$. Consider divisors of $232792560$ and require the product to
exceed $10^{440}$, enough to exceed the square root of any integer with
at most 880 decimal digits. Exactly eleven of the 960 divisors pass.
They are precisely the multiples, among the divisors, of eight minimal
parameters. The least is 12252240, with 148 primes and a 513-digit
product. The full parameter has 252 primes and a 1029-digit product.
This optimization is confined to divisors of the given integer.

Source: René Schoof, [Four primality testing algorithms](https://library.slmath.org/books/Book44/files/05rene.pdf#page=19),
§4, pp. 114 and 119. The chapter gives the auxiliary-prime product and
a parameter for an 880-digit input; the complete divisor comparison is
derived here. -/
public theorem minimal_divisor_parameters_for_the_cyclotomic_primality_sieve :
    let R : ℕ := 232792560
    let Q (r : ℕ) : Finset ℕ :=
      (r.divisors.filter (fun d => (d + 1).Prime)).image (· + 1)
    let S (r : ℕ) : ℕ := ∏ q ∈ Q r, q
    let P : Finset ℕ :=
      { 12252240, 13693680, 17907120, 21162960, 33256080, 38798760, 46558512, 58198140,
        77597520, 116396280, 232792560 }
    let M : Finset ℕ :=
      { 12252240, 13693680, 17907120, 21162960, 33256080, 38798760, 46558512, 58198140 }
    (∀ r : ℕ, r ≠ 0 → ∀ q : ℕ, q ∈ Q r ↔ q.Prime ∧ q - 1 ∣ r) ∧
      R.divisors.card = 960 ∧
        R.divisors.filter (fun r => 10 ^ 440 < S r) = P ∧
          P.card = 11 ∧
            M.card = 8 ∧
              (∀ r, r ∈ M ↔ r ∈ P ∧ ∀ t ∈ P, t ∣ r → t = r) ∧
                (∀ r : ℕ, r ∣ R → (10 ^ 440 < S r ↔ ∃ m ∈ M, m ∣ r)) ∧
                  IsLeast (P : Set ℕ) 12252240 ∧
                    (Q 12252240).card = 148 ∧
                      10 ^ 512 ≤ S 12252240 ∧
                        S 12252240 < 10 ^ 513 ∧
                          (Q R).card = 252 ∧ 10 ^ 1028 ≤ S R ∧ S R < 10 ^ 1029 := by
  intro _ _ _ _ _
  refine
    ⟨fun _ h _ => auxMem h, divCount, ?_, by decide, by decide, minimal, fun r h =>
      (cutoff h).trans (upwards r h), ?_, ?_⟩
  · change R.divisors.filter (fun r => 10 ^ 440 < S r) = passing; ext r
    rw [mem_filter, Nat.mem_divisors]; constructor
    · rintro ⟨⟨h, _⟩, u⟩; exact (cutoff h).mp u
    · intro u; have h : r ∣ R := (by decide +kernel : ∀ r ∈ passing, r ∣ R) r u
      exact ⟨⟨h, by decide⟩, (cutoff h).mpr u⟩
  · refine ⟨by decide, ?_⟩; exact (by decide +kernel : ∀ r ∈ passing, 12252240 ≤ r)
  · change
      (aux 12252240).card = _ ∧
        _ ≤ S 12252240 ∧ S 12252240 < _ ∧ (aux R).card = _ ∧ _ ≤ S R ∧ S R < _
    rw [totals _ (by decide : 12252240 ∣ R), totals _ (dvd_refl R),
      fast (by decide : 12252240 ∣ R), fast (dvd_refl R)]
    decide +kernel


end CyclotomicSieve
