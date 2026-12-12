/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SumSquares.PrimitiveCounts
public import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic

/-! # Rational points on the negative Pell conic of thirty-four -/
namespace MetaMathlibExt
namespace ThirtyFourNumerator
private abbrev A (u : ℕ) :=
  { z : ℤ × ℤ // 0 < z.1 ∧ 0 < z.2 ∧ z.1 ^ 2 + z.2 ^ 2 = (34 * u ^ 2 : ℕ) ∧ z.1.gcd z.2 = 1 }

private abbrev B (u : ℕ) :=
  { v : ℚ × ℚ // 0 < v.1 ∧ 0 < v.2 ∧ v.1 ^ 2 - 34 * v.2 ^ 2 = -1 ∧ v.2.num = (u : ℤ) }

private lemma gcds {x z u : ℕ} (E : x ^ 2 + z ^ 2 = 34 * u ^ 2) : x.Coprime z ↔ u.Coprime z := by
  constructor
  · intro C; apply Nat.coprime_of_dvd; intro p P U Z; apply P.not_dvd_one;
    rw [← C.gcd_eq_one]; apply Nat.dvd_gcd _ Z
    have h : p ∣ x ^ 2 :=
      (Nat.dvd_add_left ((Z.trans (dvd_pow_self _ (by decide : 2 ≠ 0))))).mp
        (E ▸ dvd_mul_of_dvd_right (U.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) 34);
    exact P.dvd_of_dvd_pow h
  · intro C; apply Nat.coprime_of_dvd; intro p P X Z;
    have h : p ^ 2 ∣ 34 * u ^ 2 :=
      E ▸ dvd_add (pow_dvd_pow_of_dvd X _) (pow_dvd_pow_of_dvd Z _)
    have pu : p.Coprime u :=
      P.coprime_iff_not_dvd.mpr (fun U ↦ P.not_dvd_one (C.gcd_eq_one ▸ Nat.dvd_gcd U Z))
    have d : p ^ 2 ∣ 34 := (pu.pow_left 2 |>.pow_right 2).dvd_of_dvd_mul_right h;
    exact
      (Nat.squarefree_iff_prime_squarefree.mp
          (by norm_num [Nat.squarefree_iff_nodup_primeFactorsList] : Squarefree 34) p P)
        (by simpa [pow_two] using d)

private lemma absnorm {x z : ℤ} {u : ℕ} (H : x ^ 2 + z ^ 2 = (34 * u ^ 2 : ℕ)) :
    x.natAbs ^ 2 + z.natAbs ^ 2 = 34 * u ^ 2 := by
  zify;
  simpa [Int.natCast_natAbs, sq_abs] using H

private def point {u : ℕ} (U : 0 < u) (a : A u) : B u := by
  obtain ⟨⟨x, z⟩, X, Z, E, C⟩ := a; change x ^ 2 + z ^ 2 = (34 * u ^ 2 : ℕ) at E;
  change x.gcd z = 1 at C
  have h : u.Coprime z.natAbs := (gcds (absnorm E)).mp C;
  have q : (z : ℚ) > 0 := by exact_mod_cast Z
  refine
    ⟨((x : ℚ) / z, (u : ℚ) / z), div_pos (by exact_mod_cast X) q,
      div_pos (by exact_mod_cast U) q, ?_, ?_⟩
  · dsimp; field_simp;
    exact_mod_cast (show x ^ 2 - 34 * (u : ℤ) ^ 2 = -(z ^ 2) by push_cast at E; linarith)
  · change ((↑(u : ℤ) : ℚ) / z).num = (u : ℤ); apply Rat.num_div_eq_of_coprime Z;
    simpa using h

private lemma surj {u : ℕ} (U : 0 < u) : Function.Surjective (point U) := by
  rintro ⟨⟨x, y⟩, X, Y, E, N⟩; change x ^ 2 - 34 * y ^ 2 = -1 at E;
  change y.num = (u : ℤ) at N
  let z := y.den; have Z : 0 < z := y.den_pos;
  have ZZ : (z : ℚ) ≠ 0 := by exact_mod_cast Z.ne'
  have H : y * (z : ℚ) = u := by rw [Rat.mul_den_eq_num, N]; rfl
  let t := x * z;
  have T : t ^ 2 = ((34 * (u : ℤ) ^ 2 - (z : ℤ) ^ 2 : ℤ) : ℚ) := by
    dsimp [t]; push_cast;
    rw [← H]; linear_combination (z : ℚ) ^ 2 * E
  have d := congrArg Rat.den T; rw [Rat.den_pow, Rat.den_intCast] at d;
  have td : t.den = 1 := by nlinarith [t.den_pos]
  let a := t.num; have e : (a : ℚ) = x * z := (Rat.den_eq_one_iff t).mp td;
  have zp : (z : ℚ) > 0 := by exact_mod_cast Z
  have apos : 0 < a := by exact_mod_cast (show (a : ℚ) > 0 by rw [e]; exact mul_pos X zp)
  have norm : a ^ 2 + (z : ℤ) ^ 2 = (34 * u ^ 2 : ℕ) := by
    have t0 : (a : ℚ) ^ 2 = ((34 * (u : ℤ) ^ 2 - (z : ℤ) ^ 2 : ℤ) : ℚ) := e ▸ T;
    push_cast at t0; exact_mod_cast (show (a : ℚ) ^ 2 + z ^ 2 = 34 * u ^ 2 by linarith)
  have cop : u.Coprime z := by have C := y.reduced; rw [N, Int.natAbs_natCast] at C; exact C
  have gcd : a.gcd (z : ℤ) = 1 := (gcds (absnorm norm)).mpr (by simpa using cop)
  refine ⟨⟨(a, z), apos, by change 0 < (z : ℤ); exact_mod_cast Z, norm, gcd⟩, ?_⟩;
  apply Subtype.ext; apply Prod.ext
  · change (a : ℚ) / z = x; exact (div_eq_iff ZZ).mpr e
  · change (u : ℚ) / z = y; exact (div_eq_iff ZZ).mpr H.symm

private lemma inj {u : ℕ} (U : 0 < u) : Function.Injective (point U) := by
  rintro ⟨⟨a, b⟩, A, bpos, _, _⟩ ⟨⟨x, z⟩, X, Z, _, _⟩ E;
  have h := congrArg (fun p ↦ (p : B u).val.2) E; change (u : ℚ) / b = (u : ℚ) / z at h
  have qb : (b : ℚ) ≠ 0 := by
    exact_mod_cast (show b ≠ 0 from ne_of_gt bpos)
  have qz : (z : ℚ) ≠ 0 := by exact_mod_cast (show z ≠ 0 from ne_of_gt Z)
  have qu : (u : ℚ) ≠ 0 := by exact_mod_cast U.ne'
  have bz : b = z := by
    exact_mod_cast (mul_left_cancel₀ qu ((div_eq_div_iff qb qz).mp h)).symm
  subst z; have h' := congrArg (fun p ↦ (p : B u).val.1) E;
  change (a : ℚ) / b = (x : ℚ) / b at h';
  have eq : a = x := by exact_mod_cast (div_left_inj₀ qb).mp h'
  subst x; rfl

private lemma counts (u : ℕ) (U : 0 < u) :
    Nat.card (B u) =
      (if ∀ p ∈ u.primeFactors, p % 4 = 1 then 2 ^ (17 * u).primeFactors.card else 0) := by
  classical
  have N : 2 < 34 * u ^ 2 := by have := Nat.pow_pos U (n := 2); omega
  have h := (SumSquares.primitive_two_square_counts N).2.1; change Nat.card (A u) = _ at h
  have ps : (34 * u ^ 2).primeFactors = insert 2 (insert 17 u.primeFactors) := by
    rw [Nat.primeFactors_mul (by decide) (pow_ne_zero _ U.ne'),
      Nat.primeFactors_pow _ (by decide),
      show (34 : ℕ).primeFactors = { 2, 17 } by decide +kernel];
    simp
  have ps' : (17 * u).primeFactors = insert 17 u.primeFactors := by
    rw [Nat.primeFactors_mul (by decide) U.ne',
      show (17 : ℕ).primeFactors = { 17 } by decide +kernel];
    simp
  rw [← Nat.card_congr (Equiv.ofBijective (point U) ⟨inj U, surj U⟩), h, ps, ps'];
  by_cases good : ∀ p ∈ u.primeFactors, p % 4 = 1
  · have odd : ¬2 ∣ u := fun D ↦
      (by decide : (2 : ℕ) % 4 ≠ 1) (good 2 (Nat.mem_primeFactors.mpr ⟨by decide, D, U.ne'⟩))
    have four : ¬4 ∣ 34 * u ^ 2 := by
      intro H; obtain ⟨k, E⟩ := H; apply odd;
      have h : 2 ∣ 17 * u ^ 2 := ⟨k, by nlinarith⟩;
      exact
        Nat.prime_two.dvd_of_dvd_pow ((Nat.prime_two.dvd_mul.mp h).resolve_left (by decide))
    have G : ∀ p ∈ insert 2 (insert 17 u.primeFactors), p % 4 = 1 ∨ p = 2 ∧ ¬4 ∣ 34 * u ^ 2 :=
      by
      intro p hp; rcases Finset.mem_insert.mp hp with rfl | h
      · exact Or.inr ⟨rfl, four⟩
      · rcases Finset.mem_insert.mp h with rfl | h
        · exact Or.inl (by decide)
        · exact Or.inl (good _ h)
    rw [ite_eq_left G, ite_eq_left good];
    have F : u.primeFactors.filter (fun p ↦ p % 4 = 1) = u.primeFactors :=
      Finset.filter_eq_self.mpr good
    simp only [Finset.filter_insert, show 17 % 4 = 1 by decide, show ¬2 % 4 = 1 by decide,
      ite_false, ite_true, F]
  · rw [ite_eq_right good, ite_eq_right]; intro G; apply good; intro p hp;
    rcases G p (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)) with h | ⟨rfl, F⟩
    · exact h
    · exfalso; apply F; have D := Nat.dvd_of_mem_primeFactors hp
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd D 2) _

private lemma worked {u : ℕ} (U : 0 < u) (t : Finset (ℚ × ℚ))
    (H : ∀ v ∈ t, 0 < v.1 ∧ 0 < v.2 ∧ v.1 ^ 2 - 34 * v.2 ^ 2 = -1 ∧ v.2.num = (u : ℤ))
    (C : t.card = 2 ^ (17 * u).primeFactors.card) (G : ∀ p ∈ u.primeFactors, p % 4 = 1)
    (v : ℚ × ℚ) :
    (0 < v.1 ∧ 0 < v.2 ∧ v.1 ^ 2 - 34 * v.2 ^ 2 = -1 ∧ v.2.num = (u : ℤ)) ↔ v ∈ t := by
  classical
  have c := counts u U; rw [ite_eq_left G, ← C] at c;
  have : Finite (B u) :=
    Nat.finite_of_card_ne_zero (by rw [c, C]; exact pow_ne_zero _ (by decide))
  let f : ↥t → B u := fun x ↦ ⟨x.val, H _ x.prop⟩
  have eq : Nat.card ↥t = Nat.card (B u) := by
    rw [c, Nat.card_eq_fintype_card, Fintype.card_coe]
  have onto :=
    ((Nat.bijective_iff_injective_and_card f).mpr
        ⟨fun _ _ E ↦ Subtype.ext (congrArg (fun a : B u ↦ a.val) E), eq⟩).2
  refine ⟨fun hv ↦ ?_, H v⟩; obtain ⟨x, E⟩ := onto ⟨v, hv⟩;
  have T : x.val = v := congrArg (fun a : B u ↦ a.val) E; exact T ▸ x.prop

end ThirtyFourNumerator
open ThirtyFourNumerator

/-- **Positive rational points on the negative Pell conic of thirty-four by numerator.**

Fix a positive integer $u$. Count the pairs of positive rationals $(x,y)$ satisfying
$x^2-34y^2=-1$ for which $y$ in lowest terms has numerator $u$. There are no such pairs
if $u$ has a prime factor not congruent to one modulo four. Otherwise their number is
$2^{\omega(17u)}$, where the exponent counts distinct prime divisors. In particular a
factor of seventeen already present in $u$ is counted only once.

Source: Keith Conrad, [Pell’s Equation, I](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pelleqn1.pdf#page=8),
Remark 6.4, gives rational examples with numerators one and five. The complete count
follows by clearing denominators and counting primitive representations by two squares. -/
public theorem positive_rational_points_negative_pell_thirty_four (u : ℕ) (U : 0 < u) :
    Nat.card
        { v : ℚ × ℚ // 0 < v.1 ∧ 0 < v.2 ∧ v.1 ^ 2 - 34 * v.2 ^ 2 = -1 ∧ v.2.num = (u : ℤ) } =
      if ∀ p ∈ u.primeFactors, p % 4 = 1 then 2 ^ (17 * u).primeFactors.card else 0 :=
  counts u U

/-- **Four positive points with numerator five and two with numerator seventeen.**

On $x^2-34y^2=-1$ with both coordinates positive, reduced numerator five for $y$ gives
$(29/3,5/3)$, $(27/11,5/11)$, $(11/27,5/27)$ and $(3/29,5/29)$. Reduced numerator
seventeen gives just $(99/5,17/5)$ and $(5/99,17/99)$.

Source: Keith Conrad, [Pell’s Equation, I](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pelleqn1.pdf#page=8),
Remark 6.4, gives two points with numerator five. The other two, the pair at seventeen,
and exhaustiveness follow from the numerator count. -/
public theorem worked_positive_points_negative_pell_thirty_four (v : ℚ × ℚ) :
    ((0 < v.1 ∧ 0 < v.2 ∧ v.1 ^ 2 - 34 * v.2 ^ 2 = -1 ∧ v.2.num = 5) ↔
        v ∈
          ({(29 / 3, 5 / 3), (27 / 11, 5 / 11), (11 / 27, 5 / 27), (3 / 29, 5 / 29)} :
            Finset (ℚ × ℚ))) ∧
      ((0 < v.1 ∧ 0 < v.2 ∧ v.1 ^ 2 - 34 * v.2 ^ 2 = -1 ∧ v.2.num = 17) ↔
        v ∈ ({(99 / 5, 17 / 5), (5 / 99, 17 / 99)} : Finset (ℚ × ℚ))) := by
  constructor
  · exact
      worked (u := 5) (by decide) _ (by decide +kernel) (by decide +kernel)
        (by decide +kernel) v
  · exact
      worked (u := 17) (by decide) _ (by decide +kernel) (by decide +kernel)
        (by decide +kernel) v

end MetaMathlibExt
