/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
# The two twists in descent on a reciprocal sextic
-/

namespace HyperellipticCurve
private abbrev A {K : Type*} [CommRing K] (x z : K) :=
  x ^ 2 + z ^ 2

private abbrev B {K : Type*} [CommRing K] (x z : K) :=
  x ^ 4 + z ^ 4

private abbrev cover {K : Type*} [Field K] (c : K) :=
  ∃ x z u v : K, (x ≠ 0 ∨ z ≠ 0) ∧ c * u ^ 2 = A x z ∧ c * v ^ 2 = B x z

private abbrev allLocal (c : ℚ) :=
  cover (c : ℝ) ∧ ∀ p : ℕ, [Fact p.Prime] → cover (c : ℚ_[p])

private lemma mapCover {K L : Type*} [Field K] [Field L] (f : K →+* L) {c : K}
    (h : cover c) : cover (f c) := by
  obtain ⟨x, z, u, v, n, a, b⟩ := h
  refine
      ⟨f x, f z, f u, f v,
        n.imp (fun h e => h (f.injective (e.trans f.map_zero.symm)))
          (fun h e => h (f.injective (e.trans f.map_zero.symm))),
        ?_, ?_⟩ <;>
    first
    | simpa only [A, map_add, map_mul, map_pow] using congrArg f a
    | simpa only [B, map_add, map_mul, map_pow] using congrArg f b

private lemma rationalLocal {c : ℚ} (h : cover c) : allLocal c :=
  ⟨mapCover (Rat.castHom ℝ) h, fun p _ => mapCover (Rat.castHom ℚ_[p]) h⟩

private lemma existsRep {c t : ℚ} (nt : t ≠ 0) : cover c → cover (c * t ^ 2) := by
  rintro ⟨x, z, u, v, n, a, b⟩
  refine ⟨x, z, u / t, v / t, n, ?_, ?_⟩ <;> field_simp <;>
    first
    | linear_combination t ^ 2 * a
    | linear_combination t ^ 2 * b
    | linear_combination a
    | linear_combination b

private lemma baseOne : cover (1 : ℚ) :=
  ⟨0, 1, 1, 1, Or.inr one_ne_zero, by norm_num [A], by norm_num [B]⟩

private lemma baseTwo : cover (2 : ℚ) :=
  ⟨1, 1, 1, 1, Or.inr one_ne_zero, by norm_num [A], by norm_num [B]⟩

private lemma unitRed {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    IsUnit x ↔ PadicInt.toZMod x ≠ 0 := by
  change _ ↔ x ∉ RingHom.ker PadicInt.toZMod
  rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]; exact not_not.symm

private lemma distinct {p : ℕ} [hp : Fact p.Prime] (p2 : p ≠ 2) (x z : ℤ_[p])
    (pr : IsUnit x ∨ IsUnit z) : IsUnit (A x z) ∨ IsUnit (B x z) := by
  let π : ℤ_[p] →+* ZMod p := PadicInt.toZMod; simp only [unitRed] at pr ⊢; by_contra! h
  obtain ⟨a, b⟩ := h; change π (x ^ 2 + z ^ 2) = 0 at a
  change π (x ^ 4 + z ^ 4) = 0 at b; rw [map_add, map_pow, map_pow] at a b
  have ne : (2 : ZMod p) ≠ 0 := fun e =>
    p2
      ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 p).mp e))
  have van : (2 : ZMod p) * (π z) ^ 4 = 0 := by
    linear_combination b - ((π x) ^ 2 - (π z) ^ 2) * a
  have zz := (mul_eq_zero.mp van).resolve_left ne; have ze : π z = 0 := by simpa using zz
  rw [ze] at a; have xe : π x = 0 := by simpa using a
  exact pr.elim (fun n => n xe) (fun n => n ze)

private lemma unitVal {p : ℕ} [hp : Fact p.Prime] {a : ℤ_[p]} (u : IsUnit a) :
    Padic.valuation (a : ℚ_[p]) = 0 := by
  have e := PadicInt.isUnit_iff.mp u
  change ‖(a : ℚ_[p])‖ = 1 at e
  rw [Padic.norm_eq_zpow_neg_valuation (PadicInt.coe_ne_zero.mpr u.ne_zero), ←
    zpow_zero (p : ℝ)] at e
  have h :=
    zpow_right_injective₀ (by exact_mod_cast hp.out.pos : (0 : ℝ) < p)
      (by exact_mod_cast hp.out.ne_one) e
  omega

private lemma normalize {p : ℕ} [Fact p.Prime] {x w : ℚ_[p]} (nz : x ≠ 0 ∨ w ≠ 0) :
    ∃ c : ℚ_[p],
      c ≠ 0 ∧
        ∃ a b : ℤ_[p],
          (a : ℚ_[p]) = c * x ∧ (b : ℚ_[p]) = c * w ∧ (IsUnit a ∨ IsUnit b) := by
  by_cases h : ‖x‖ ≤ ‖w‖
  · have n : w ≠ 0 := by
      rintro rfl; have zero : x = 0 := by simpa using h
      exact nz.elim (fun n => n zero) (fun n => n rfl)
    have s : ‖w⁻¹ * x‖ ≤ 1 := by
      rw [norm_mul, norm_inv, inv_mul_eq_div]
      exact (div_le_one (norm_pos_iff.mpr n)).mpr h
    exact
      ⟨w⁻¹, inv_ne_zero n, ⟨_, s⟩, 1, rfl, (inv_mul_cancel₀ n).symm, Or.inr isUnit_one⟩
  · have n : x ≠ 0 := by rintro rfl; simp at h
    have s : ‖x⁻¹ * w‖ ≤ 1 := by
      rw [norm_mul, norm_inv, inv_mul_eq_div]
      exact (div_le_one (norm_pos_iff.mpr n)).mpr (le_of_not_ge h)
    exact
      ⟨x⁻¹, inv_ne_zero n, 1, ⟨_, s⟩, (inv_mul_cancel₀ n).symm, rfl, Or.inl isUnit_one⟩

private lemma oddParity (p : ℕ) [hp : Fact p.Prime] (p2 : p ≠ 2) {c : ℚ} (cn : c ≠ 0)
    (h : cover (c : ℚ_[p])) : Even (padicValRat p c) := by
  obtain ⟨x, z, u, v, n, h1, h2⟩ := h; obtain ⟨k, kn, a, b, ha, hb, pr⟩ := normalize n
  have eqA : (c : ℚ_[p]) * (k * u) ^ 2 = ((A a b : ℤ_[p]) : ℚ_[p]) := by
    change _ = (a : ℚ_[p]) ^ 2 + (b : ℚ_[p]) ^ 2; rw [ha, hb]; dsimp [A] at h1
    linear_combination k ^ 2 * h1
  have eqB : (c : ℚ_[p]) * (k ^ 2 * v) ^ 2 = ((B a b : ℤ_[p]) : ℚ_[p]) := by
    change _ = (a : ℚ_[p]) ^ 4 + (b : ℚ_[p]) ^ 4; rw [ha, hb]; dsimp [B] at h2
    linear_combination k ^ 4 * h2
  have parity {t : ℚ_[p]} {a : ℤ_[p]} (s : IsUnit a)
    (e : (c : ℚ_[p]) * t ^ 2 = (a : ℚ_[p])) : Even (padicValRat p c) := by
    have ne : t ≠ 0 := by
      intro h; rw [h, zero_pow (by decide : 2 ≠ 0), mul_zero] at e
      exact PadicInt.coe_ne_zero.mpr s.ne_zero e.symm
    have val := congrArg Padic.valuation e
    rw [Padic.valuation_mul (by exact_mod_cast cn) (pow_ne_zero _ ne),
      Padic.valuation_ratCast, Padic.valuation_pow, unitVal s] at val
    refine ⟨-t.valuation, ?_⟩; omega
  exact (distinct p2 a b pr).elim (fun h => parity h eqA) (fun h => parity h eqB)

private lemma twistClass (c : ℚ) (cn : c ≠ 0) :
    allLocal c ↔ IsSquare c ∨ ∃ t : ℚ, c = 2 * t ^ 2 := by
  constructor
  · rintro ⟨real, loc⟩; obtain ⟨x, z, u, v, n, h, _⟩ := real
    have pos : 0 ≤ c := by
      have s : 0 < x ^ 2 + z ^ 2 := by
        rcases n with n | n <;> nlinarith [sq_nonneg x, sq_nonneg z, sq_pos_of_ne_zero n]
      dsimp [A] at h; by_contra! neg
      nlinarith [mul_nonpos_of_nonpos_of_nonneg
          (show (c : ℝ) ≤ 0 by exact_mod_cast neg.le) (sq_nonneg u)]
    have odd (p : ℕ) (hp : p.Prime) (ne : p ≠ 2) : Even (padicValRat p c) := by
      let _reciprocalOddPrime : Fact p.Prime := ⟨hp⟩; exact oddParity p ne cn (loc p)
    by_cases two : Even (padicValRat 2 c)
    · exact
        Or.inl
          (Rat.isSquare_iff_even_factorization.mpr
            ⟨pos, fun p hp => by
              by_cases eq : p = 2
              · exact eq ▸ two
              · exact odd p hp eq⟩)
    · have sq : IsSquare (c / 2) := by
        apply Rat.isSquare_iff_even_factorization.mpr; refine ⟨by positivity, ?_⟩
        intro p hp; let _reciprocalParityPrime : Fact p.Prime := ⟨hp⟩
        rw [padicValRat.div cn (by norm_num : (2 : ℚ) ≠ 0)]; by_cases eq : p = 2
        · subst p
          rw [show padicValRat 2 2 = 1 from padicValRat.self (by decide : 1 < 2)]
          exact
            ⟨(padicValRat 2 c) / 2, by
              rcases Int.emod_two_eq (padicValRat 2 c) with z | z <;>
                simp_all [Int.even_iff]
              omega⟩
        · have n : ¬(p : ℤ) ∣ 2 := fun h =>
            eq ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast h))
          rw [show padicValRat p 2 = 0 from by
              change padicValRat p ((2 : ℤ) : ℚ) = 0
              rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd n]; rfl,
            sub_zero]
          exact odd p hp eq
      obtain ⟨t, ht⟩ := sq; exact Or.inr ⟨t, by linear_combination 2 * ht⟩
  · intro cls; apply rationalLocal; rcases cls with ⟨t, eq⟩ | ⟨t, eq⟩
    · have ne : t ≠ 0 := by intro z; rw [z, mul_zero] at eq; exact cn eq
      convert existsRep ne baseOne using 1; rw [eq, sq, one_mul]
    · have ne : t ≠ 0 := by
        intro z; rw [z, zero_pow (by decide : 2 ≠ 0), mul_zero] at eq
        exact cn eq
      exact eq ▸ existsRep ne baseTwo

private abbrev Y (c : ℚ) :=
  Sum { xy : ℚ × ℚ // c * xy.2 ^ 2 = xy.1 ^ 4 + 1 } { v : ℚ // c * v ^ 2 = 1 }

private def onePts : Fin 4 → Y 1 :=
  ![Sum.inl ⟨(0, 1), by norm_num⟩, Sum.inl ⟨(0, -1), by norm_num⟩,
    Sum.inr ⟨1, by norm_num⟩, Sum.inr ⟨-1, by norm_num⟩]

private def twoPts : Fin 4 → Y 2 :=
  ![Sum.inl ⟨(1, 1), by norm_num⟩, Sum.inl ⟨(1, -1), by norm_num⟩,
    Sum.inl ⟨(-1, 1), by norm_num⟩, Sum.inl ⟨(-1, -1), by norm_num⟩]

private lemma quarticX (c : ℚ) (cs : c = 1 ∨ c = 2) (card : Nat.card (Y c) = 4) (x t : ℚ)
    (eq : c * t ^ 2 = x ^ 4 + 1) : x = 0 ∨ x = 1 ∨ x = -1 := by
  have _reciprocalQuarticFinite : Finite (Y c) := Nat.finite_of_card_ne_zero (by omega)
  rcases cs with rfl | rfl
  · have inj : Function.Injective onePts := by
      intro i j
      fin_cases i <;> fin_cases j <;> decide
    have onto := inj.bijective_of_nat_card_le (by rw [Nat.card_fin, card])
    obtain ⟨i, h⟩ := onto.2 (Sum.inl ⟨(x, t), eq⟩)
    fin_cases i <;> simp [onePts] at h <;> tauto
  · have inj : Function.Injective twoPts := by
      intro i j
      fin_cases i <;> fin_cases j <;> decide
    have onto := inj.bijective_of_nat_card_le (by rw [Nat.card_fin, card])
    obtain ⟨i, h⟩ := onto.2 (Sum.inl ⟨(x, t), eq⟩)
    fin_cases i <;> simp [twoPts] at h <;> tauto

private abbrev sextic (x y : ℚ) :=
  y ^ 2 = (x ^ 2 + 1) * (x ^ 4 + 1)

private lemma rationalPoints (n1 : Nat.card (Y 1) = 4) (n2 : Nat.card (Y 2) = 4)
    (x y : ℚ) :
    sextic x y ↔ (x = 0 ∧ (y = 1 ∨ y = -1)) ∨ ((x = 1 ∨ x = -1) ∧ (y = 2 ∨ y = -2)) := by
  constructor
  · intro h; let c := x ^ 4 + 1; have pos : 0 < c := by dsimp [c]; positivity
    have lift : cover c :=
      ⟨x, 1, y / c, 1, Or.inr one_ne_zero, by
        dsimp [A]; field_simp; dsimp [sextic] at h
        dsimp [c]; linear_combination h, by simp [B, c]⟩
    obtain h1 | h2 := (twistClass c pos.ne').mp (rationalLocal lift)
    · obtain ⟨t, ht⟩ := h1
      have X :=
        quarticX 1 (Or.inl rfl) n1 x t (by change 1 * t ^ 2 = c; rw [ht, sq, one_mul])
      rcases X with rfl | rfl | rfl <;> norm_num [sextic] at h ⊢ <;>
        exact sq_eq_sq_iff_eq_or_eq_neg.mp (by convert h using 1; norm_num)
    · obtain ⟨t, ht⟩ := h2; have X := quarticX 2 (Or.inr rfl) n2 x t ht.symm
      rcases X with rfl | rfl | rfl <;> norm_num [sextic] at h ⊢ <;>
        exact sq_eq_sq_iff_eq_or_eq_neg.mp (by convert h using 1; norm_num)
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩) <;> norm_num [sextic]

private abbrev Model :=
  Sum { v : ℚ × ℚ // sextic v.1 v.2 } { s : ℚ // s ^ 2 = 1 }

private def listPoints : Fin 8 → Model :=
  ![Sum.inl ⟨(0, 1), by norm_num [sextic]⟩, Sum.inl ⟨(0, -1), by norm_num [sextic]⟩,
    Sum.inl ⟨(1, 2), by norm_num [sextic]⟩, Sum.inl ⟨(1, -2), by norm_num [sextic]⟩,
    Sum.inl ⟨(-1, 2), by norm_num [sextic]⟩, Sum.inl ⟨(-1, -2), by norm_num [sextic]⟩,
    Sum.inr ⟨1, by norm_num⟩, Sum.inr ⟨-1, by norm_num⟩]

private lemma countEight (n1 : Nat.card (Y 1) = 4) (n2 : Nat.card (Y 2) = 4) :
    Nat.card Model = 8 := by
  have inj : Function.Injective listPoints := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have sur : Function.Surjective listPoints := by
    rintro (⟨⟨x, y⟩, h⟩ | ⟨s, h⟩)
    · rcases (rationalPoints n1 n2 x y).mp h with
          (⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩) <;>
        first
        | exact ⟨0, rfl⟩
        | exact ⟨1, rfl⟩
        | exact ⟨2, rfl⟩
        | exact ⟨3, rfl⟩
        | exact ⟨4, rfl⟩
        | exact ⟨5, rfl⟩
    · rcases sq_eq_one_iff.mp h with rfl | rfl
      · exact ⟨6, rfl⟩
      · exact ⟨7, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨inj, sur⟩), Nat.card_fin]

/-- **Two twists and eight points on a reciprocal genus-two curve.** On the curve
$y^2=(x^2+1)(x^4+1)$ consider the simultaneous twists $cU^2=X^2+Z^2$ and
$cV^2=X^4+Z^4$, with $(X,Z)$ not both zero; the covering map has $Y=cUV$.
For nonzero rational $c$, the twist has a real point and a point over every $p$-adic
field if and only if $c$ is a square or twice a square. These are distinct classes,
and each surviving twist already has a rational point. At an odd prime, after
primitive normalization, the two right sides cannot both vanish in the residue
field. Hence the valuation of $c$ is even at every odd prime, even for points on
the branch locus. The sign is determined at the real place.

For the point count take as input that each of the smooth projective quartics
$cw^2=x^4+1$ for $c=1,2$ has four rational points: this is the consequence of the
genus-one identifications, rank zero and torsion of order four used in the book.
Use the smooth completion, whose infinity chart has $s^2=1$. The affine points
are $(0,\pm1)$ and $(\pm1,\pm2)$, giving eight points with the two at infinity.

Source: Bjorn Poonen, [*Rational Points on Varieties*](https://math.mit.edu/~poonen/papers/Qpoints.pdf),
§8.3, equation (8.3.1) and §8.3.1, pp. 236–238. The local square-class computation
also treats primes dividing a numerator or denominator. -/
public theorem reciprocal_sextic_descent_two_twists_and_eight_points :
    let T {K : Type} [Field K] (c : K) :=
      ∃ x z u v : K,
        (x ≠ 0 ∨ z ≠ 0) ∧ c * u ^ 2 = x ^ 2 + z ^ 2 ∧ c * v ^ 2 = x ^ 4 + z ^ 4
    let L (c : ℚ) := T (c : ℝ) ∧ ∀ p : ℕ, [Fact p.Prime] → T (c : ℚ_[p])
    let Y (c : ℚ) :=
      Sum { v : ℚ × ℚ // c * v.2 ^ 2 = v.1 ^ 4 + 1 } { v : ℚ // c * v ^ 2 = 1 }
    (∀ c : ℚ, c ≠ 0 → (L c ↔ IsSquare c ∨ ∃ t : ℚ, c = 2 * t ^ 2) ∧ (L c ↔ T c)) ∧
      ¬IsSquare (2 : ℚ) ∧
        (∀ (K : Type) [Field K] (c x z u v : K),
            c * u ^ 2 = x ^ 2 + z ^ 2 →
              c * v ^ 2 = x ^ 4 + z ^ 4 →
                (c * u * v) ^ 2 = (x ^ 2 + z ^ 2) * (x ^ 4 + z ^ 4)) ∧
          (Nat.card (Y 1) = 4 →
            Nat.card (Y 2) = 4 →
              (∀ x y : ℚ,
                  y ^ 2 = (x ^ 2 + 1) * (x ^ 4 + 1) ↔
                    (x = 0 ∧ (y = 1 ∨ y = -1)) ∨ ((x = 1 ∨ x = -1) ∧ (y = 2 ∨ y = -2))) ∧
                Nat.card
                    (Sum { v : ℚ × ℚ // v.2 ^ 2 = (v.1 ^ 2 + 1) * (v.1 ^ 4 + 1) }
                      { s : ℚ // s ^ 2 = 1 }) =
                  8) := by
  intro T L Y
  refine
    ⟨?_, fun h => (by decide +kernel : ¬IsSquare (2 : ℕ)) (Rat.isSquare_natCast_iff.mp h),
      ?_, fun n m => ⟨rationalPoints n m, countEight n m⟩⟩
  · intro c cn; refine ⟨twistClass c cn, ?_, rationalLocal⟩; intro h
    rcases (twistClass c cn).mp h with ⟨t, r⟩ | ⟨t, r⟩
    · have ne : t ≠ 0 := by intro e; rw [e, mul_zero] at r; exact cn r
      convert existsRep ne baseOne using 1; rw [r, sq, one_mul]
    · have ne : t ≠ 0 := by
        intro e; rw [e, zero_pow (by decide : 2 ≠ 0), mul_zero] at r
        exact cn r
      exact r ▸ existsRep ne baseTwo
  · intro K _ c x z u v a b; rw [← a, ← b]; ring


end HyperellipticCurve
