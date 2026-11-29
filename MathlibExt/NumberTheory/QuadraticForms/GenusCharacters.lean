/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Genera
public import MathlibExt.NumberTheory.QuadraticForms.GenusCharacterPrimes
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Gauss's genus characters

For a fundamental discriminant $D$ and a prime $p \mid D$, the genus character $\chi_p$ of an
integer $r$ prime to $D$ is the Legendre symbol $(r/p)$ for odd $p$, and for $p = 2$ one of
$\xi(r) = (-1/r)$, $\eta(r) = (2/r)$, $\xi\eta(r) = (-2/r)$ according to $D/4 \bmod 8$
(`MetaMathlibExt.genusChar`). On the values prime to $D$ of a primitive form of discriminant $D$
each character is constant (`MetaMathlibExt.genusChar_eq_of_values`), which defines the genus
characters of a class (`BinaryQuadraticForm.FormClass.genusCharacter`). For a negative fundamental
discriminant, two positive definite classes are in the same genus, that is, properly equivalent
over $\mathbb{Q}$, exactly when all their genus characters agree
(`BinaryQuadraticForm.FormClass.sameGenus_iff_genusCharacter_eq`): Knapp's genus is Gauss's genus.

The representative lemma for form classes and the aligned-representative proof that a product of
represented values is a value of the product class
(`BinaryQuadraticForm.FormClass.mul_mem_intValues`) are adapted from the private `exists_eq_mk`
and from `BinaryQuadraticForm.FormClass.mul_mem_ratValues` in
`MathlibExt.NumberTheory.QuadraticForms.Genera`.
-/

set_option autoImplicit false

@[expose] public section

namespace MetaMathlibExt

open BinaryQuadraticForm

/-- **Genus characters of an integer.** For a discriminant $D$, a prime $p$ and an integer $r$:
`genusCharTwo D r` if $p = 2$, and the Jacobi symbol $(r/p)$ otherwise.

Source: Anthony W. Knapp, *Advanced Algebra*, digital second edition, 2016, Chapter I, the genus
characters defined before Problem 35, p. 74: "$\left(\frac{r}{p}\right)$ for each odd prime
$p > 0$ dividing $D$, as well as the indicated one of the following for $p = 2$ if $D$ is even". -/
def genusChar (D : ℤ) (p : ℕ) (r : ℤ) : ℤ := if p = 2 then genusCharTwo D r else jacobiSym r p

/-- The genus characters of integers are multiplicative. -/
theorem genusChar_mul (D : ℤ) (p : ℕ) (r s : ℤ) :
    genusChar D p (r * s) = genusChar D p r * genusChar D p s := by
  unfold genusChar genusCharTwo
  split_ifs <;> simp [jacobiSym.mul_left, map_mul]

/-- The genus characters of $1$ are $1$. -/
theorem genusChar_one (D : ℤ) (p : ℕ) : genusChar D p 1 = 1 := by
  unfold genusChar genusCharTwo
  split_ifs <;> simp [jacobiSym.one_left]

private theorem gcd_natCast_eq_one {p : ℕ} (hp : p.Prime) {z : ℤ} (h : ¬ (p : ℤ) ∣ z) :
    z.gcd p = 1 := by
  have h' : ¬ p ∣ z.natAbs := fun hd => h (Int.natCast_dvd.2 hd)
  change z.natAbs.gcd (p : ℤ).natAbs = 1
  rw [Int.natAbs_natCast]
  exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 h')

private theorem jacobiSym_eq_of_sq_congr {p : ℕ} (hp : p.Prime) {w r r' U U' : ℤ}
    (hw : ¬ (p : ℤ) ∣ w) (hr : ¬ (p : ℤ) ∣ r) (hr' : ¬ (p : ℤ) ∣ r')
    (hU : (p : ℤ) ∣ 4 * w * r - U ^ 2) (hU' : (p : ℤ) ∣ 4 * w * r' - U' ^ 2)
    (hp2 : p ≠ 2) : jacobiSym r p = jacobiSym r' p := by
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have h4 : ¬ (p : ℤ) ∣ 4 := by
    intro hd
    have : p ∣ 4 := Int.natCast_dvd_natCast.1 hd
    have h2 : p ∣ 2 ^ 2 := by norm_num; exact this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h2))
  have hcong : (4 * w) ^ 2 * (r * r') ≡ (U * U') ^ 2 [ZMOD p] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    have : (4 * w) ^ 2 * (r * r') - (U * U') ^ 2 =
        (4 * w * r - U ^ 2) * (4 * w * r') + U ^ 2 * (4 * w * r' - U' ^ 2) := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left hU _) (dvd_mul_of_dvd_right hU' _)
  have hnd : ¬ (p : ℤ) ∣ (4 * w) ^ 2 * (r * r') := by
    intro hd
    rcases hpp.dvd_or_dvd hd with h1 | h1
    · rcases hpp.dvd_or_dvd (hpp.dvd_of_dvd_pow h1) with h2 | h2
      · exact h4 h2
      · exact hw h2
    · rcases hpp.dvd_or_dvd h1 with h2 | h2
      · exact hr h2
      · exact hr' h2
  have hnd' : ¬ (p : ℤ) ∣ U * U' := by
    intro hd
    apply hnd
    have := (Int.ModEq.dvd hcong.symm)
    have h2 : (p : ℤ) ∣ (U * U') ^ 2 := dvd_pow hd two_ne_zero
    have := dvd_add this h2
    rwa [sub_add_cancel] at this
  have hJ : jacobiSym ((4 * w) ^ 2 * (r * r')) p = 1 := by
    rw [jacobiSym.mod_left, hcong, ← jacobiSym.mod_left]
    exact jacobiSym.sq_one' (gcd_natCast_eq_one hp hnd')
  have h4w : ¬ (p : ℤ) ∣ 4 * w := fun hd => (hpp.dvd_or_dvd hd).elim h4 hw
  rw [jacobiSym.mul_left, jacobiSym.sq_one' (gcd_natCast_eq_one hp h4w), one_mul,
    jacobiSym.mul_left] at hJ
  rcases jacobiSym.eq_one_or_neg_one (gcd_natCast_eq_one hp hr) with h | h <;>
    rw [h] at hJ ⊢ <;> linarith


private theorem not_dvd_of_primitive {p : ℤ} (hp : ¬ IsUnit p) {a b c : ℤ}
    (hprim : Int.gcd (Int.gcd a b : ℤ) c = 1) (ha : p ∣ a) (hb : p ∣ b) (hc : p ∣ c) : False := by
  have h1 : p ∣ (Int.gcd (Int.gcd a b : ℤ) c : ℤ) :=
    Int.dvd_coe_gcd (Int.dvd_coe_gcd ha hb) hc
  rw [hprim, Nat.cast_one] at h1
  exact hp (isUnit_of_dvd_one h1)

/-- **The odd genus characters are constant on the values of a form.** Let $p$ be an odd prime
dividing the discriminant $D$ of a primitive form $f = (a, b, c)$. Then all the values of $f$ at
integer points that are prime to $p$ have the same Legendre symbol modulo $p$.

Source: Anthony W. Knapp, *Advanced Algebra*, digital second edition, 2016, Chapter I,
Problem 35, p. 74 ("the genus characters are independent of the residue $r$"), with
Problem 32(a), p. 73; here by the identities $4a f(x, y) = (2ax + by)^2 - D y^2$ and
$4c f(x, y) = (2cy + bx)^2 - D x^2$. -/
theorem jacobiSym_eq_of_values {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {a b c : ℤ}
    (hpD : (p : ℤ) ∣ discrim a b c) (hprim : Int.gcd (Int.gcd a b : ℤ) c = 1) {x y x' y' : ℤ}
    (hr : ¬ (p : ℤ) ∣ a * x ^ 2 + b * x * y + c * y ^ 2)
    (hr' : ¬ (p : ℤ) ∣ a * x' ^ 2 + b * x' * y' + c * y' ^ 2) :
    jacobiSym (a * x ^ 2 + b * x * y + c * y ^ 2) p =
      jacobiSym (a * x' ^ 2 + b * x' * y' + c * y' ^ 2) p := by
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  by_cases ha : (p : ℤ) ∣ a
  · have hc : ¬ (p : ℤ) ∣ c := by
      intro hc
      have hb2 : (p : ℤ) ∣ b ^ 2 := by
        have : b ^ 2 = discrim a b c + 4 * a * c := by simp only [discrim]; ring
        rw [this]
        exact dvd_add hpD (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha _) _)
      exact not_dvd_of_primitive hpp.not_isUnit hprim ha (hpp.dvd_of_dvd_pow hb2) hc
    refine jacobiSym_eq_of_sq_congr hp hc hr hr' (U := 2 * c * y + b * x)
      (U' := 2 * c * y' + b * x') ?_ ?_ hp2
    · have : 4 * c * (a * x ^ 2 + b * x * y + c * y ^ 2) - (2 * c * y + b * x) ^ 2 =
          -(discrim a b c * x ^ 2) := by simp only [discrim]; ring
      rw [this]; exact (dvd_mul_of_dvd_left hpD _).neg_right
    · have : 4 * c * (a * x' ^ 2 + b * x' * y' + c * y' ^ 2) - (2 * c * y' + b * x') ^ 2 =
          -(discrim a b c * x' ^ 2) := by simp only [discrim]; ring
      rw [this]; exact (dvd_mul_of_dvd_left hpD _).neg_right
  · refine jacobiSym_eq_of_sq_congr hp ha hr hr' (U := 2 * a * x + b * y)
      (U' := 2 * a * x' + b * y') ?_ ?_ hp2
    · have : 4 * a * (a * x ^ 2 + b * x * y + c * y ^ 2) - (2 * a * x + b * y) ^ 2 =
          -(discrim a b c * y ^ 2) := by simp only [discrim]; ring
      rw [this]; exact (dvd_mul_of_dvd_left hpD _).neg_right
    · have : 4 * a * (a * x' ^ 2 + b * x' * y' + c * y' ^ 2) - (2 * a * x' + b * y') ^ 2 =
          -(discrim a b c * y' ^ 2) := by simp only [discrim]; ring
      rw [this]; exact (dvd_mul_of_dvd_left hpD _).neg_right

private theorem chi4_sq_sub_three : ∀ u v : ZMod 4, ZMod.χ₄ (u ^ 2 - 3 * v ^ 2) ≠ -1 := by
  decide

private theorem chi8_sq_sub_two : ∀ u v : ZMod 8, ZMod.χ₈ (u ^ 2 - 2 * v ^ 2) ≠ -1 := by
  decide

private theorem chi8'_sq_sub_six : ∀ u v : ZMod 8, ZMod.χ₈' (u ^ 2 - 6 * v ^ 2) ≠ -1 := by
  decide

/-- For an even fundamental discriminant $4m$, the $2$-adic genus character is $1$ on the odd
integers $U^2 - mV^2$. -/
private theorem genusCharTwo_sq_sub {m U V : ℤ} (hm : m % 4 = 2 ∨ m % 4 = 3)
    (hodd : (U ^ 2 - m * V ^ 2) % 2 = 1) : genusCharTwo (4 * m) (U ^ 2 - m * V ^ 2) = 1 := by
  have hdiv : 4 * m / 4 = m := by omega
  unfold genusCharTwo
  rw [hdiv]
  rcases hm with hm | hm
  · have h8 : m % 8 = 2 ∨ m % 8 = 6 := by omega
    have hn3 : ¬ (4 * m % 4 = 0 ∧ m % 4 = 3) := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hn3)]
    rcases h8 with h8 | h8
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, h8⟩)]
      have hc : ((m : ℤ) : ZMod 8) = 2 := by
        rw [← ZMod.intCast_mod, show m % (8 : ℕ) = 2 by exact_mod_cast h8]; rfl
      have hne := chi8_sq_sub_two (U : ZMod 8) (V : ZMod 8)
      rw [← hc] at hne
      have hval := ZMod.χ₈_int_eq_if_mod_eight (U ^ 2 - m * V ^ 2)
      push_cast at hval ⊢
      rw [hval] at hne ⊢
      split_ifs at hne ⊢ <;> first | rfl | omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, h8⟩)]
      have hc : ((m : ℤ) : ZMod 8) = 6 := by
        rw [← ZMod.intCast_mod, show m % (8 : ℕ) = 6 by exact_mod_cast h8]; rfl
      have hne := chi8'_sq_sub_six (U : ZMod 8) (V : ZMod 8)
      rw [← hc] at hne
      have hval := ZMod.χ₈'_int_eq_if_mod_eight (U ^ 2 - m * V ^ 2)
      push_cast at hval ⊢
      rw [hval] at hne ⊢
      split_ifs at hne ⊢ <;> first | rfl | omega
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, hm⟩)]
    have hc : ((m : ℤ) : ZMod 4) = 3 := by
      rw [← ZMod.intCast_mod, show m % (4 : ℕ) = 3 by exact_mod_cast hm]; rfl
    have hne := chi4_sq_sub_three (U : ZMod 4) (V : ZMod 4)
    rw [← hc] at hne
    have hval := ZMod.χ₄_int_eq_if_mod_four (U ^ 2 - m * V ^ 2)
    push_cast at hval ⊢
    rw [hval] at hne ⊢
    split_ifs at hne ⊢ <;> first | rfl | omega


/-- The $2$-adic genus character is multiplicative. -/
theorem genusCharTwo_mul (D r s : ℤ) :
    genusCharTwo D (r * s) = genusCharTwo D r * genusCharTwo D s := by
  unfold genusCharTwo
  split_ifs <;> simp [map_mul]

/-- On odd integers the $2$-adic genus character takes the values $\pm 1$. -/
theorem genusCharTwo_eq_one_or_neg_one (D : ℤ) {r : ℤ} (hr : r % 2 = 1) :
    genusCharTwo D r = 1 ∨ genusCharTwo D r = -1 := by
  unfold genusCharTwo
  have h4 := ZMod.χ₄_int_eq_if_mod_four r
  have h8 := ZMod.χ₈_int_eq_if_mod_eight r
  have h8' := ZMod.χ₈'_int_eq_if_mod_eight r
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ r % 2 = 0))] at h4 h8 h8'
  split_ifs
  · rw [h4]; split_ifs <;> simp
  · rw [h8]; split_ifs <;> simp
  · rw [h8']; split_ifs <;> simp
  · simp

private theorem cancel_of_mul_eq_one {u v v' : ℤ} (h : u * v = 1) (h' : u * v' = 1) : v = v' := by
  have hu : u ≠ 0 := by rintro rfl; simp at h
  exact mul_left_cancel₀ hu (h.trans h'.symm)

/-- **The $2$-adic genus character is constant on the odd values of a form.** For a primitive form
$(a, b, c)$ of discriminant $4m$ with $m \equiv 2, 3 \pmod 4$, all its odd values at integer points
have the same $2$-adic genus character.

Source: Anthony W. Knapp, *Advanced Algebra*, digital second edition, 2016, Chapter I,
Problem 35, p. 74, with Problem 33, pp. 73–74; here by the identity
$a f(x, y) = (ax + b'y)^2 - m y^2$, $b = 2b'$, and its analogue with $c$. -/
theorem genusCharTwo_eq_of_values {m a b c : ℤ} (hm : m % 4 = 2 ∨ m % 4 = 3)
    (hD : discrim a b c = 4 * m) (hprim : Int.gcd (Int.gcd a b : ℤ) c = 1) {x y x' y' : ℤ}
    (hr : (a * x ^ 2 + b * x * y + c * y ^ 2) % 2 = 1)
    (hr' : (a * x' ^ 2 + b * x' * y' + c * y' ^ 2) % 2 = 1) :
    genusCharTwo (4 * m) (a * x ^ 2 + b * x * y + c * y ^ 2) =
      genusCharTwo (4 * m) (a * x' ^ 2 + b * x' * y' + c * y' ^ 2) := by
  obtain ⟨b', rfl⟩ : 2 ∣ b := by
    rcases Int.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k, by ring⟩
    · exfalso
      simp only [discrim] at hD
      have : (2 * k + 1) ^ 2 - 4 * a * c = 4 * (k ^ 2 + k - a * c) + 1 := by ring
      omega
  have hmb : m = b' ^ 2 - a * c := by simp only [discrim] at hD; linarith
  have hunit2 : ¬ IsUnit (2 : ℤ) := by rw [Int.isUnit_iff]; omega
  -- w is an odd one of a, c, with w f(x, y) = U^2 - m V^2
  obtain ⟨w, hw, hkey⟩ : ∃ w : ℤ, w % 2 = 1 ∧ ∀ x y : ℤ, ∃ U V : ℤ,
      w * (a * x ^ 2 + 2 * b' * x * y + c * y ^ 2) = U ^ 2 - m * V ^ 2 := by
    by_cases ha : a % 2 = 1
    · exact ⟨a, ha, fun x y => ⟨a * x + b' * y, y, by rw [hmb]; ring⟩⟩
    · have hc : c % 2 = 1 := by
        by_contra hc
        exact not_dvd_of_primitive hunit2 hprim (by omega) ⟨b', rfl⟩ (by omega)
      exact ⟨c, hc, fun x y => ⟨c * y + b' * x, x, by rw [hmb]; ring⟩⟩
  have hval : ∀ x y : ℤ, (a * x ^ 2 + 2 * b' * x * y + c * y ^ 2) % 2 = 1 →
      genusCharTwo (4 * m) w * genusCharTwo (4 * m) (a * x ^ 2 + 2 * b' * x * y + c * y ^ 2)
        = 1 := by
    intro x y hxy
    obtain ⟨U, V, hUV⟩ := hkey x y
    rw [← genusCharTwo_mul, hUV]
    refine genusCharTwo_sq_sub hm ?_
    rw [← hUV, Int.mul_emod, hw, hxy]; rfl
  exact cancel_of_mul_eq_one (hval x y hr) (hval x' y' hr')


private theorem not_dvd_of_isCoprime {p r D : ℤ} (hp : ¬ IsUnit p) (h : IsCoprime r D)
    (hD : p ∣ D) : ¬ p ∣ r := fun hr => hp (h.isUnit_of_dvd' hr hD)

/-- **The genus characters are constant on the values of a form.** For a fundamental discriminant
$D$, a prime $p \mid D$ and a primitive form $(a, b, c)$ of discriminant $D$, any two values of the
form at integer points that are prime to $D$ have the same genus character $\chi_p$.

Source: Anthony W. Knapp, *Advanced Algebra*, digital second edition, 2016, Chapter I,
Problem 35, p. 74: "the genus characters are independent of the residue $r$ modulo $D$ with
$\mathrm{GCD}(r, D) = 1$ such that $r$ is represented by the form". -/
theorem genusChar_eq_of_values {D : ℤ} (hf : IsFundamentalDiscriminant D) {a b c : ℤ}
    (hd : discrim a b c = D) (hprim : Int.gcd (Int.gcd a b : ℤ) c = 1) {p : ℕ}
    (hp : p ∈ D.natAbs.primeFactors) {x y x' y' : ℤ}
    (hr : IsCoprime (a * x ^ 2 + b * x * y + c * y ^ 2) D)
    (hr' : IsCoprime (a * x' ^ 2 + b * x' * y' + c * y' ^ 2) D) :
    genusChar D p (a * x ^ 2 + b * x * y + c * y ^ 2) =
      genusChar D p (a * x' ^ 2 + b * x' * y' + c * y' ^ 2) := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpD : (p : ℤ) ∣ D := Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp)
  have hpu : ¬ IsUnit (p : ℤ) := (Nat.prime_iff_prime_int.1 hpp).not_isUnit
  unfold genusChar
  split_ifs with h2
  · subst h2
    rcases hf with ⟨-, h1⟩ | ⟨m, rfl, -, hm⟩
    · exfalso; obtain ⟨k, hk⟩ := hpD; omega
    · have h2r := not_dvd_of_isCoprime hpu hr hpD
      have h2r' := not_dvd_of_isCoprime hpu hr' hpD
      exact genusCharTwo_eq_of_values hm hd hprim (by omega) (by omega)
  · exact jacobiSym_eq_of_values hpp h2 (hd ▸ hpD) hprim
      (not_dvd_of_isCoprime hpu hr hpD) (not_dvd_of_isCoprime hpu hr' hpD)

/-- For a prime factor $p$ of $|D|$ and an integer $r$ prime to $D$, the genus character
$\chi_p(r)$ is $\pm 1$. -/
theorem genusChar_eq_one_or_neg_one {D : ℤ} {p : ℕ}
    (hp : p ∈ D.natAbs.primeFactors) {r : ℤ} (hr : IsCoprime r D) :
    genusChar D p r = 1 ∨ genusChar D p r = -1 := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpD : (p : ℤ) ∣ D := Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp)
  have hpu : ¬ IsUnit (p : ℤ) := (Nat.prime_iff_prime_int.1 hpp).not_isUnit
  have hnd := not_dvd_of_isCoprime hpu hr hpD
  unfold genusChar
  split_ifs with h2
  · subst h2
    exact genusCharTwo_eq_one_or_neg_one D (by omega)
  · exact jacobiSym.eq_one_or_neg_one (gcd_natCast_eq_one hpp hnd)

end MetaMathlibExt

namespace BinaryQuadraticForm

namespace FormClass

open MetaMathlibExt

variable {D : ℤ}

private theorem values_subset {f g : ℤ × ℤ × ℤ} (h : ProperlyEquivalent f g) {v : ℤ}
    (hv : ∃ X Y : ℤ, g.1 * X ^ 2 + g.2.1 * X * Y + g.2.2 * Y ^ 2 = v) :
    ∃ X Y : ℤ, f.1 * X ^ 2 + f.2.1 * X * Y + f.2.2 * Y ^ 2 = v := by
  obtain ⟨p, q, r, s, -, rfl⟩ := properlyEquivalent_iff_exists.1 h
  obtain ⟨X, Y, rfl⟩ := hv
  exact ⟨p * X + q * Y, r * X + s * Y, by ring⟩

/-- The integer values of a class: the values at integer points of any of its forms. -/
def intValues (x : FormClass D) : Set ℤ :=
  Quotient.lift
    (fun f : PrimitiveForm D => {v : ℤ | ∃ X Y : ℤ, f.1.1 * X ^ 2 + f.1.2.1 * X * Y +
      f.1.2.2 * Y ^ 2 = v})
    (fun _ _ h => by
      ext v
      exact ⟨fun hv => values_subset (ProperlyEquivalent.symm h) hv,
        fun hv => values_subset h hv⟩) x

/-- The integer values of the class of $(a, b, c)$ are those of the form $(a, b, c)$. -/
theorem mem_intValues_mk {a b c : ℤ} {hd : discrim a b c = D}
    {hp : Int.gcd (Int.gcd a b : ℤ) c = 1} {v : ℤ} :
    v ∈ intValues (mk a b c hd hp) ↔ ∃ X Y : ℤ, a * X ^ 2 + b * X * Y + c * Y ^ 2 = v :=
  Iff.rfl

private theorem exists_eq_mk' (x : FormClass D) :
    ∃ (a b c : ℤ) (hd : discrim a b c = D) (hp : Int.gcd (Int.gcd a b : ℤ) c = 1),
      x = mk a b c hd hp := by
  induction x using Quotient.inductionOn with
  | h f =>
    obtain ⟨⟨a, b, c⟩, hd, hp⟩ := f
    exact ⟨a, b, c, hd, hp, rfl⟩

/-- Every class of discriminant $D \ne 0$ takes an integer value prime to $D$ (Knapp's
Lemma 1.10). -/
theorem exists_isCoprime_mem_intValues (hD : D ≠ 0) (x : FormClass D) :
    ∃ r ∈ intValues x, IsCoprime r D := by
  obtain ⟨a, b, c, hd, hp, rfl⟩ := exists_eq_mk' x
  obtain ⟨x₀, y₀, -, hg⟩ := exists_gcd_eq_one_value hp hD
  exact ⟨_, ⟨x₀, y₀, rfl⟩, (Int.isCoprime_iff_gcd_eq_one.2 hg).symm⟩

open Classical in
/-- **The genus characters of a class.** For a class $\mathcal{C}$ of discriminant $D$ and a
prime $p$, $\chi_p(\mathcal{C})$ is the genus character $\chi_p(r)$ of an integer value $r$ of
$\mathcal{C}$ prime to $D$ (`MetaMathlibExt.genusChar`), and $1$ if there is none. For a
fundamental $D$ and $p \mid D$ it does not depend on $r$
(`BinaryQuadraticForm.FormClass.genusCharacter_eq`).

Source: Anthony W. Knapp, *Advanced Algebra*, digital second edition, 2016, Chapter I, the
paragraph before Problem 35 and Problem 35, p. 74. -/
noncomputable def genusCharacter (x : FormClass D) (p : ℕ) : ℤ :=
  if h : ∃ r ∈ intValues x, IsCoprime r D then genusChar D p h.choose else 1

/-- For a fundamental discriminant $D$ and a prime factor $p$ of $|D|$, the genus character
$\chi_p$ of a class of discriminant $D$ is $\chi_p(r)$ for any integer value $r$ of the class prime
to $D$. The hypothesis $p \mid D$ is needed: $x^2 + y^2$, of discriminant $-4$, represents $1$ and
$5$, both prime to $-4$, but $\left(\frac{1}{3}\right) = 1$ and $\left(\frac{5}{3}\right) = -1$,
and $3 \nmid 4$. -/
theorem genusCharacter_eq (hf : IsFundamentalDiscriminant D) {x : FormClass D} {r : ℤ}
    (hr : r ∈ intValues x) (hcop : IsCoprime r D) {p : ℕ} (hp : p ∈ D.natAbs.primeFactors) :
    genusCharacter x p = genusChar D p r := by
  have h : ∃ r ∈ intValues x, IsCoprime r D := ⟨r, hr, hcop⟩
  rw [genusCharacter, dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨hr₀, hcop₀⟩ := h.choose_spec
  obtain ⟨a, b, c, hd, hp', rfl⟩ := exists_eq_mk' x
  obtain ⟨X₀, Y₀, hX₀⟩ := hr₀
  obtain ⟨X, Y, rfl⟩ := hr
  rw [← hX₀] at hcop₀ ⊢
  exact genusChar_eq_of_values hf hd hp' hp hcop₀ hcop


/-- **Values of a product of classes.** For $D$ not a square, the product of an integer value of
$\mathcal{C}$ and one of $\mathcal{C}'$ is an integer value of $\mathcal{C}\mathcal{C}'$
(Knapp's composition identity, Proposition 1.9). -/
theorem mul_mem_intValues [Fact (¬ IsSquare D)] {x y : FormClass D} {v w : ℤ}
    (hv : v ∈ intValues x) (hw : w ∈ intValues y) : v * w ∈ intValues (x * y) := by
  obtain ⟨a, b, c, hd, hp, rfl⟩ := exists_eq_mk' x
  obtain ⟨a', b', c', hd', hp', rfl⟩ := exists_eq_mk' y
  obtain ⟨a₁, a₂, B, c₁, c₂, j, e₁, e₂, hj₁, hj₂, -, -, -⟩ :=
    exists_aligned (f₁ := (a, b, c)) (f₂ := (a', b', c')) hp hp'
      (by change ¬ IsSquare (discrim a b c); rw [hd]; exact Fact.out) (hd'.trans hd.symm)
      one_ne_zero
  have hd₁ : discrim a₁ B c₁ = D := e₁.discrim_eq.trans hd
  have hd₂ : discrim a₂ B c₂ = D := e₂.discrim_eq.trans hd'
  have hp₁ := e₁.gcd_eq_one hp
  have hp₂ := e₂.gcd_eq_one hp'
  obtain ⟨hpc, hdc, hid, -⟩ := composition_of_aligned hp₁ hp₂ hj₁ hj₂
  rw [(mk_eq_mk_iff.mpr e₁ : mk a b c hd hp = mk a₁ B c₁ hd₁ hp₁),
    (mk_eq_mk_iff.mpr e₂ : mk a' b' c' hd' hp' = mk a₂ B c₂ hd₂ hp₂),
    mk_mul_mk hj₁ hj₂ (hd := hdc.trans hd₁) (hp := hpc)] at *
  obtain ⟨X₁, Y₁, rfl⟩ := hv
  obtain ⟨X₂, Y₂, rfl⟩ := hw
  exact ⟨_, _, (hid X₁ Y₁ X₂ Y₂).symm⟩

variable [Fact (¬ IsSquare D)] [Fact (D % 4 = 0 ∨ D % 4 = 1)]

omit [Fact (D % 4 = 0 ∨ D % 4 = 1)] in
/-- **The genus characters are multiplicative.** For a fundamental discriminant $D$ (not a square),
a prime factor $p$ of $|D|$ and classes $\mathcal{C}$, $\mathcal{C}'$ of discriminant $D$,
$\chi_p(\mathcal{C}\mathcal{C}') = \chi_p(\mathcal{C})\,\chi_p(\mathcal{C}')$.

Source: Anthony W. Knapp, *Advanced Algebra*, digital second edition, 2016, Chapter I,
Problem 36, p. 75: "the genus characters respect the operation of multiplication of proper
equivalence classes of forms over $\mathbb{Z}$". -/
theorem genusCharacter_mul (hf : IsFundamentalDiscriminant D) (x y : FormClass D) {p : ℕ}
    (hp : p ∈ D.natAbs.primeFactors) :
    genusCharacter (x * y) p = genusCharacter x p * genusCharacter y p := by
  have hD0 : D ≠ 0 := by
    rintro rfl
    exact (Fact.out : ¬ IsSquare (0 : ℤ)) ⟨0, rfl⟩
  obtain ⟨r, hr, hrc⟩ := exists_isCoprime_mem_intValues hD0 x
  obtain ⟨t, ht, htc⟩ := exists_isCoprime_mem_intValues hD0 y
  rw [genusCharacter_eq hf hr hrc hp, genusCharacter_eq hf ht htc hp,
    genusCharacter_eq hf (mul_mem_intValues hr ht) (hrc.mul_left htc) hp, genusChar_mul]

omit [Fact (¬ IsSquare D)] in
/-- For a fundamental discriminant $D$ ($D \equiv 0, 1 \pmod 4$) and a prime factor $p$ of $|D|$,
the genus character $\chi_p$ of the identity class is $1$. -/
theorem genusCharacter_one (hf : IsFundamentalDiscriminant D) {p : ℕ}
    (hp : p ∈ D.natAbs.primeFactors) : genusCharacter (1 : FormClass D) p = 1 := by
  have h1 : (1 : ℤ) ∈ intValues (1 : FormClass D) := by
    rw [one_def]; exact ⟨1, 0, by ring⟩
  rw [genusCharacter_eq hf h1 isCoprime_one_left hp, genusChar_one]

omit [Fact (¬ IsSquare D)] [Fact (D % 4 = 0 ∨ D % 4 = 1)] in
/-- For a fundamental discriminant $D$ and a prime factor $p$ of $|D|$, the genus character
$\chi_p$ of every class of discriminant $D$ is $\pm 1$. -/
theorem genusCharacter_eq_one_or_neg_one (hf : IsFundamentalDiscriminant D) (x : FormClass D)
    {p : ℕ} (hp : p ∈ D.natAbs.primeFactors) :
    genusCharacter x p = 1 ∨ genusCharacter x p = -1 := by
  have hD0 : D ≠ 0 := by
    have := (Nat.mem_primeFactors.1 hp).2.2
    omega
  obtain ⟨r, hr, hrc⟩ := exists_isCoprime_mem_intValues hD0 x
  rw [genusCharacter_eq hf hr hrc hp]
  exact genusChar_eq_one_or_neg_one hp hrc

/-- `1` for `1` and `-1` otherwise, as a unit of `ℤ`. -/
def genusSignUnit (z : ℤ) : ℤˣ := if z = 1 then 1 else -1

private theorem genusSignUnit_mul {z w : ℤ} (hz : z = 1 ∨ z = -1) (hw : w = 1 ∨ w = -1) :
    genusSignUnit (z * w) = genusSignUnit z * genusSignUnit w := by
  rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;> decide

private theorem genusSignUnit_inj {z w : ℤ} (hz : z = 1 ∨ z = -1) (hw : w = 1 ∨ w = -1) :
    genusSignUnit z = genusSignUnit w ↔ z = w := by
  rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;> decide

/-- **The genus character homomorphism.** For a negative fundamental discriminant $D$, the map
sending a positive definite class to the family of its genus characters $\chi_p$, $p \mid D$, as
units of $\mathbb{Z}$, is a group homomorphism (Knapp, Chapter I, Problem 36, p. 75). -/
noncomputable def genusCharacterHom (hD : D < 0) (hf : IsFundamentalDiscriminant D) :
    posDefSubgroup D hD →* (D.natAbs.primeFactors → ℤˣ) where
  toFun x p := genusSignUnit (genusCharacter (x : FormClass D) p)
  map_one' := by
    funext p
    change genusSignUnit (genusCharacter (1 : FormClass D) p) = 1
    rw [genusCharacter_one hf p.2]; rfl
  map_mul' x y := by
    funext p
    change genusSignUnit (genusCharacter ((x : FormClass D) * (y : FormClass D)) p) =
      genusSignUnit (genusCharacter (x : FormClass D) p) *
        genusSignUnit (genusCharacter (y : FormClass D) p)
    rw [genusCharacter_mul hf _ _ p.2]
    exact genusSignUnit_mul (genusCharacter_eq_one_or_neg_one hf _ p.2)
      (genusCharacter_eq_one_or_neg_one hf _ p.2)

/-- For a negative fundamental discriminant $D$, two elements of the subgroup of positive definite
classes have the same image under the genus character homomorphism exactly when their genus
characters $\chi_p$ agree at every prime factor $p$ of $|D|$, the coordinates of the homomorphism.
-/
theorem genusCharacterHom_eq_iff (hD : D < 0) (hf : IsFundamentalDiscriminant D)
    (x y : posDefSubgroup D hD) :
    genusCharacterHom hD hf x = genusCharacterHom hD hf y ↔
      ∀ p ∈ D.natAbs.primeFactors, genusCharacter (x : FormClass D) p =
        genusCharacter (y : FormClass D) p := by
  constructor
  · intro h p hp
    have := congrFun h ⟨p, hp⟩
    change genusSignUnit _ = genusSignUnit _ at this
    exact (genusSignUnit_inj (genusCharacter_eq_one_or_neg_one hf _ hp)
      (genusCharacter_eq_one_or_neg_one hf _ hp)).1 this
  · intro h
    funext p
    change genusSignUnit _ = genusSignUnit _
    exact (genusSignUnit_inj (genusCharacter_eq_one_or_neg_one hf _ p.2)
      (genusCharacter_eq_one_or_neg_one hf _ p.2)).2 (h p p.2)

/-- For a negative fundamental discriminant $D$, the principal genus (the squares of classes),
intersected with the subgroup of positive definite classes, lies in the kernel of the genus
character homomorphism on that subgroup: squares have trivial characters at every prime factor of
$|D|$. -/
theorem principalGenus_le_ker_genusCharacterHom (hD : D < 0)
    (hf : IsFundamentalDiscriminant D) :
    (principalGenus D).subgroupOf (posDefSubgroup D hD) ≤ (genusCharacterHom hD hf).ker := by
  intro x hx
  rw [Subgroup.mem_subgroupOf, mem_principalGenus_iff hD hf] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  have hx' : x = ⟨y, hy⟩ * ⟨y, hy⟩ := Subtype.ext hxy
  rw [MonoidHom.mem_ker, hx', map_mul, ← pow_two]
  funext p
  exact Int.units_sq _


private theorem coe_genusSignUnit {z : ℤ} (hz : z = 1 ∨ z = -1) : (genusSignUnit z : ℤ) = z := by
  rcases hz with rfl | rfl <;> decide

/-- For a negative fundamental discriminant $D$, the coordinate of the genus character homomorphism
at a prime factor $p$ of $|D|$, as an integer, is the genus character $\chi_p$ of the class. -/
@[simp] theorem coe_genusCharacterHom_apply (hD : D < 0) (hf : IsFundamentalDiscriminant D)
    (x : posDefSubgroup D hD) (p : D.natAbs.primeFactors) :
    ((genusCharacterHom hD hf x p : ℤˣ) : ℤ) = genusCharacter (x : FormClass D) p :=
  coe_genusSignUnit (genusCharacter_eq_one_or_neg_one hf _ p.2)

private theorem genusSignUnit_coe (u : ℤˣ) : genusSignUnit (u : ℤ) = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

/-- The product of a family of signs indexed by the primes dividing $D$. -/
private noncomputable def signProd (D : ℤ) : (D.natAbs.primeFactors → ℤˣ) →* ℤˣ where
  toFun s := ∏ i, s i
  map_one' := by simp
  map_mul' s t := by simp [Finset.prod_mul_distrib]

omit [Fact (¬ IsSquare D)] [Fact (D % 4 = 0 ∨ D % 4 = 1)] in
private theorem nat_card_ker_signProd (hD : D ≠ 0) (h1 : D.natAbs ≠ 1) :
    Nat.card (signProd D).ker = 2 ^ (D.natAbs.primeFactors.card - 1) := by
  classical
  obtain ⟨i₀, hi₀⟩ : D.natAbs.primeFactors.Nonempty :=
    Nat.nonempty_primeFactors.2 (by omega)
  have hsurj : Function.Surjective (signProd D) := by
    intro u
    refine ⟨Pi.mulSingle ⟨i₀, hi₀⟩ u, ?_⟩
    change ∏ i, Pi.mulSingle (⟨i₀, hi₀⟩ : D.natAbs.primeFactors) u i = u
    rw [Finset.prod_pi_mulSingle', ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ _))]
  have hrange : Nat.card (signProd D).range = 2 := by
    rw [MonoidHom.range_eq_top.2 hsurj, Subgroup.card_top, Nat.card_eq_fintype_card,
      Fintype.card_units_int]
  have hG : Nat.card (D.natAbs.primeFactors → ℤˣ) = 2 ^ D.natAbs.primeFactors.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_units_int, Fintype.card_coe]
  have h := Subgroup.card_mul_index (signProd D).ker
  rw [Subgroup.index_ker, hrange, hG] at h
  have hn : 0 < D.natAbs.primeFactors.card := Finset.card_pos.2 ⟨i₀, hi₀⟩
  obtain ⟨n, hn'⟩ : ∃ n, D.natAbs.primeFactors.card = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hn).symm⟩
  rw [hn', pow_succ] at h
  rw [hn', Nat.add_sub_cancel]
  exact Nat.eq_of_mul_eq_mul_right two_pos h

/-- Every family of signs with product $1$ is the family of genus characters of a positive
definite class (Knapp, Chapter I, Problems 38 and 39, p. 75, through
`MetaMathlibExt.exists_prime_genusCharacters_discrim_eq`). -/
private theorem ker_signProd_le_range (hD : D < 0) (hf : IsFundamentalDiscriminant D) :
    (signProd D).ker ≤ (genusCharacterHom hD hf).range := by
  classical
  intro s hs
  rw [MonoidHom.mem_ker] at hs
  set t : ℕ → ℤ := fun p => if h : p ∈ D.natAbs.primeFactors then ((s ⟨p, h⟩ : ℤˣ) : ℤ) else 1
    with ht
  have htmem : ∀ p (h : p ∈ D.natAbs.primeFactors), t p = s ⟨p, h⟩ := fun p h => by
    simp only [ht, dite_eq_left_of_eq_true (eq_true h)]
  have hts : ∀ p ∈ D.natAbs.primeFactors, t p = 1 ∨ t p = -1 := by
    intro p hp
    rw [htmem p hp]
    rcases Int.units_eq_one_or (s ⟨p, hp⟩) with h | h <;> simp [h]
  have htprod : ∏ p ∈ D.natAbs.primeFactors, t p = 1 := by
    rw [← Finset.prod_attach]
    have : ∏ p ∈ D.natAbs.primeFactors.attach, t p = ((∏ i, s i : ℤˣ) : ℤ) := by
      rw [Units.coe_prod]
      exact Finset.prod_congr rfl (fun p _ => htmem p p.2)
    rw [this]
    change ((signProd D s : ℤˣ) : ℤ) = 1
    rw [hs]; rfl
  obtain ⟨q, hq, hcop, hjac, htwo, b, c, hd⟩ :=
    exists_prime_genusCharacters_discrim_eq hf t hts htprod
  have hp : Int.gcd (Int.gcd (q : ℤ) b : ℤ) c = 1 :=
    gcd_eq_one_of_isFundamentalDiscriminant (hd ▸ hf)
  have hqpos : (0 : ℤ) < q := by exact_mod_cast hq.pos
  refine ⟨⟨mk q b c hd hp, (mk_mem_posDefSubgroup hD).2 hqpos⟩, ?_⟩
  have hqv : (q : ℤ) ∈ intValues (mk (q : ℤ) b c hd hp) := ⟨1, 0, by ring⟩
  have hqc : IsCoprime (q : ℤ) D := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    change Nat.gcd q D.natAbs = 1
    exact Nat.Coprime.coprime_mul_left_right hcop
  funext i
  change genusSignUnit (genusCharacter (mk (q : ℤ) b c hd hp) i) = s i
  rw [genusCharacter_eq hf hqv hqc i.2, ← genusSignUnit_coe (s i), ← htmem i i.2]
  congr 1
  unfold genusChar
  split_ifs with h2
  · rw [h2]; exact htwo (h2 ▸ i.2)
  · exact hjac i i.2 h2

omit [Fact (¬ IsSquare D)] [Fact (D % 4 = 0 ∨ D % 4 = 1)] in
private theorem fundamental_ne_zero_ne_one (hD : D < 0) (hf : IsFundamentalDiscriminant D) :
    D ≠ 0 ∧ D.natAbs ≠ 1 := by
  refine ⟨by omega, fun h => ?_⟩
  have hD1 : D = -1 := by omega
  subst hD1
  rcases hf with ⟨-, h4⟩ | ⟨m, hm, -, -⟩ <;> omega

/-- **The kernel of the genus characters is the principal genus.** For a negative fundamental
discriminant $D$, a positive definite class has all its genus characters equal to $1$ exactly
when it lies in the principal genus. -/
theorem ker_genusCharacterHom (hD : D < 0) (hf : IsFundamentalDiscriminant D) :
    (genusCharacterHom hD hf).ker = (principalGenus D).subgroupOf (posDefSubgroup D hD) := by
  have : Finite (posDefSubgroup D hD) := finite_posDefSubgroup hD
  obtain ⟨hD0, hD1⟩ := fundamental_ne_zero_ne_one hD hf
  set Ψ := genusCharacterHom hD hf
  set P := (principalGenus D).subgroupOf (posDefSubgroup D hD)
  have hle := principalGenus_le_ker_genusCharacterHom hD hf
  have hP : P.index = 2 ^ (D.natAbs.primeFactors.card - 1) := nat_card_genera hD hf
  have hlow : 2 ^ (D.natAbs.primeFactors.card - 1) ≤ Ψ.ker.index := by
    rw [Subgroup.index_ker, ← nat_card_ker_signProd hD0 hD1]
    exact Subgroup.card_le_of_le (ker_signProd_le_range hD hf)
  have hdvd := Subgroup.index_dvd_of_le hle
  rw [hP] at hdvd
  have hidx : Ψ.ker.index = P.index :=
    le_antisymm (hP ▸ Nat.le_of_dvd (by positivity) hdvd) (hP ▸ hlow)
  have hcard : Nat.card Ψ.ker = Nat.card P := by
    have h1 := Subgroup.card_mul_index Ψ.ker
    have h2 := Subgroup.card_mul_index P
    rw [hidx] at h1
    have hpos : 0 < P.index := by rw [hP]; positivity
    exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
  exact (Subgroup.eq_of_le_of_card_ge hle hcard.le).symm

/-- **Gauss's genus characters determine the genus (Knapp, Problem 40).** For
a negative fundamental discriminant $D$, two positive definite classes of discriminant $D$ are in
the same genus, that is, their forms are properly equivalent over $\mathbb{Q}$, exactly when they
have the same genus characters $\chi_p$ for every prime $p \mid D$.

Source: Anthony W. Knapp, *Advanced Algebra*, digital second edition, 2016, Chapter I,
Problem 40, p. 75: the classes "relative to proper equivalence over $\mathbb{Q}$, i.e., genera"
and the classes "relative to similarity modulo $D$" (on which Problem 35 shows the genus
characters are defined) coincide; that the characters separate the genera comes from the counting
argument of Problems 37–40. This theorem compares genus characters, not similarity classes. The
proof here follows that count: the genus characters form a homomorphism whose kernel contains the
principal genus, the subgroup of squares (Knapp's Theorem 1.14), and whose image has at least
$2^{\omega(D) - 1}$ elements by Dirichlet's theorem (Problems 38–39), the number of genera. -/
theorem sameGenus_iff_genusCharacter_eq (hD : D < 0) (hf : IsFundamentalDiscriminant D)
    {x y : FormClass D} (hx : x ∈ posDefSubgroup D hD) (hy : y ∈ posDefSubgroup D hD) :
    SameGenus x y ↔ ∀ p ∈ D.natAbs.primeFactors, genusCharacter x p = genusCharacter y p := by
  set X : posDefSubgroup D hD := ⟨x, hx⟩
  set Y : posDefSubgroup D hD := ⟨y, hy⟩
  have e : x⁻¹ * y = ((X⁻¹ * Y : posDefSubgroup D hD) : FormClass D) := rfl
  rw [sameGenus_iff_inv_mul_mem, e, ← Subgroup.mem_subgroupOf, ← ker_genusCharacterHom hD hf,
    MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, genusCharacterHom_eq_iff]

/-- **The number of values of the genus characters.** For a negative fundamental discriminant
$D$, the genus characters take exactly $2^{\omega(D) - 1}$ distinct families of values on the
positive definite classes. -/
theorem nat_card_range_genusCharacterHom (hD : D < 0) (hf : IsFundamentalDiscriminant D) :
    Nat.card (genusCharacterHom hD hf).range = 2 ^ (D.natAbs.primeFactors.card - 1) := by
  rw [← Subgroup.index_ker, ker_genusCharacterHom]
  exact nat_card_genera hD hf

/-- **The product of the genus characters is $1$.** For a negative fundamental discriminant $D$
and a positive definite class, the product of its genus characters $\chi_p$ over the primes
$p \mid D$ is $1$.

Source: Anthony W. Knapp, *Advanced Algebra*, digital second edition, 2016, Chapter I,
Problem 37, p. 75: "The product of all $g + 1$ genus characters is $1$ in every case." Here it
follows by counting: the families with product $1$, $2^{\omega(D) - 1}$ of them, are all values
of the genus characters, which take exactly that many values. -/
theorem prod_genusCharacter_eq_one (hD : D < 0) (hf : IsFundamentalDiscriminant D)
    {x : FormClass D} (hx : x ∈ posDefSubgroup D hD) :
    ∏ p ∈ D.natAbs.primeFactors, genusCharacter x p = 1 := by
  obtain ⟨hD0, hD1⟩ := fundamental_ne_zero_ne_one hD hf
  have hle := ker_signProd_le_range hD hf
  have heq : (signProd D).ker = (genusCharacterHom hD hf).range :=
    Subgroup.eq_of_le_of_card_ge hle (by
      rw [nat_card_range_genusCharacterHom, nat_card_ker_signProd hD0 hD1])
  have hmem : genusCharacterHom hD hf ⟨x, hx⟩ ∈ (signProd D).ker := by
    rw [heq]; exact ⟨_, rfl⟩
  rw [MonoidHom.mem_ker] at hmem
  have h := congrArg (fun u : ℤˣ => (u : ℤ)) hmem
  change ((∏ i : D.natAbs.primeFactors, genusSignUnit (genusCharacter x i) : ℤˣ) : ℤ) = 1
    at h
  rw [Units.coe_prod] at h
  rw [← Finset.prod_attach, ← h]
  exact Finset.prod_congr rfl (fun p _ =>
    (coe_genusSignUnit (genusCharacter_eq_one_or_neg_one hf x p.2)).symm)


omit [Fact (¬ IsSquare D)] [Fact (D % 4 = 0 ∨ D % 4 = 1)] in
/-- **Gauss's genus of a form.** For a negative fundamental discriminant $D$, two positive
definite forms $(a, b, c)$ and $(a', b', c')$ of discriminant $D$ (automatically primitive) are
properly equivalent over $\mathbb{Q}$ exactly when, for any of their values $r$ and $r'$ at integer
points prime to $D$, the genus characters $\chi_p(r)$ and $\chi_p(r')$ agree for every prime
$p \mid D$.

Source: Anthony W. Knapp, *Advanced Algebra*, digital second edition, 2016, Chapter I,
Problem 40, p. 75, with the genus characters of Problem 35, p. 74. -/
theorem ratProperlyEquivalent_iff_genusChar_eq (hD : D < 0) (hf : IsFundamentalDiscriminant D)
    {a b c a' b' c' : ℤ} (hd : discrim a b c = D) (hd' : discrim a' b' c' = D) (ha : 0 < a)
    (ha' : 0 < a') {x y x' y' : ℤ} (hr : IsCoprime (a * x ^ 2 + b * x * y + c * y ^ 2) D)
    (hr' : IsCoprime (a' * x' ^ 2 + b' * x' * y' + c' * y' ^ 2) D) :
    RatProperlyEquivalent (toRat (a, b, c)) (toRat (a', b', c')) ↔
      ∀ p ∈ D.natAbs.primeFactors, genusChar D p (a * x ^ 2 + b * x * y + c * y ^ 2) =
        genusChar D p (a' * x' ^ 2 + b' * x' * y' + c' * y' ^ 2) := by
  have : Fact (¬ IsSquare D) := ⟨fun ⟨r, hr⟩ => by nlinarith [mul_self_nonneg r]⟩
  have : Fact (D % 4 = 0 ∨ D % 4 = 1) := ⟨by
    rcases hf with ⟨-, h⟩ | ⟨m, rfl, -, -⟩
    · exact Or.inr h
    · left; omega⟩
  have hp : Int.gcd (Int.gcd a b : ℤ) c = 1 := gcd_eq_one_of_isFundamentalDiscriminant (hd ▸ hf)
  have hp' : Int.gcd (Int.gcd a' b' : ℤ) c' = 1 :=
    gcd_eq_one_of_isFundamentalDiscriminant (hd' ▸ hf)
  rw [← sameGenus_mk_iff (hd := hd) (hp := hp) (hd' := hd') (hp' := hp'),
    sameGenus_iff_genusCharacter_eq hD hf ((mk_mem_posDefSubgroup hD).2 ha)
      ((mk_mem_posDefSubgroup hD).2 ha')]
  refine forall₂_congr fun p hpD => ?_
  rw [genusCharacter_eq hf (mem_intValues_mk.2 ⟨x, y, rfl⟩) hr hpD,
    genusCharacter_eq hf (mem_intValues_mk.2 ⟨x', y', rfl⟩) hr' hpD]

end FormClass

end BinaryQuadraticForm
