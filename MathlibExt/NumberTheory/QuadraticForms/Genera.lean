/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.GenusTwoRank
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Genera of binary quadratic forms

Following Knapp, two primitive integer forms of the same discriminant are in the same genus when
they are properly equivalent over $\mathbb{Q}$ (`BinaryQuadraticForm.RatProperlyEquivalent`), that
is, when they take a common nonzero value at a rational point
(`BinaryQuadraticForm.ratProperlyEquivalent_of_eval_eq`, Knapp's Lemma 1.13). For a negative
fundamental discriminant $D$:

* the principal genus is a subgroup of the form class group whose cosets are the genera
  (`BinaryQuadraticForm.FormClass.sameGenus_iff_inv_mul_mem`);
* it is the subgroup of squares (`BinaryQuadraticForm.FormClass.mem_principalGenus_iff`, Knapp's
  Theorem 1.14, the principal genus theorem);
* there are $2^{\omega(D) - 1}$ genera of positive definite forms
  (`BinaryQuadraticForm.FormClass.nat_card_genera`).

The rational substitution and evaluation formulas (`ratSubst`, `ratEval_ratSubst`,
`ratSubst_ratSubst`, `ratSubst_one`, `ratDisc_ratSubst`) and the proofs that proper equivalence over
$\mathbb{Q}$ is reflexive, transitive and symmetric are adapted from the integer development of
`MetaMathlibExt.GaussClassNumberTotient` (`act`, `act_act`, `act_one`, `disc_act`, `val_act` and
`FormEquiv.refl`, `FormEquiv.trans`, `FormEquiv.symm`), whose lemmas do not admit rational
substitutions; the representative lemma for form classes repeats the quotient induction of the
module `MathlibExt.NumberTheory.QuadraticForms.FormClassGroup`.
-/

set_option autoImplicit false

@[expose] public section

namespace BinaryQuadraticForm

/-- The value $a x^2 + b x y + c y^2$ of a form $(a, b, c)$ with rational coefficients at a
rational point $(x, y)$. -/
def ratEval (f : ℚ × ℚ × ℚ) (x y : ℚ) : ℚ := f.1 * x ^ 2 + f.2.1 * x * y + f.2.2 * y ^ 2

/-- The form $f(px + qy, rx + sy)$, for a form $f = (a, b, c)$ with rational coefficients. -/
def ratSubst (f : ℚ × ℚ × ℚ) (p q r s : ℚ) : ℚ × ℚ × ℚ :=
  (f.1 * p ^ 2 + f.2.1 * p * r + f.2.2 * r ^ 2,
    2 * f.1 * p * q + f.2.1 * (p * s + q * r) + 2 * f.2.2 * r * s,
    f.1 * q ^ 2 + f.2.1 * q * s + f.2.2 * s ^ 2)

/-- **Proper equivalence over $\mathbb{Q}$.** Two forms $f$ and $g$ with rational coefficients are
properly equivalent over $\mathbb{Q}$ when $g(x, y) = f(px + qy, rx + sy)$ for rationals
$p, q, r, s$ with $ps - qr = 1$, that is, when $g$ is the transform of $f$ by a matrix of
$\mathrm{SL}(2, \mathbb{Q})$.

Source: Anthony W. Knapp, *Advanced Algebra*, digital second edition, 2016, Chapter I, §5, p. 32
("properly equivalent over $\mathbb{Q}$ if there is a matrix in $\mathrm{SL}(2, \mathbb{Q})$"). -/
def RatProperlyEquivalent (f g : ℚ × ℚ × ℚ) : Prop :=
  ∃ p q r s : ℚ, p * s - q * r = 1 ∧ g = ratSubst f p q r s

/-- An integer form as a form with rational coefficients. -/
def toRat (f : ℤ × ℤ × ℤ) : ℚ × ℚ × ℚ := ((f.1 : ℚ), (f.2.1 : ℚ), (f.2.2 : ℚ))

/-- The transformed form takes the value $f(px + qy, rx + sy)$ at $(x, y)$. -/
theorem ratEval_ratSubst (f : ℚ × ℚ × ℚ) (p q r s x y : ℚ) :
    ratEval (ratSubst f p q r s) x y = ratEval f (p * x + q * y) (r * x + s * y) := by
  simp only [ratEval, ratSubst]
  ring

/-- Transforming twice is transforming by the product of the two matrices. -/
theorem ratSubst_ratSubst (f : ℚ × ℚ × ℚ) (p q r s p' q' r' s' : ℚ) :
    ratSubst (ratSubst f p q r s) p' q' r' s' =
      ratSubst f (p * p' + q * r') (p * q' + q * s') (r * p' + s * r') (r * q' + s * s') := by
  simp only [ratSubst, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- The identity matrix leaves a form unchanged. -/
theorem ratSubst_one (f : ℚ × ℚ × ℚ) : ratSubst f 1 0 0 1 = f := by
  obtain ⟨a, b, c⟩ := f
  simp only [ratSubst, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- The discriminant $b^2 - 4ac$ of a form $(a, b, c)$ with rational coefficients: Mathlib's
`discrim` of its coefficients. -/
def ratDisc (f : ℚ × ℚ × ℚ) : ℚ := discrim f.1 f.2.1 f.2.2

/-- A transform by a matrix of determinant $\Delta$ multiplies the discriminant by $\Delta^2$. -/
theorem ratDisc_ratSubst (f : ℚ × ℚ × ℚ) (p q r s : ℚ) :
    ratDisc (ratSubst f p q r s) = (p * s - q * r) ^ 2 * ratDisc f := by
  simp only [ratDisc, discrim, ratSubst]
  ring

/-- Proper equivalence over $\mathbb{Q}$ is reflexive. -/
theorem RatProperlyEquivalent.refl (f : ℚ × ℚ × ℚ) : RatProperlyEquivalent f f :=
  ⟨1, 0, 0, 1, by ring, (ratSubst_one f).symm⟩

/-- Forms properly equivalent over $\mathbb{Q}$ have the same discriminant. -/
theorem RatProperlyEquivalent.ratDisc_eq {f g : ℚ × ℚ × ℚ} (h : RatProperlyEquivalent f g) :
    ratDisc g = ratDisc f := by
  obtain ⟨p, q, r, s, hd, rfl⟩ := h
  rw [ratDisc_ratSubst, hd, one_pow, one_mul]

/-- Proper equivalence over $\mathbb{Q}$ is transitive. -/
theorem RatProperlyEquivalent.trans {f g h : ℚ × ℚ × ℚ} (h₁ : RatProperlyEquivalent f g)
    (h₂ : RatProperlyEquivalent g h) : RatProperlyEquivalent f h := by
  obtain ⟨p, q, r, s, hd, rfl⟩ := h₁
  obtain ⟨p', q', r', s', hd', rfl⟩ := h₂
  exact ⟨_, _, _, _, by linear_combination (p' * s' - q' * r') * hd + hd',
    ratSubst_ratSubst f p q r s p' q' r' s'⟩

/-- Proper equivalence over $\mathbb{Q}$ is symmetric. -/
theorem RatProperlyEquivalent.symm {f g : ℚ × ℚ × ℚ} (h : RatProperlyEquivalent f g) :
    RatProperlyEquivalent g f := by
  obtain ⟨p, q, r, s, hd, rfl⟩ := h
  refine ⟨s, -q, -r, p, by linear_combination hd, ?_⟩
  rw [ratSubst_ratSubst]
  obtain ⟨a, b, c⟩ := f
  simp only [ratSubst, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-(a * (p * s - q * r)) - a) * hd
  · linear_combination (-(b * (p * s - q * r)) - b) * hd
  · linear_combination (-(c * (p * s - q * r)) - c) * hd

/-- Every rational value represented by $g$ is represented by $f$, for forms $f$ and $g$ properly
equivalent over $\mathbb{Q}$. This lemma proves only the inclusion from $g$ to $f$; applying it
again to `RatProperlyEquivalent.symm h` gives equality of the value sets. -/
theorem RatProperlyEquivalent.exists_ratEval_eq {f g : ℚ × ℚ × ℚ}
    (h : RatProperlyEquivalent f g) {x y : ℚ} : ∃ x' y' : ℚ, ratEval f x' y' = ratEval g x y := by
  obtain ⟨p, q, r, s, -, rfl⟩ := h
  exact ⟨_, _, (ratEval_ratSubst f p q r s x y).symm⟩

/-- **Knapp's Lemma 1.13.** A form $f = (a, b, c)$ with rational coefficients and discriminant
$D = b^2 - 4ac$ that takes a nonzero value $q$ at a rational point is properly equivalent over
$\mathbb{Q}$ to $(q, 0, -D/(4q))$.

Knapp assumes $D$ is not a square; the proof does not use it, and the hypothesis is dropped.

Source: Anthony W. Knapp, *Advanced Algebra*, digital second edition, 2016, Chapter I, §5,
Lemma 1.13 with its proof, p. 32. -/
theorem ratProperlyEquivalent_of_eval (f : ℚ × ℚ × ℚ) {x₀ y₀ q : ℚ} (hq : q ≠ 0)
    (h : ratEval f x₀ y₀ = q) : RatProperlyEquivalent f (q, 0, -ratDisc f / (4 * q)) := by
  -- a matrix of determinant one with first column `(x₀, y₀)`
  obtain ⟨β, δ, hdet⟩ : ∃ β δ : ℚ, x₀ * δ - β * y₀ = 1 := by
    by_cases hx : x₀ = 0
    · have hy : y₀ ≠ 0 := by
        rintro rfl
        subst hx
        exact hq (by rw [← h]; simp [ratEval])
      exact ⟨-1 / y₀, 0, by rw [hx]; field_simp; ring⟩
    · exact ⟨0, 1 / x₀, by field_simp; ring⟩
  have h₁ : RatProperlyEquivalent f (ratSubst f x₀ β y₀ δ) := ⟨_, _, _, _, hdet, rfl⟩
  have hfst : (ratSubst f x₀ β y₀ δ).1 = q := by rw [← h]; simp only [ratSubst, ratEval]
  set g := ratSubst f x₀ β y₀ δ with hg
  set t := -g.2.1 / (2 * q) with ht
  have h₂ : RatProperlyEquivalent g (ratSubst g 1 t 0 1) := ⟨_, _, _, _, by ring, rfl⟩
  have h₃ := h₁.trans h₂
  convert h₃ using 1
  have hdisc := h₃.ratDisc_eq
  obtain ⟨g1, g2, g3⟩ := g
  simp only at hfst
  subst hfst
  have hmid : 2 * g1 * 1 * t + g2 * (1 * 1 + t * 0) + 2 * g3 * 0 * 1 = 0 := by
    rw [ht]; field_simp; ring
  simp only [ratSubst, ratDisc, discrim, Prod.mk.injEq] at hdisc ⊢
  refine ⟨by ring, hmid.symm, ?_⟩
  rw [hmid] at hdisc
  field_simp
  linear_combination hdisc

/-- Two forms with rational coefficients and the same discriminant that take a common nonzero
value at rational points are properly equivalent over $\mathbb{Q}$ (the second part of Knapp's
Lemma 1.13, without its hypothesis that the discriminant is not a square).

Source: Anthony W. Knapp, *Advanced Algebra*, digital second edition, 2016, Chapter I, §5,
Lemma 1.13, p. 32. -/
theorem ratProperlyEquivalent_of_eval_eq {f g : ℚ × ℚ × ℚ} (hD : ratDisc f = ratDisc g)
    {x y x' y' v : ℚ} (hv : v ≠ 0) (hf : ratEval f x y = v) (hg : ratEval g x' y' = v) :
    RatProperlyEquivalent f g :=
  (ratProperlyEquivalent_of_eval f hv hf).trans
    (by rw [hD]; exact (ratProperlyEquivalent_of_eval g hv hg).symm)

/-- The discriminant of an integer form, computed over $\mathbb{Q}$. -/
theorem ratDisc_toRat (f : ℤ × ℤ × ℤ) : ratDisc (toRat f) = (discrim f.1 f.2.1 f.2.2 : ℤ) := by
  simp only [ratDisc, toRat, discrim]
  push_cast
  ring

/-- Integer forms that are properly equivalent (over $\mathbb{Z}$) are properly equivalent over
$\mathbb{Q}$. -/
theorem ProperlyEquivalent.ratProperlyEquivalent {f g : ℤ × ℤ × ℤ} (h : ProperlyEquivalent f g) :
    RatProperlyEquivalent (toRat f) (toRat g) := by
  obtain ⟨p, q, r, s, hd, rfl⟩ := properlyEquivalent_iff_exists.1 h
  refine ⟨p, q, r, s, by exact_mod_cast hd, ?_⟩
  simp only [toRat, ratSubst]
  push_cast
  rfl

/-- A form of negative discriminant with negative first coefficient takes no positive value at a
rational point. -/
theorem ratEval_nonpos_of_fst_neg {f : ℚ × ℚ × ℚ} (ha : f.1 < 0) (hD : ratDisc f < 0) (x y : ℚ) :
    ratEval f x y ≤ 0 := by
  obtain ⟨a, b, c⟩ := f
  simp only [ratEval, ratDisc, discrim] at *
  have key : 4 * a * (a * x ^ 2 + b * x * y + c * y ^ 2) =
      (2 * a * x + b * y) ^ 2 - (b ^ 2 - 4 * a * c) * y ^ 2 := by ring
  have h1 : 0 ≤ 4 * a * (a * x ^ 2 + b * x * y + c * y ^ 2) := by
    rw [key]; nlinarith [sq_nonneg (2 * a * x + b * y), sq_nonneg y]
  by_contra hpos
  push Not at hpos
  nlinarith

/-- An integer form whose discriminant is a fundamental discriminant is primitive.

Source: Anthony W. Knapp, *Advanced Algebra*, digital second edition, 2016, Chapter I, §5, p. 33
("any integer form $(a, b, c)$ of discriminant $D$ is automatically primitive"). -/
theorem gcd_eq_one_of_isFundamentalDiscriminant {a b c : ℤ}
    (hD : MetaMathlibExt.IsFundamentalDiscriminant (discrim a b c)) :
    Int.gcd (Int.gcd a b : ℤ) c = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpa : (p : ℤ) ∣ a :=
    (Int.natCast_dvd_natCast.2 hpd).trans ((Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left _ _))
  have hpb : (p : ℤ) ∣ b :=
    (Int.natCast_dvd_natCast.2 hpd).trans ((Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right _ _))
  have hpc : (p : ℤ) ∣ c := (Int.natCast_dvd_natCast.2 hpd).trans (Int.gcd_dvd_right _ _)
  obtain ⟨a', rfl⟩ := hpa
  obtain ⟨b', rfl⟩ := hpb
  obtain ⟨c', rfl⟩ := hpc
  have hdisc : discrim (↑p * a') (↑p * b') (↑p * c') = (p : ℤ) * p * discrim a' b' c' := by
    simp only [discrim]; ring
  have hunit : ¬ IsUnit (p : ℤ) := by
    rw [Int.isUnit_iff]; have := hp.two_le; omega
  rw [hdisc] at hD
  rcases hD with ⟨hsq, -⟩ | ⟨m, hm, hsq, hm4⟩
  · exact hunit (hsq (p : ℤ) ⟨_, rfl⟩)
  · by_cases hp2 : p = 2
    · subst hp2
      have hm' : m = discrim a' b' c' := by push_cast at hm; linarith
      subst hm'
      simp only [discrim] at hm4
      rcases Int.even_or_odd b' with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have : (k + k) ^ 2 - 4 * a' * c' = 4 * (k ^ 2 - a' * c') := by ring
        rw [this] at hm4; omega
      · have : (2 * k + 1) ^ 2 - 4 * a' * c' = 4 * (k ^ 2 + k - a' * c') + 1 := by ring
        rw [this] at hm4; omega
    · have hodd : IsCoprime ((p : ℤ) * p) 4 := by
        have h2 : IsCoprime (p : ℤ) 2 := by
          rw [Int.isCoprime_iff_gcd_eq_one]
          have := (Nat.coprime_primes hp Nat.prime_two).2 hp2
          exact_mod_cast this
        have h4 : IsCoprime (p : ℤ) 4 := by
          have := h2.mul_right h2; norm_num at this; exact this
        exact h4.mul_left h4
      have hdvd : (p : ℤ) * p ∣ 4 * m := ⟨discrim a' b' c', by rw [← hm]⟩
      exact hunit (hsq (p : ℤ) (hodd.dvd_of_dvd_mul_left hdvd))

namespace FormClass

variable {D : ℤ}

/-- **Two classes in the same genus.** Two proper equivalence classes of primitive forms of
discriminant $D$ are in the same genus when their forms are properly equivalent over $\mathbb{Q}$.

Source: Anthony W. Knapp, *Advanced Algebra*, digital second edition, 2016, Chapter I, §5, p. 32
("Two primitive integer forms having the same discriminant are said to be in the same genus if
they are properly equivalent over $\mathbb{Q}$"), and p. 33 (forms in the same class are in the
same genus, so the genus $[\mathcal{C}]$ of a class $\mathcal{C}$ is defined). -/
def SameGenus (x y : FormClass D) : Prop :=
  Quotient.lift₂ (fun f g : PrimitiveForm D => RatProperlyEquivalent (toRat f.1) (toRat g.1))
    (fun _ _ _ _ hf hg => propext ⟨fun h =>
        ((ProperlyEquivalent.ratProperlyEquivalent hf).symm.trans h).trans
          (ProperlyEquivalent.ratProperlyEquivalent hg),
      fun h => ((ProperlyEquivalent.ratProperlyEquivalent hf).trans h).trans
          (ProperlyEquivalent.ratProperlyEquivalent hg).symm⟩) x y

/-- The rational values of a class: the values at rational points of any of its forms. -/
def ratValues (x : FormClass D) : Set ℚ :=
  Quotient.lift (fun f : PrimitiveForm D => {v : ℚ | ∃ X Y : ℚ, ratEval (toRat f.1) X Y = v})
    (fun f g h => by
      ext v
      constructor
      · rintro ⟨X, Y, rfl⟩
        exact (ProperlyEquivalent.ratProperlyEquivalent h).symm.exists_ratEval_eq
      · rintro ⟨X, Y, rfl⟩
        exact (ProperlyEquivalent.ratProperlyEquivalent h).exists_ratEval_eq) x

/-- Two classes are in the same genus when their given forms are properly equivalent over
$\mathbb{Q}$. -/
theorem sameGenus_mk_iff {a b c a' b' c' : ℤ} {hd : discrim a b c = D}
    {hp : Int.gcd (Int.gcd a b : ℤ) c = 1} {hd' : discrim a' b' c' = D}
    {hp' : Int.gcd (Int.gcd a' b' : ℤ) c' = 1} :
    SameGenus (mk a b c hd hp) (mk a' b' c' hd' hp') ↔
      RatProperlyEquivalent (toRat (a, b, c)) (toRat (a', b', c')) := Iff.rfl

/-- The rational values of the class of $(a, b, c)$ are those of the form $(a, b, c)$. -/
theorem mem_ratValues_mk {a b c : ℤ} {hd : discrim a b c = D}
    {hp : Int.gcd (Int.gcd a b : ℤ) c = 1} {v : ℚ} :
    v ∈ ratValues (mk a b c hd hp) ↔ ∃ X Y : ℚ, ratEval (toRat (a, b, c)) X Y = v := Iff.rfl

private theorem exists_eq_mk (x : FormClass D) :
    ∃ (a b c : ℤ) (hd : discrim a b c = D) (hp : Int.gcd (Int.gcd a b : ℤ) c = 1),
      x = mk a b c hd hp := by
  induction x using Quotient.inductionOn with
  | h f =>
    obtain ⟨⟨a, b, c⟩, hd, hp⟩ := f
    exact ⟨a, b, c, hd, hp, rfl⟩

/-- Being in the same genus is reflexive. -/
theorem SameGenus.refl (x : FormClass D) : SameGenus x x := by
  obtain ⟨a, b, c, hd, hp, rfl⟩ := exists_eq_mk x
  exact RatProperlyEquivalent.refl _

/-- Being in the same genus is symmetric. -/
theorem SameGenus.symm {x y : FormClass D} (h : SameGenus x y) : SameGenus y x := by
  obtain ⟨a, b, c, hd, hp, rfl⟩ := exists_eq_mk x
  obtain ⟨a', b', c', hd', hp', rfl⟩ := exists_eq_mk y
  exact RatProperlyEquivalent.symm h

/-- Being in the same genus is transitive. -/
theorem SameGenus.trans {x y z : FormClass D} (h₁ : SameGenus x y) (h₂ : SameGenus y z) :
    SameGenus x z := by
  obtain ⟨a, b, c, hd, hp, rfl⟩ := exists_eq_mk x
  obtain ⟨a', b', c', hd', hp', rfl⟩ := exists_eq_mk y
  obtain ⟨a'', b'', c'', hd'', hp'', rfl⟩ := exists_eq_mk z
  exact RatProperlyEquivalent.trans h₁ h₂

/-- Classes in the same genus take the same rational values. -/
theorem SameGenus.ratValues_eq {x y : FormClass D} (h : SameGenus x y) :
    ratValues x = ratValues y := by
  obtain ⟨a, b, c, hd, hp, rfl⟩ := exists_eq_mk x
  obtain ⟨a', b', c', hd', hp', rfl⟩ := exists_eq_mk y
  ext v
  constructor
  · rintro ⟨X, Y, rfl⟩
    exact RatProperlyEquivalent.exists_ratEval_eq (RatProperlyEquivalent.symm h)
  · rintro ⟨X, Y, rfl⟩
    exact RatProperlyEquivalent.exists_ratEval_eq h

/-- Two classes of the same discriminant with a common nonzero rational value are in the same
genus (Knapp's Lemma 1.13). -/
theorem sameGenus_of_mem_ratValues {x y : FormClass D} {v : ℚ} (hv : v ≠ 0)
    (hx : v ∈ ratValues x) (hy : v ∈ ratValues y) : SameGenus x y := by
  obtain ⟨a, b, c, hd, hp, rfl⟩ := exists_eq_mk x
  obtain ⟨a', b', c', hd', hp', rfl⟩ := exists_eq_mk y
  obtain ⟨X, Y, hX⟩ := hx
  obtain ⟨X', Y', hY⟩ := hy
  refine ratProperlyEquivalent_of_eval_eq ?_ hv hX hY
  rw [ratDisc_toRat, ratDisc_toRat]
  simp only
  rw [hd, hd']

/-- The class of $(a, b, c)$ takes the value $a$. -/
theorem fst_mem_ratValues_mk {a b c : ℤ} {hd : discrim a b c = D}
    {hp : Int.gcd (Int.gcd a b : ℤ) c = 1} : (a : ℚ) ∈ ratValues (mk a b c hd hp) :=
  ⟨1, 0, by simp [ratEval, toRat]⟩

/-- Every class of a nonsquare discriminant takes a nonzero rational value. -/
theorem exists_ne_zero_mem_ratValues (hD : ¬ IsSquare D) (x : FormClass D) :
    ∃ v : ℚ, v ≠ 0 ∧ v ∈ ratValues x := by
  obtain ⟨a, b, c, hd, hp, rfl⟩ := exists_eq_mk x
  refine ⟨a, ?_, fst_mem_ratValues_mk⟩
  have := fst_ne_zero_of_not_isSquare (a := a) (b := b) (c := c) (by rw [hd]; exact hD)
  exact_mod_cast this

/-- **Genera through rational values.** For $D$ not a square, two classes are in the same genus
exactly when they take the same rational values.

Source: Anthony W. Knapp, *Advanced Algebra*, digital second edition, 2016, Chapter I, §5, p. 32
("In view of Lemma 1.13 the condition is that they are primitive and take on a common nonzero
value over $\mathbb{Q}$, or equivalently that they are primitive and take on the same set of
values over $\mathbb{Q}$"). -/
theorem sameGenus_iff_ratValues_eq (hD : ¬ IsSquare D) {x y : FormClass D} :
    SameGenus x y ↔ ratValues x = ratValues y := by
  refine ⟨SameGenus.ratValues_eq, fun h => ?_⟩
  obtain ⟨v, hv, hx⟩ := exists_ne_zero_mem_ratValues hD x
  exact sameGenus_of_mem_ratValues hv hx (h ▸ hx)

/-- **Values of a product of classes.** For $D$ not a square, a product of a rational value of a
class $\mathcal{C}$ and one of a class $\mathcal{C}'$ is a rational value of
$\mathcal{C}\mathcal{C}'$.

Source: Anthony W. Knapp, *Advanced Algebra*, digital second edition, 2016, Chapter I, §5, proof
of Theorem 1.14, p. 34 ("the prescription for multiplying classes shows that $qq'$ is in
$V(\mathcal{C}\mathcal{C}')$"), with the composition identity of Proposition 1.9, p. 25. -/
theorem mul_mem_ratValues [Fact (¬ IsSquare D)] {x y : FormClass D} {v w : ℚ}
    (hv : v ∈ ratValues x) (hw : w ∈ ratValues y) : v * w ∈ ratValues (x * y) := by
  obtain ⟨a, b, c, hd, hp, rfl⟩ := exists_eq_mk x
  obtain ⟨a', b', c', hd', hp', rfl⟩ := exists_eq_mk y
  obtain ⟨a₁, a₂, B, c₁, c₂, j, e₁, e₂, hj₁, hj₂, -, -, -⟩ :=
    exists_aligned (f₁ := (a, b, c)) (f₂ := (a', b', c')) hp hp'
      (by change ¬ IsSquare (discrim a b c); rw [hd]; exact Fact.out) (hd'.trans hd.symm)
      one_ne_zero
  have hd₁ : discrim a₁ B c₁ = D := e₁.discrim_eq.trans hd
  have hd₂ : discrim a₂ B c₂ = D := e₂.discrim_eq.trans hd'
  have hp₁ := e₁.gcd_eq_one hp
  have hp₂ := e₂.gcd_eq_one hp'
  obtain ⟨hpc, hdc, -, -⟩ := composition_of_aligned hp₁ hp₂ hj₁ hj₂
  rw [(mk_eq_mk_iff.mpr e₁ : mk a b c hd hp = mk a₁ B c₁ hd₁ hp₁),
    (mk_eq_mk_iff.mpr e₂ : mk a' b' c' hd' hp' = mk a₂ B c₂ hd₂ hp₂),
    mk_mul_mk hj₁ hj₂ (hd := hdc.trans hd₁) (hp := hpc)] at *
  obtain ⟨X₁, Y₁, rfl⟩ := hv
  obtain ⟨X₂, Y₂, rfl⟩ := hw
  refine ⟨X₁ * X₂ - j * Y₁ * Y₂, a₁ * X₁ * Y₂ + a₂ * X₂ * Y₁ + B * Y₁ * Y₂, ?_⟩
  simp only [ratEval, toRat, hj₁, hj₂]
  push_cast
  ring

variable [Fact (¬ IsSquare D)]

/-- Multiplying by a class preserves being in the same genus.

Source: Anthony W. Knapp, *Advanced Algebra*, digital second edition, 2016, Chapter I, §5, proof
of Theorem 1.14, p. 34 (multiplication of genera is well defined). -/
theorem SameGenus.mul_right {x x' : FormClass D} (h : SameGenus x x') (y : FormClass D) :
    SameGenus (x * y) (x' * y) := by
  obtain ⟨v, hv, hx⟩ := exists_ne_zero_mem_ratValues Fact.out x
  obtain ⟨w, hw, hy⟩ := exists_ne_zero_mem_ratValues Fact.out y
  have hx' : v ∈ ratValues x' := h.ratValues_eq ▸ hx
  exact sameGenus_of_mem_ratValues (mul_ne_zero hv hw) (mul_mem_ratValues hx hy)
    (mul_mem_ratValues hx' hy)

/-- For a nonsquare discriminant $D$, a class and its inverse are in the same genus.

Source: Anthony W. Knapp, *Advanced Algebra*, digital second edition, 2016, Chapter I, §5, p. 33
("it follows that $[\mathcal{C}] = [\mathcal{C}^{-1}]$"). -/
theorem sameGenus_inv (x : FormClass D) : SameGenus x x⁻¹ := by
  obtain ⟨a, b, c, hd, hp, rfl⟩ := exists_eq_mk x
  rw [inv_mk]
  have ha : (a : ℚ) ≠ 0 := by
    have := fst_ne_zero_of_not_isSquare (a := a) (b := b) (c := c) (by rw [hd]; exact Fact.out)
    exact_mod_cast this
  exact sameGenus_of_mem_ratValues ha fst_mem_ratValues_mk fst_mem_ratValues_mk

variable [Fact (D % 4 = 0 ∨ D % 4 = 1)]

/-- **The principal genus.** For $D$ not a square with $D \equiv 0$ or $1 \pmod 4$, the classes in
the genus of the identity class form a subgroup.

Source: Anthony W. Knapp, *Advanced Algebra*, digital second edition, 2016, Chapter I, §5, p. 33
(the principal genus $P = [E]$), and Theorem 1.14 with its proof, pp. 33–34 ($P$ is the kernel of
the homomorphism $\mathcal{C} \mapsto [\mathcal{C}]$). -/
def principalGenus (D : ℤ) [Fact (¬ IsSquare D)] [Fact (D % 4 = 0 ∨ D % 4 = 1)] :
    Subgroup (FormClass D) where
  carrier := {x | SameGenus x (1 : FormClass D)}
  mul_mem' := by
    intro x y hx hy
    have h := (SameGenus.mul_right hx y).trans (by rw [one_mul]; exact hy)
    exact h
  one_mem' := by
    change SameGenus (1 : FormClass D) 1
    exact SameGenus.refl 1
  inv_mem' := by
    intro x hx
    exact (sameGenus_inv x).symm.trans hx

/-- A class is in the principal genus when it is in the genus of the identity class. -/
theorem mem_principalGenus_iff_sameGenus {x : FormClass D} :
    x ∈ principalGenus D ↔ SameGenus x 1 := ⟨fun h => h, fun h => h⟩

/-- **The genera are the cosets of the principal genus.** Two classes are in the same genus
exactly when $\mathcal{C}^{-1}\mathcal{C}'$ lies in the principal genus.

Source: Anthony W. Knapp, *Advanced Algebra*, digital second edition, 2016, Chapter I, §5,
Theorem 1.14, p. 33 ("the cosets of $P$ are the various genera"). -/
theorem sameGenus_iff_inv_mul_mem {x y : FormClass D} :
    SameGenus x y ↔ x⁻¹ * y ∈ principalGenus D := by
  rw [mem_principalGenus_iff_sameGenus]
  constructor
  · intro h
    have := (SameGenus.mul_right h x⁻¹).symm
    rwa [mul_comm y, mul_comm x, inv_mul_cancel] at this
  · intro h
    have := SameGenus.mul_right h x
    rw [one_mul, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul] at this
    exact this.symm

/-- Squares lie in the principal genus.

Source: Anthony W. Knapp, *Advanced Algebra*, digital second edition, 2016, Chapter I, §5, proof
of Theorem 1.14, p. 34 ("Hence $P$ contains all squares"). -/
theorem mul_self_mem_principalGenus (x : FormClass D) : x * x ∈ principalGenus D := by
  have h := SameGenus.mul_right (sameGenus_inv x) x
  rw [inv_mul_cancel] at h
  exact mem_principalGenus_iff_sameGenus.2 h

/-- For $D < 0$ the principal genus consists of positive definite classes. -/
theorem principalGenus_le_posDefSubgroup (hD : D < 0) :
    principalGenus D ≤ posDefSubgroup D hD := by
  intro x hx
  rw [mem_principalGenus_iff_sameGenus] at hx
  obtain ⟨a, b, c, hd, hp, rfl⟩ := exists_eq_mk x
  rw [mk_mem_posDefSubgroup]
  have h1 : (1 : ℚ) ∈ ratValues (mk a b c hd hp) := by
    rw [hx.ratValues_eq, one_def]
    have := fst_mem_ratValues_mk (D := D) (a := 1) (b := D % 2) (c := (D % 2 - D) / 4)
      (hd := discrim_one_form Fact.out) (hp := gcd_one_form _ _)
    exact_mod_cast this
  by_contra ha
  push Not at ha
  have ha0 : a ≠ 0 := fst_ne_zero_of_not_isSquare (a := a) (b := b) (c := c)
    (by rw [hd]; exact Fact.out)
  obtain ⟨X, Y, hXY⟩ := h1
  have hneg : ratDisc (toRat (a, b, c)) < 0 := by
    rw [ratDisc_toRat]; simp only; rw [hd]; exact_mod_cast hD
  have := ratEval_nonpos_of_fst_neg (f := toRat (a, b, c))
    (by simp only [toRat]; exact_mod_cast lt_of_le_of_ne ha ha0) hneg X Y
  rw [hXY] at this
  norm_num at this

/-- A form taking the value $1$ at a rational point takes a nonzero square value $n^2$, $n > 0$,
at an integer point $(x, y)$ with $\gcd(x, y) = 1$. -/
private theorem exists_coprime_eval_eq_sq {a b c : ℤ} {X Y : ℚ}
    (h : ratEval (toRat (a, b, c)) X Y = 1) :
    ∃ x y n : ℤ, Int.gcd x y = 1 ∧ 0 < n ∧ a * x ^ 2 + b * x * y + c * y ^ 2 = n ^ 2 := by
  set m : ℤ := (X.den : ℤ) * Y.den with hm
  have hm0 : 0 < m := by positivity
  set xi : ℤ := X.num * Y.den
  set yi : ℤ := Y.num * X.den
  have hX : X = xi / m := by
    simp only [xi, hm]; push_cast
    rw [mul_div_mul_right _ _ (by positivity : (Y.den : ℚ) ≠ 0), Rat.num_div_den]
  have hY : Y = yi / m := by
    simp only [yi, hm]; push_cast
    rw [mul_comm (X.den : ℚ), mul_div_mul_right _ _ (by positivity : (X.den : ℚ) ≠ 0),
      Rat.num_div_den]
  have hval : a * xi ^ 2 + b * xi * yi + c * yi ^ 2 = m ^ 2 := by
    have hm0' : (m : ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
    simp only [ratEval, toRat, hX, hY] at h
    field_simp at h
    have h' : xi * (a * xi + b * yi) + yi ^ 2 * c = m ^ 2 := by exact_mod_cast h
    linear_combination h'
  have hne : ¬ (xi = 0 ∧ yi = 0) := by
    rintro ⟨h1, h2⟩
    rw [h1, h2] at hval
    nlinarith
  set g : ℤ := (Int.gcd xi yi : ℤ) with hg
  have hg0 : 0 < g := by
    have : Int.gcd xi yi ≠ 0 := by
      intro h0
      exact hne (Int.gcd_eq_zero_iff.1 h0)
    omega
  obtain ⟨x₁, hx₁⟩ : g ∣ xi := Int.gcd_dvd_left _ _
  obtain ⟨y₁, hy₁⟩ : g ∣ yi := Int.gcd_dvd_right _ _
  have hcop : Int.gcd x₁ y₁ = 1 := by
    have := Int.gcd_div_gcd_div_gcd (i := xi) (j := yi) (by omega)
    rw [← hg] at this
    have e1 : xi / g = x₁ := by rw [hx₁]; exact Int.mul_ediv_cancel_left _ hg0.ne'
    have e2 : yi / g = y₁ := by rw [hy₁]; exact Int.mul_ediv_cancel_left _ hg0.ne'
    rwa [e1, e2] at this
  have hval' : g ^ 2 * (a * x₁ ^ 2 + b * x₁ * y₁ + c * y₁ ^ 2) = m ^ 2 := by
    rw [← hval, hx₁, hy₁]; ring
  have hdvd : g ^ 2 ∣ m ^ 2 := ⟨_, hval'.symm⟩
  obtain ⟨n, hn⟩ := (Int.pow_dvd_pow_iff two_ne_zero).1 hdvd
  have hn0 : 0 < n := by
    by_contra hneg
    push Not at hneg
    nlinarith
  refine ⟨x₁, y₁, n, hcop, hn0, ?_⟩
  rw [hn, mul_pow] at hval'
  have hg2 : (0 : ℤ) < g ^ 2 := by positivity
  exact mul_left_cancel₀ hg2.ne' hval'

/-- **The principal genus theorem (Knapp's Theorem 1.14).** For a negative fundamental
discriminant $D$, a class lies in the principal genus exactly when it is the square of a class of
the form class group of positive definite forms. With
`BinaryQuadraticForm.FormClass.sameGenus_iff_inv_mul_mem`, the genera are the cosets of the
subgroup of squares.

Source: Anthony W. Knapp, *Advanced Algebra*, digital second edition, 2016, Chapter I, §5,
Theorem 1.14 with its proof, pp. 33–34: "The subgroup $P$ coincides with the subgroup of squares
in $H$". -/
theorem mem_principalGenus_iff (hD : D < 0) (hfund : MetaMathlibExt.IsFundamentalDiscriminant D)
    {x : FormClass D} :
    x ∈ principalGenus D ↔ ∃ y ∈ posDefSubgroup D hD, x = y * y := by
  constructor
  · intro hx
    obtain ⟨a, b, c, hd, hp, rfl⟩ := exists_eq_mk x
    have h1 : (1 : ℚ) ∈ ratValues (mk a b c hd hp) := by
      rw [(mem_principalGenus_iff_sameGenus.1 hx).ratValues_eq, one_def]
      have := fst_mem_ratValues_mk (D := D) (a := 1) (b := D % 2) (c := (D % 2 - D) / 4)
        (hd := discrim_one_form Fact.out) (hp := gcd_one_form _ _)
      exact_mod_cast this
    obtain ⟨X, Y, hXY⟩ := h1
    obtain ⟨x₀, y₀, n, hcop, hn, hval⟩ := exists_coprime_eval_eq_sq hXY
    obtain ⟨b', c', he, hdisc⟩ := exists_properlyEquivalent_fst_eq (a, b, c) hcop
    simp only at he hdisc
    rw [hval] at he hdisc
    have hd' : discrim (n ^ 2) b' c' = D := hdisc.trans hd
    have hdy : discrim n b' (c' * n) = D := by rw [← hd']; simp only [discrim]; ring
    have hpy : Int.gcd (Int.gcd n b' : ℤ) (c' * n) = 1 :=
      gcd_eq_one_of_isFundamentalDiscriminant (hdy ▸ hfund)
    refine ⟨mk n b' (c' * n) hdy hpy, (mk_mem_posDefSubgroup hD).2 hn, ?_⟩
    have hdsq : discrim (n * n) b' c' = D := by rw [← hd']; ring_nf
    rw [mk_mul_mk (j := c') rfl rfl (hd := hdsq)
      (hp := (composition_of_aligned hpy hpy (j := c') rfl rfl).1), mk_eq_mk_iff]
    rw [sq] at he
    exact he
  · rintro ⟨y, -, rfl⟩
    exact mul_self_mem_principalGenus y

/-- **The number of genera.** For a negative fundamental discriminant $D$, the quotient of the
form class group of positive definite forms by the principal genus, whose cosets are the genera,
has $2^{\omega(D) - 1}$ elements, where $\omega(D)$ is the number of distinct primes dividing $D$.
By the principal genus theorem the principal genus is the image of $x \mapsto x^2$, whose kernel
has $2^{\omega(D) - 1}$ elements (`MetaMathlibExt.nat_card_twoTorsion`).

Source: Anthony W. Knapp, *Advanced Algebra*, digital second edition, 2016, Chapter I, §5, the
remarks after Theorem 1.14, p. 33: "the order of $G$ is $2^g$, where $g + 1$ is the number of
distinct prime factors of $D$" (shown there in Problems 25–29 by another route). -/
theorem nat_card_genera (hD : D < 0) (hfund : MetaMathlibExt.IsFundamentalDiscriminant D) :
    Nat.card (posDefSubgroup D hD ⧸ (principalGenus D).subgroupOf (posDefSubgroup D hD)) =
      2 ^ (D.natAbs.primeFactors.card - 1) := by
  set H := posDefSubgroup D hD
  let sq : H →* H := powMonoidHom 2
  have hrange : sq.range = (principalGenus D).subgroupOf H := by
    ext x
    rw [MonoidHom.mem_range, Subgroup.mem_subgroupOf, mem_principalGenus_iff hD hfund]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, y.2, by simp [sq, pow_two]⟩
    · rintro ⟨y, hy, hxy⟩
      exact ⟨⟨y, hy⟩, Subtype.ext (by simp [sq, pow_two, hxy])⟩
  have hker : sq.ker = MetaMathlibExt.twoTorsion hD := rfl
  have h16 : D % 32 ≠ 0 ∧ D % 16 ≠ 4 := by
    rcases hfund with ⟨-, h⟩ | ⟨m, hm, -, hm4⟩
    · omega
    · omega
  have hcount := (MetaMathlibExt.nat_card_twoTorsion hD).2.2 h16.1 h16.2
  have h1 := Subgroup.card_mul_index sq.ker
  have h2 := Subgroup.card_mul_index sq.range
  have h3 := Subgroup.index_ker sq
  have : Finite (posDefSubgroup D hD) := finite_posDefSubgroup hD
  have hpos : 0 < Nat.card sq.range := Nat.card_pos
  rw [← hrange, ← Subgroup.index, ← hcount, ← hker]
  rw [h3] at h1
  have : Nat.card sq.ker * Nat.card sq.range = sq.range.index * Nat.card sq.range := by
    rw [h1, mul_comm, h2]
  exact (Nat.eq_of_mul_eq_mul_right hpos this).symm

end FormClass

end BinaryQuadraticForm
