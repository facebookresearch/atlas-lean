/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.JInvariantSurjective
public import MathlibExt.NumberTheory.QuadraticForms.FormClassCorrespondence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The `j`-function at the root of a form and the `j`-invariant of its ideal

Let $f = (a, b, c)$ be a primitive positive definite binary quadratic form of discriminant
$D = b^2 - 4ac < 0$, let $\sqrt{D} = i\sqrt{|D|}$, let
$\mathfrak{a}_f = \mathbb{Z}a + \mathbb{Z}\frac{-b + \sqrt{D}}{2}$ be its lattice (given, as in
`BinaryQuadraticForm.formClasses_equiv_properIdealClasses`, by any period pair with periods $a$ and
$\frac{-b + \sqrt{D}}{2}$) and let $\mathcal{O} = \mathbb{Z} + \mathbb{Z}\frac{D + \sqrt{D}}{2}$.
For the root $\tau_f$ of $a\tau^2 + b\tau + c$ in the upper half-plane this file proves:

* `BinaryQuadraticForm.coe_eq_of_root`: $\tau_f = \frac{-b + \sqrt{D}}{2a}$;
* `BinaryQuadraticForm.lattice_ofTau_eq_inv_smul`:
  $\mathbb{Z} + \mathbb{Z}\tau_f = a^{-1}\mathfrak{a}_f$, so the two lattices are homothetic;
* `BinaryQuadraticForm.isProperIdeal_ofTau_of_root`: the endomorphism ring of
  $\mathbb{Z} + \mathbb{Z}\tau_f$ is $\mathcal{O}$;
* `BinaryQuadraticForm.jInvariant_eq_jFunction_of_root`:
  $j(\mathfrak{a}_f) = 1728\, g_2^3 / (g_2^3 - 27 g_3^2) = E_4(\tau_f)^3 / \Delta(\tau_f)$;
* `BinaryQuadraticForm.jFunction_root_eq_jInvariant`: the statements above together;
* `BinaryQuadraticForm.existsUnique_reduced_of_isProperIdeal`: for every proper ideal $L$ of
  $\mathcal{O}$ there is exactly one reduced primitive form $f$ of discriminant $D$ for which some
  root $\tau_f$ in the upper half-plane has $\mathbb{Z} + \mathbb{Z}\tau_f$ homothetic to $L$ and
  $j(L) = j(\tau_f)$.

The source is Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025,
Lecture 15 (Definition 15.4, Theorem 15.5, Definition 15.7), Lecture 17 (proof of Theorem 17.10)
and Lecture 21, §21.7. The lattice $\mathfrak{a}_f$ follows the convention of the ATLAS page
"Form classes and proper ideal classes of an imaginary quadratic order".

The explicit-root calculation, the integer-span argument and the generator shift adapt the proofs
of the private lemmas `root_im_pos`, `rootH_root`, `isHomothetic_of_periods` and
`isProperIdeal_of_form` of `MathlibExt.NumberTheory.QuadraticForms.FormClassCorrespondence`.
-/

@[expose] public section

set_option autoImplicit false

open Complex PeriodPair

open scoped Pointwise MatrixGroups UpperHalfPlane

namespace BinaryQuadraticForm

section Aux

variable {D : ℤ}

/-- The number `(-b + i √|D|) / (2a)` lies in the upper half-plane for `a > 0` and `D < 0`. -/
private theorem explicitRoot_im_pos {a b : ℤ} (ha : 0 < a) (hD : D < 0) :
    0 < ((-b + I * (Real.sqrt |(D : ℝ)| : ℂ)) / (2 * a)).im := by
  have : ((-b + I * (Real.sqrt |(D : ℝ)| : ℂ)) / (2 * a)) =
      ((-b / (2 * a) : ℝ) : ℂ) + I * ((Real.sqrt |(D : ℝ)| / (2 * a) : ℝ) : ℂ) := by
    push_cast; field_simp
  rw [this]
  simp only [add_im, ofReal_im, mul_im, I_re, ofReal_re, zero_mul, I_im, one_mul, zero_add]
  exact div_pos (Real.sqrt_pos.mpr (abs_pos.mpr (by exact_mod_cast hD.ne))) (by positivity)

/-- The number `(-b + i √|D|) / (2a)` is a root of `a τ² + b τ + c` when `a > 0` and
`b² - 4ac = D < 0`. -/
private theorem explicitRoot_root {a b c : ℤ} (ha : 0 < a) (hD : D < 0)
    (hdisc : discrim a b c = D) :
    (a : ℂ) * ((-b + I * (Real.sqrt |(D : ℝ)| : ℂ)) / (2 * a)) ^ 2 +
      b * ((-b + I * (Real.sqrt |(D : ℝ)| : ℂ)) / (2 * a)) + c = 0 := by
  have hs : ((Real.sqrt |(D : ℝ)| : ℝ) : ℂ) ^ 2 = -(D : ℂ) := by
    have : (Real.sqrt |(D : ℝ)|) ^ 2 = -(D : ℝ) := by
      rw [Real.sq_sqrt (abs_nonneg _), abs_of_neg (by exact_mod_cast hD)]
    exact_mod_cast this
  have hd : (D : ℂ) = b ^ 2 - 4 * a * c := by rw [← hdisc]; push_cast [discrim]; ring
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  set τ : ℂ := (-b + I * (Real.sqrt |(D : ℝ)| : ℂ)) / (2 * a) with hτ
  have h2 : 2 * a * τ = -b + I * (Real.sqrt |(D : ℝ)| : ℂ) := by rw [hτ]; field_simp
  have hI : I ^ 2 = -1 := I_sq
  have key : (4 * a : ℂ) * ((a : ℂ) * τ ^ 2 + b * τ + c) = 0 := by
    linear_combination (2 * a * τ + (-b + I * (Real.sqrt |(D : ℝ)| : ℂ)) + 2 * b) * h2 +
      I ^ 2 * hs - (D : ℂ) * hI + hd
  exact (mul_eq_zero.mp key).resolve_left (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) ha')

/-- A period pair with periods `a` and `aτ` has lattice `a (ℤ + ℤτ)`. -/
private theorem lattice_eq_smul_of_periods {L : PeriodPair} {a τ : ℂ} (hτ : τ.im ≠ 0)
    (h1 : L.ω₁ = a) (h2 : L.ω₂ = a * τ) :
    (L.lattice : Set ℂ) = a • ((ofTau τ hτ).lattice : Set ℂ) := by
  ext z
  simp only [SetLike.mem_coe, Set.mem_smul_set, mem_lattice, smul_eq_mul, ofTau_ω₁, ofTau_ω₂,
    h1, h2]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨m + n * τ, ⟨m, n, by ring⟩, by ring⟩
  · rintro ⟨_, ⟨m, n, rfl⟩, rfl⟩
    exact ⟨m, n, by ring⟩

/-- If `ℤ + ℤτ` is homothetic to `L`, the `j`-invariant of `L` is `j(τ)`. -/
private theorem jInvariant_eq_of_isHomothetic {τ : ℍ} {L : PeriodPair}
    (h : (ofTau τ τ.im_pos.ne').IsHomothetic L) :
    1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) = WLight.jFunction τ := by
  obtain ⟨c, hc, hL⟩ := h
  exact (jInvariant_eq_of_lattice_eq_smul hc hL).trans
    (PeriodPair.jInvariant_ofTau_eq_jFunction τ)

/-- Two primitive reduced forms whose roots have homothetic lattices are equal. -/
private theorem eq_of_isGaussReduced_of_isHomothetic {f g : ℤ × ℤ × ℤ}
    (hf : Int.gcd (Int.gcd f.1 f.2.1 : ℤ) f.2.2 = 1)
    (hg : Int.gcd (Int.gcd g.1 g.2.1 : ℤ) g.2.2 = 1)
    (hfr : IsGaussReduced f.1 f.2.1 f.2.2) (hgr : IsGaussReduced g.1 g.2.1 g.2.2) {τf τg : ℍ}
    (rf : (f.1 : ℂ) * (τf : ℂ) ^ 2 + f.2.1 * τf + f.2.2 = 0)
    (rg : (g.1 : ℂ) * (τg : ℂ) ^ 2 + g.2.1 * τg + g.2.2 = 0)
    (h : (ofTau τf τf.im_pos.ne').IsHomothetic (ofTau τg τg.im_pos.ne')) : f = g := by
  obtain ⟨γ, hγ⟩ := (isHomothetic_ofTau_iff τf τg).mp h
  have hFf := (isGaussReduced_iff_root_mem hfr.pos hfr.discrim_neg rf).mp hfr
  have hFg := (isGaussReduced_iff_root_mem hgr.pos hgr.discrim_neg rg).mp hgr
  have hfix := (ModularGroup.exists_smul_mem_halfOpen_and_eq τf).2 γ hFf (hγ ▸ hFg)
  rw [hfix] at hγ
  exact eq_of_root hf hg hfr.pos hgr.pos rf (hγ ▸ rg)

end Aux

/-- **The root of a positive definite form.** Let $a, b, c \in \mathbb{Z}$ with $a > 0$ and
$D = b^2 - 4ac < 0$, and let $\tau$ in the upper half-plane be a root of $a\tau^2 + b\tau + c = 0$.
Then $\tau = \frac{-b + \sqrt{D}}{2a}$ with $\sqrt{D} = i\sqrt{|D|}$.

Source: the quadratic formula; the computation is written out here. -/
theorem coe_eq_of_root {a b c D : ℤ} (ha : 0 < a) (hdisc : discrim a b c = D) (hD : D < 0)
    {τ : ℍ} (hτ : (a : ℂ) * (τ : ℂ) ^ 2 + b * τ + c = 0) :
    (τ : ℂ) = (-b + I * (Real.sqrt |(D : ℝ)| : ℂ)) / (2 * a) := by
  have h := root_unique ha.ne' hτ (τ₂ := UpperHalfPlane.mk _ (explicitRoot_im_pos ha hD))
    (explicitRoot_root ha hD hdisc)
  rw [h, UpperHalfPlane.coe_mk]

/-- **The lattice of the root is $a^{-1}\mathfrak{a}_f$.** Let $a, b, c \in \mathbb{Z}$ with
$a > 0$ and $D = b^2 - 4ac < 0$, let $\tau$ in the upper half-plane be a root of
$a\tau^2 + b\tau + c = 0$, and let $L$ be a period pair with periods $a$ and
$\frac{-b + \sqrt{D}}{2}$ ($\sqrt{D} = i\sqrt{|D|}$), whose lattice is
$\mathfrak{a}_f = \mathbb{Z}a + \mathbb{Z}\frac{-b + \sqrt{D}}{2}$. Then
$\mathbb{Z} + \mathbb{Z}\tau = a^{-1}\mathfrak{a}_f$, and so $\mathbb{Z} + \mathbb{Z}\tau$ is
homothetic to $\mathfrak{a}_f$. Primitivity of $(a, b, c)$ is not needed.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025, Lecture 17,
proof of Theorem 17.10 ("The fractional ideal [1, τ] is homothetic to a"); the lattice
$\mathfrak{a}_f$ follows the convention of the ATLAS page "Form classes and proper ideal classes of
an imaginary quadratic order". -/
theorem lattice_ofTau_eq_inv_smul {a b c D : ℤ} (ha : 0 < a) (hdisc : discrim a b c = D)
    (hD : D < 0) {τ : ℍ} (hτ : (a : ℂ) * (τ : ℂ) ^ 2 + b * τ + c = 0) {L : PeriodPair}
    (h1 : L.ω₁ = a) (h2 : L.ω₂ = (-b + I * (Real.sqrt |(D : ℝ)| : ℂ)) / 2) :
    ((ofTau τ τ.im_pos.ne').lattice : Set ℂ) = (a : ℂ)⁻¹ • (L.lattice : Set ℂ) ∧
      (ofTau τ τ.im_pos.ne').IsHomothetic L := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h2' : L.ω₂ = a * τ := by rw [h2, coe_eq_of_root ha hdisc hD hτ]; field_simp
  have hL : (L.lattice : Set ℂ) = (a : ℂ) • ((ofTau τ τ.im_pos.ne').lattice : Set ℂ) :=
    lattice_eq_smul_of_periods _ h1 h2'
  refine ⟨?_, a, ha', hL⟩
  rw [hL, smul_smul, inv_mul_cancel₀ ha', one_smul]

/-- **The lattice of the root is a proper ideal of $\mathcal{O}$.** Let $a, b, c \in \mathbb{Z}$
with $\gcd(a, b, c) = 1$, $a > 0$ and $D = b^2 - 4ac < 0$, let $\tau$ in the upper half-plane be a
root of $a\tau^2 + b\tau + c = 0$, and let $\mathcal{O} \subseteq \mathbb{C}$ be a subring whose
underlying set is $\mathbb{Z} + \mathbb{Z}\frac{D + \sqrt{D}}{2}$ ($\sqrt{D} = i\sqrt{|D|}$). Then
the endomorphism ring $\{\lambda \in \mathbb{C} : \lambda\Lambda \subseteq \Lambda\}$ of
$\Lambda = \mathbb{Z} + \mathbb{Z}\tau$ is $\mathcal{O}$.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025, Lecture 17,
proof of Theorem 17.10 ("we must have n = a and O = [1, aτ]"). The comparison
$a\tau = \frac{D + \sqrt{D}}{2} - \frac{D + b}{2}$ with `BinaryQuadraticForm.endomorphismRing_ofTau`
is written out here. -/
theorem isProperIdeal_ofTau_of_root {a b c D : ℤ} (hprim : Int.gcd (Int.gcd a b : ℤ) c = 1)
    (ha : 0 < a) (hdisc : discrim a b c = D) (hD : D < 0) {𝒪 : Subring ℂ}
    (h𝒪 : (𝒪 : Set ℂ) = {z | ∃ m n : ℤ, z = m + n * ((D + I * (Real.sqrt |(D : ℝ)| : ℂ)) / 2)})
    {τ : ℍ} (hτ : (a : ℂ) * (τ : ℂ) ^ 2 + b * τ + c = 0) :
    (ofTau τ τ.im_pos.ne').IsProperIdeal 𝒪 := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  obtain ⟨hE, -, -⟩ := endomorphismRing_ofTau hprim (hdisc ▸ hD) hτ
  have haτ : (a : ℂ) * τ = (-b + I * (Real.sqrt |(D : ℝ)| : ℂ)) / 2 := by
    rw [coe_eq_of_root ha hdisc hD hτ]; field_simp
  obtain ⟨k, hk⟩ : ∃ k : ℤ, D + b = 2 * k := by
    refine ⟨(D + b) / 2, ?_⟩
    have : (D + b) % 2 = 0 := by
      rw [← hdisc, discrim]
      rcases Int.emod_two_eq_zero_or_one b with h | h <;>
        simp [Int.add_emod, Int.sub_emod, pow_two, Int.mul_emod, h]
    omega
  have hshift : (a : ℂ) * τ = (D + I * (Real.sqrt |(D : ℝ)| : ℂ)) / 2 - k := by
    rw [haτ]
    have : (D : ℂ) + b = 2 * k := by exact_mod_cast hk
    linear_combination (-1 / 2 : ℂ) * this
  refine SetLike.coe_injective (hE.trans ?_)
  rw [h𝒪]
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨m - n * k, n, by push_cast; linear_combination (n : ℂ) * hshift⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨m + n * k, n, by push_cast; linear_combination (-(n : ℂ)) * hshift⟩

/-- **$j(\tau_f) = j(\mathfrak{a}_f)$.** Let $a, b, c \in \mathbb{Z}$ with $a > 0$ and
$D = b^2 - 4ac < 0$, let $\tau$ in the upper half-plane be a root of $a\tau^2 + b\tau + c = 0$,
and let $L$ be a period pair with periods $a$ and $\frac{-b + \sqrt{D}}{2}$
($\sqrt{D} = i\sqrt{|D|}$), whose lattice is $\mathfrak{a}_f$. Then, with Mathlib's
$g_2 = 60 G_4$, $g_3 = 140 G_6$,

$$1728\,\frac{g_2(L)^3}{g_2(L)^3 - 27\,g_3(L)^2} = \frac{E_4(\tau)^3}{\Delta(\tau)}
= \mathrm{jFunction}(\tau).$$

Primitivity of $(a, b, c)$ is not needed.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025, Lecture 15,
Theorem 15.5 (the homothety invariance, from its proof) and Definition 15.7 ("j(τ) = j([1, τ])");
the lattice $\mathfrak{a}_f$ follows the convention of the ATLAS page "Form classes and proper
ideal classes of an imaginary quadratic order". -/
theorem jInvariant_eq_jFunction_of_root {a b c D : ℤ} (ha : 0 < a) (hdisc : discrim a b c = D)
    (hD : D < 0) {τ : ℍ} (hτ : (a : ℂ) * (τ : ℂ) ^ 2 + b * τ + c = 0) {L : PeriodPair}
    (h1 : L.ω₁ = a) (h2 : L.ω₂ = (-b + I * (Real.sqrt |(D : ℝ)| : ℂ)) / 2) :
    1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) = WLight.jFunction τ :=
  jInvariant_eq_of_isHomothetic (lattice_ofTau_eq_inv_smul ha hdisc hD hτ h1 h2).2

/-- **The $j$-function at the root of a form and the $j$-invariant of its ideal.** Let
$f = (a, b, c)$ be integers with $\gcd(a, b, c) = 1$, $a > 0$ and $D = b^2 - 4ac < 0$, let
$\sqrt{D} = i\sqrt{|D|}$, let $\mathcal{O} \subseteq \mathbb{C}$ be a subring whose underlying set
is $\mathbb{Z} + \mathbb{Z}\frac{D + \sqrt{D}}{2}$, let $\tau$ in the upper half-plane be a root of
$a\tau^2 + b\tau + c = 0$, and let $L$ be a period pair with periods $a$ and
$\frac{-b + \sqrt{D}}{2}$, whose lattice is $\mathfrak{a}_f$. Then:

1. $\tau = \frac{-b + \sqrt{D}}{2a}$;
2. $\mathbb{Z} + \mathbb{Z}\tau = a^{-1}\mathfrak{a}_f$, and $\mathbb{Z} + \mathbb{Z}\tau$ is
   homothetic to $\mathfrak{a}_f$;
3. the endomorphism rings of $\mathbb{Z} + \mathbb{Z}\tau$ and of $\mathfrak{a}_f$ are both
   $\mathcal{O}$;
4. $1728\, g_2^3/(g_2^3 - 27 g_3^2)$ takes the value
   $\mathrm{jFunction}(\tau) = E_4(\tau)^3/\Delta(\tau)$ both at $\mathbb{Z} + \mathbb{Z}\tau$ and
   at $\mathfrak{a}_f$.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025, Lecture 15,
Theorem 15.5 and Definition 15.7, and Lecture 17, proof of Theorem 17.10; the lattice
$\mathfrak{a}_f$ follows the convention of the ATLAS page "Form classes and proper ideal classes of
an imaginary quadratic order". -/
theorem jFunction_root_eq_jInvariant {a b c D : ℤ} (hprim : Int.gcd (Int.gcd a b : ℤ) c = 1)
    (ha : 0 < a) (hdisc : discrim a b c = D) (hD : D < 0) {𝒪 : Subring ℂ}
    (h𝒪 : (𝒪 : Set ℂ) = {z | ∃ m n : ℤ, z = m + n * ((D + I * (Real.sqrt |(D : ℝ)| : ℂ)) / 2)})
    {τ : ℍ} (hτ : (a : ℂ) * (τ : ℂ) ^ 2 + b * τ + c = 0) {L : PeriodPair} (h1 : L.ω₁ = a)
    (h2 : L.ω₂ = (-b + I * (Real.sqrt |(D : ℝ)| : ℂ)) / 2) :
    (τ : ℂ) = (-b + I * (Real.sqrt |(D : ℝ)| : ℂ)) / (2 * a) ∧
      ((ofTau τ τ.im_pos.ne').lattice : Set ℂ) = (a : ℂ)⁻¹ • (L.lattice : Set ℂ) ∧
      (ofTau τ τ.im_pos.ne').IsHomothetic L ∧
      (ofTau τ τ.im_pos.ne').IsProperIdeal 𝒪 ∧ L.IsProperIdeal 𝒪 ∧
      1728 * (ofTau τ τ.im_pos.ne').g₂ ^ 3 /
          ((ofTau τ τ.im_pos.ne').g₂ ^ 3 - 27 * (ofTau τ τ.im_pos.ne').g₃ ^ 2) =
        WLight.jFunction τ ∧
      1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) = WLight.jFunction τ := by
  obtain ⟨hlat, hhom⟩ := lattice_ofTau_eq_inv_smul ha hdisc hD hτ h1 h2
  have hprop := isProperIdeal_ofTau_of_root hprim ha hdisc hD h𝒪 hτ
  exact ⟨coe_eq_of_root ha hdisc hD hτ, hlat, hhom, hprop, hhom.endomorphismRing_eq.trans hprop,
    PeriodPair.jInvariant_ofTau_eq_jFunction τ, jInvariant_eq_of_isHomothetic hhom⟩

/-- **The $j$-invariants of the proper ideal classes are the values $j(\tau_f)$ at reduced
forms.** Let $D$ be an imaginary quadratic discriminant ($D < 0$, $D \equiv 0, 1 \pmod 4$), let
$\sqrt{D} = i\sqrt{|D|}$, and let $\mathcal{O} \subseteq \mathbb{C}$ be a subring whose underlying
set is $\mathbb{Z} + \mathbb{Z}\frac{D + \sqrt{D}}{2}$. Then for every period pair $L$ that is a
proper ideal of $\mathcal{O}$ there is exactly one integer triple $f = (a, b, c)$ that is a Gauss
reduced form ($|b| \le a \le c$, with $b \ge 0$ if $|b| = a$ or $a = c$) with
$\gcd(a, b, c) = 1$ and $b^2 - 4ac = D$ for which there exists a root $\tau_f$ of
$a\tau^2 + b\tau + c = 0$ in the upper half-plane such that both $\mathbb{Z} + \mathbb{Z}\tau_f$ is
homothetic to $L$ and $1728\, g_2(L)^3/(g_2(L)^3 - 27 g_3(L)^2) = \mathrm{jFunction}(\tau_f)$.

The uniqueness is among forms having such a root with both properties. The root of a form in the
upper half-plane is itself unique (`BinaryQuadraticForm.root_unique`).

Together with `BinaryQuadraticForm.isProperIdeal_ofTau_of_root` (each
$\mathbb{Z} + \mathbb{Z}\tau_f$ is a proper ideal), this says that as $f$ runs over the reduced
primitive forms of discriminant $D$, the values $j(\tau_f)$ are the $j$-invariants of the homothety
classes of proper $\mathcal{O}$-ideals, one form for each class. That these values are pairwise
distinct (the converse of Theorem 15.5) is not proved here.

Source: the page "Form classes and proper ideal classes of an imaginary quadratic order"; Andrew V.
Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025, Lecture 21, §21.7 (the
correspondence of proper O-ideals with "Reduced primitive positive definite binary quadratic forms
of discriminant D"), with Lecture 15, Theorem 15.5 and Definition 15.7. The deduction from
`PeriodPair.exists_root_of_isProperIdeal` and `ModularGroup.exists_smul_mem_halfOpen_and_eq` is
written out here. -/
theorem existsUnique_reduced_of_isProperIdeal {D : ℤ}
    (hD : ImaginaryQuadraticDiscriminant.IsImaginaryQuadraticDiscriminant D) {𝒪 : Subring ℂ}
    (h𝒪 : (𝒪 : Set ℂ) = {z | ∃ m n : ℤ, z = m + n * ((D + I * (Real.sqrt |(D : ℝ)| : ℂ)) / 2)})
    {L : PeriodPair} (hL : L.IsProperIdeal 𝒪) :
    ∃! f : ℤ × ℤ × ℤ, IsGaussReduced f.1 f.2.1 f.2.2 ∧
      Int.gcd (Int.gcd f.1 f.2.1 : ℤ) f.2.2 = 1 ∧ discrim f.1 f.2.1 f.2.2 = D ∧
      ∃ τ : ℍ, (f.1 : ℂ) * (τ : ℂ) ^ 2 + f.2.1 * τ + f.2.2 = 0 ∧
        (ofTau τ τ.im_pos.ne').IsHomothetic L ∧
        1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) = WLight.jFunction τ := by
  obtain ⟨hω, -, hdiscω, -⟩ := order_of_discriminant hD
  have h𝒪' : (𝒪 : Set ℂ) = (ofTau _ hω).lattice := by
    rw [h𝒪]; ext z; simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_lattice_ofTau]
  obtain ⟨a, b, c, τ, hprim, ha, hd, hroot, hhom, -⟩ :=
    exists_root_of_isProperIdeal hω h𝒪' hdiscω hL
  have hdn : discrim a b c < 0 := by rw [hd]; exact hD.1
  obtain ⟨⟨γ, hγ⟩, -⟩ := ModularGroup.exists_smul_mem_halfOpen_and_eq τ
  obtain ⟨hgp, hgd, -, hga, hgr⟩ := substitute_root (f := (a, b, c)) hprim ha hdn hroot γ⁻¹
  rw [inv_inv] at hgr
  have hgd' : discrim (substitute (a, b, c) γ⁻¹).1 (substitute (a, b, c) γ⁻¹).2.1
      (substitute (a, b, c) γ⁻¹).2.2 = D := hgd.trans hd
  have hgred := (isGaussReduced_iff_root_mem hga (by rw [hgd']; exact hD.1) hgr).mpr hγ
  have hhom' : (ofTau (γ • τ : ℍ) (γ • τ).im_pos.ne').IsHomothetic L :=
    ((isHomothetic_ofTau_iff τ (γ • τ)).mpr ⟨γ, rfl⟩).symm.trans hhom
  refine ⟨substitute (a, b, c) γ⁻¹,
    ⟨hgred, hgp, hgd', γ • τ, hgr, hhom', jInvariant_eq_of_isHomothetic hhom'⟩, ?_⟩
  rintro g ⟨hgred', hgp', -, τ', hroot', hhom'', -⟩
  exact eq_of_isGaussReduced_of_isHomothetic hgp' hgp hgred' hgred hroot' hgr
    (hhom''.trans hhom'.symm)

end BinaryQuadraticForm
