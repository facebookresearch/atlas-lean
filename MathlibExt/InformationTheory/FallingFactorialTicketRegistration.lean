/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Independent calibration of falling-factorial ticket reports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan represents a flat source by a uniform finite support. The
same-label sampling registers and their inverse are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.FallingFactorialTicketRegistration

/-- **Three independently calibrated same-label ticket counts.** For a label with
$n$ tickets, the first three falling factorials count ordered distinct draws of
that label. Each factor may be divided by its own sampling denominator and then
read behind a separate gain and additive floor. These are absorbed in $g,h,k$
and $a,b,c$. The formulas extend polynomially to real capacities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan uses uniform tickets to describe flat sources. The three
calibrated without-replacement coincidence counts are defined here. -/
def scan (n g h k a b c : ℝ) :=
  (a+g*n,b+h*n*(n-1),c+k*n*(n-1)*(n-2))

private theorem cubic (f : ℕ → ℝ) (sep : ∀ i < 4, ∀ j < i, f i ≠ f j) (a b c d : ℝ)
    (h : ∀ i < 4, a * f i ^ 3 + b * f i ^ 2 + c * f i + d = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have one i (hi : i < 4) (l : 0 < i) : a*(f i^2+f i*f 0+f 0^2)+b*(f i+f 0)+c=0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (sep i hi 0 l))
    linear_combination h i hi-h 0 (by decide)
  have two i (hi : i < 4) (l : 1 < i) : a*(f i+f 1+f 0)+b=0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (sep i hi 1 l))
    linear_combination one i hi (by omega)-one 1 (by decide) (by decide)
  have three : a=0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (sep 3 (by decide) 2 (by decide)))
    linear_combination two 3 (by decide) (by decide)-two 2 (by decide) (by decide)
  subst a; have B := two 2 (by decide) (by decide); simp only [zero_mul,zero_add] at B; subst b
  have C := one 1 (by decide) (by decide); simp only [zero_mul,zero_add] at C; subst c
  exact ⟨rfl,rfl,rfl,by simpa using h 0 (by decide)⟩

/-- **Independently offset factorial readings identify the absolute ticket scale.**
Four named labels have pairwise distinct reference capacities. The common meter
for each order has nonzero gain in each fit, and the offsets need not agree
between orders. Agreement at every label fixes all capacities, gains and offsets.
Discarding order three permits different positive integral capacities agreeing at
every index on the first two instruments, even across arbitrarily many labels.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan describes a flat source through its support. The
identification under independent offsets and the integral two-order ambiguity are derived here.
-/
theorem identify {I : Type*} (x X : I → ℝ) (o : ℕ → I)
    (sep : ∀ i < 4, ∀ j < i, x (o i) ≠ x (o j)) (g h k a b c G H K A B C : ℝ)
    (gain : g ≠ 0 ∧ G ≠ 0 ∧ H ≠ 0 ∧ K ≠ 0) :
    ((∀ i,scan (x i) g h k a b c=scan (X i) G H K A B C) ↔
      x=X ∧ g=G ∧ h=H ∧ k=K ∧ a=A ∧ b=B ∧ c=C) ∧
      ∀ n : ℕ,let v := scan (n+1) 3 9 1 0 0 0
              let w := scan (3*n+2) 1 1 1 1 (-2) 0
              v.1=w.1 ∧ v.2.1=w.2.1 := by
  constructor
  · constructor
    · intro obs; let s := g/G; let t := (a-A)/G; have ns : s≠0 := div_ne_zero gain.1 gain.2.1
      have reg i : X i=s*x i+t := by
        have e := congrArg Prod.fst (obs i); dsimp only [scan] at e
        dsimp only [s,t]; field_simp [gain.2.1]; linear_combination -e
      have p i := congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.1) (obs (o i))
      have q i := congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.2) (obs (o i))
      dsimp only [scan] at p q; simp only [reg] at p q
      have z := cubic (fun i ↦ x (o i)) sep 0 (h-H*s^2) (-h-H*s*(2*t-1)) (b-B-H*t*(t-1))
        (by intro i _; linear_combination p i)
      have v := cubic (fun i ↦ x (o i)) sep (k-K*s^3) (-3*k-K*s^2*(3*t-3))
        (2*k-K*s*(3*t^2-6*t+2)) (c-C-K*t*(t-1)*(t-2)) (by intro i _; linear_combination q i)
      have l : s+2*t-1=0 := by
        apply mul_left_cancel₀ (mul_ne_zero gain.2.2.1 ns); linear_combination -z.2.1-z.2.2.1
      have m : s+t-1=0 := by
        apply mul_left_cancel₀ (mul_ne_zero gain.2.2.2 (pow_ne_zero 2 ns))
        linear_combination -v.1-v.2.1/3
      have ss : s=1 := by linarith only [l,m]
      have tt : t=0 := by linarith
      have xx : x=X := funext fun i ↦ by simpa [ss,tt] using (reg i).symm
      have gg : g=G := (div_eq_one_iff_eq gain.2.1).mp ss
      have aa : a=A := sub_eq_zero.mp ((div_eq_zero_iff.mp tt).resolve_right gain.2.1)
      simp only [ss,tt,one_pow,mul_one,zero_mul,mul_zero,sub_zero] at z v
      exact ⟨xx,gg,sub_eq_zero.mp z.2.1,sub_eq_zero.mp v.1,aa,
        sub_eq_zero.mp z.2.2.2,sub_eq_zero.mp v.2.2.2⟩
    · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ _; rfl
  · intro n v w; dsimp only [v,w,scan]; constructor <;> ring

end MathlibExt.InformationTheory.FallingFactorialTicketRegistration
