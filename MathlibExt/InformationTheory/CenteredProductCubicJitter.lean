/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Insert
import Mathlib.Tactic

/-!
# Blind jitter in paired cubic evaluations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan defines words using polynomial evaluations over finite
fields. The real centered-product readout and finite cubic-word inverse are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CenteredProductCubicJitter

/-- **Product readout at a symmetric cubic-word probe.** A pedestal depending on the
key is shared by all doses. The two factors come from evaluations on opposite sides
of the key at the indicated displacement; neither factor is individually available.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes by polynomial evaluations. This real cubic-word
product with an unknown displacement and additive pedestal is defined here. -/
def pulse (a b c d x h z : ℝ) :=
  let v := fun t ↦ a*t^3+b*t^2+c*t+d
  v (x+h)*v (x-h)+z

private def delta (a b c d h x : ℝ) :=
  h^2*(-3*a^2*x^4-4*a*b*x^3-2*b^2*x^2+(6*a*d-2*b*c)*x+2*b*d-c^2)+
    h^4*(3*a^2*x^2+2*a*b*x+b^2-2*a*c)-a^2*h^6

private theorem peel (a b c d A B C D h k : ℝ) (ph : 0 < h) (pk : 0 < k) (na : a ≠ 0)
    (one : ∀ x ∈ ({-2,-1,0,1,2} : Finset ℝ), delta a b c d h x = delta A B C D k x)
    (two : ∀ x ∈ ({-2,-1,0,1,2} : Finset ℝ), delta a b c d (2 * h) x = delta A B C D (2 * k) x) :
    h=k ∧ ((a=A ∧ b=B ∧ c=C ∧ d=D) ∨ (a= -A ∧ b= -B ∧ c= -C ∧ d= -D)) := by
  have u := one 0 (by norm_num); have l := one (-1) (by norm_num); have r := one 1 (by norm_num)
  have L := one (-2) (by norm_num); have R := one 2 (by norm_num)
  have v := two 0 (by norm_num); have ll := two (-1) (by norm_num); have rr := two 1 (by norm_num)
  dsimp only [delta] at u l r L R v ll rr
  have top : a^2*h^2=A^2*k^2 := by linear_combination -(R+L-4*r-4*l+6*u)/72
  have mid : a^2*h^4=A^2*k^4 := by linear_combination (rr+ll-2*v-4*(r+l-2*u))/72
  have pos : 0<a^2*h^2 := mul_pos (sq_pos_of_ne_zero na) (sq_pos_of_pos ph)
  have sc : a^2*h^2*(h^2-k^2)=0 := by linear_combination mid-k^2*top
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp sc).resolve_left pos.ne')
  have hk := (pow_left_inj₀ ph.le pk.le (by decide : 2≠0)).mp eq; subst k
  have aa : a^2=A^2 := mul_right_cancel₀ (pow_ne_zero 2 ph.ne') top
  have cross : a*b=A*B := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ph.ne' : h^2≠0)
    linear_combination -(R-L-2*r+2*l)/48
  have ac (bb : b^2=B^2) : a*c=A*C := by
    apply mul_right_cancel₀ (pow_ne_zero 4 ph.ne' : h^4≠0)
    linear_combination -(v-4*u)/24 + h^4*bb/2 - (5/2)*h^6*aa
  have ad (bc : b*c=B*C) : a*d=A*D := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ph.ne' : h^2≠0)
    linear_combination (r-l)/12 + (2*h^2-h^4)*cross/3 + h^2*bc/3
  refine ⟨rfl,?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp aa with eq|eq
  · subst A; have b0 := mul_left_cancel₀ na cross; subst B; have c0 := mul_left_cancel₀ na (ac rfl)
    subst C; exact .inl ⟨rfl,rfl,rfl,mul_left_cancel₀ na (ad rfl)⟩
  · have b0 : b= -B := by
      apply mul_left_cancel₀ na
      calc a*b=A*B := cross
           _=a*(-B) := by rw [eq]; ring
    have bb : b^2=B^2 := by rw [b0]; ring
    have c0 : c= -C := by
      apply mul_left_cancel₀ na
      calc a*c=A*C := ac bb
           _=a*(-C) := by rw [eq]; ring
    have bc : b*c=B*C := by rw [b0,c0]; ring
    have d0 : d= -D := by
      apply mul_left_cancel₀ na
      calc a*d=A*D := ad bc
           _=a*(-D) := by rw [eq]; ring
    exact .inr ⟨eq,b0,c0,d0⟩

/-- **Three masked doses on five keys determine the jitter and cubic up to sign.**
The displacements are zero, $h$ and $2h$ at each key. The reference has a genuine
cubic term and both fitted jitter scales are positive. Equal products with arbitrary
key pedestals force equal scales, a single common sign for all coefficients, and
identical pedestals on observed keys. Conversely these are all ambiguities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses finite-field polynomial words. The five-key inverse
for masked products of real cubic evaluations is derived here. -/
theorem identify (a b c d A B C D h k : ℝ) (z Z : ℝ → ℝ) (na : a ≠ 0) (ph : 0 < h) (pk : 0 < k) :
    let S : Finset ℝ := {-2,-1,0,1,2}
    (∀ x∈S,∀ t∈({0,1,2}:Finset ℝ),pulse a b c d x (t*h) (z x)=pulse A B C D x (t*k) (Z x)) ↔
      h=k ∧ ((a=A ∧ b=B ∧ c=C ∧ d=D) ∨ (a= -A ∧ b= -B ∧ c= -C ∧ d= -D)) ∧ ∀ x∈S,z x=Z x := by
  intro S
  have subtract a b c d x s z : pulse a b c d x s z-pulse a b c d x 0 z=delta a b c d s x := by
    dsimp [pulse,delta]; ring
  constructor
  · intro obs
    have eq t (ht : t∈({0,1,2} : Finset ℝ)) x (hx : x∈S) :
        delta a b c d (t*h) x=delta A B C D (t*k) x := by
      rw [←subtract a b c d x _ (z x),←subtract A B C D x _ (Z x),obs x hx t ht]
      have e := obs x hx 0 (by norm_num); simp only [zero_mul] at e; rw [e]
    obtain ⟨e,sgn⟩ := peel a b c d A B C D h k ph pk na
      (by simpa only [one_mul] using eq 1 (by norm_num)) (eq 2 (by norm_num))
    refine ⟨e,sgn,?_⟩; intro x hx; have u := obs x hx 0 (by norm_num)
    rcases sgn with ⟨rfl,rfl,rfl,rfl⟩|⟨v,w,f,g⟩ <;> dsimp [pulse] at u
    · linear_combination u
    · rw [v,w,f,g] at u; linear_combination u
  · rintro ⟨rfl,s,e⟩ x hx t _; rw [e x hx]; rcases s with ⟨rfl,rfl,rfl,rfl⟩|⟨v,w,f,g⟩
    · rfl
    · rw [v,w,f,g]; dsimp [pulse]; ring

end MathlibExt.InformationTheory.CenteredProductCubicJitter
