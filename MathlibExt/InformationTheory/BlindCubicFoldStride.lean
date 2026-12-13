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
# Unknown stride in central-product fold readings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan records polynomial evaluations. The stride and individual
symbols of these real three-site readouts are hidden.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.BlindCubicFoldStride

/-- **Central square less the outer product of three equally spaced cubic symbols.**
For a real cubic $a(x-b)^3+c(x-b)+d$, the coefficient $a$ is the leading
coefficient, $b$ the inflection location, and $c,d$ the slope and height
there. The scanner centers a fold at $x$ with displacement $h$ on either side.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes messages by polynomial evaluations. This real
scanner retains only a quadratic contrast of three evaluations. -/
noncomputable def fold (a b c d h x : ℝ) :=
  let f := fun y : ℝ ↦ a*(y-b)^3+c*(y-b)+d
  (f x)^2-f (x-h)*f (x+h)

private noncomputable def curve (a b c d h x : ℝ) := h^2*(3*a^2*(x-b)^4-3*a^2*h^2*(x-b)^2-
  6*a*d*(x-b)+(a*h^2+c)^2)

private theorem expand (a b c d h x : ℝ) : fold a b c d h x=curve a b c d h x := by
  unfold curve fold; ring

/-- **Five centers reveal a hidden stride but can reflect the inflection slope.**
Both real cubics have positive leading coefficient and both strides are positive.
Compare their readings at zero, plus and minus one, and plus and minus two.
Equality fixes the stride, inflection location, leading coefficient and height.
The slope is fixed or reflected about minus the leading coefficient times the
squared stride. Both alternatives suffice at every center. A second positive
reference stride different from the first, even if its rival is also unknown,
removes the slope ambiguity using the same five centers.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan represents a word by field evaluations. Here an
unreported real displacement and the cubic parameters must be separated from folded products. -/
theorem recover (a b c d h A B C D H : ℝ) (pos : 0 < a ∧ 0 < A ∧ 0 < h ∧ 0 < H) :
    let same := fun h H ↦ ∀ x : ℝ,x=0 ∨ x=1 ∨ x= -1 ∨ x=2 ∨ x= -2 →
      fold a b c d h x=fold A B C D H x
    (same h H ↔ a=A ∧ b=B ∧ d=D ∧ h=H ∧ (C=c ∨ C= -2*a*h^2-c)) ∧
      ∀ k K : ℝ,0<k → 0<K → k≠h → same h H → same k K → c=C ∧ k=K := by
  intro same
  have classify (h H : ℝ) (ph : 0<h) (pH : 0<H) :
      same h H ↔ a=A ∧ b=B ∧ d=D ∧ h=H ∧ (C=c ∨ C= -2*a*h^2-c) := by
    constructor
    · intro eq; dsimp only [same] at eq; simp_rw [expand] at eq
      have z := eq 0 (by norm_num); have p := eq 1 (by norm_num); have m := eq (-1) (by norm_num)
      have q := eq 2 (by norm_num); have n := eq (-2) (by norm_num)
      dsimp only [curve] at z p m q n
      have top : h^2*a^2=H^2*A^2 := by linear_combination (q+n-4*p-4*m+6*z)/72
      have ctr : b=B := by
        apply mul_left_cancel₀ (mul_pos (sq_pos_of_pos ph) (sq_pos_of_pos pos.1)).ne'
        linear_combination -(q-n-2*p+2*m)/144-B*top
      subst B
      have step : h^2=H^2 := by
        apply mul_left_cancel₀ (mul_pos (sq_pos_of_pos ph) (sq_pos_of_pos pos.1)).ne'
        linear_combination -(p+m-2*z)/6+(6*b^2+1-H^2)*top
      have hh : h=H := by nlinarith only [step,ph,pH]
      subst H
      have aa : a=A := by
        have t := mul_left_cancel₀ (sq_pos_of_pos ph).ne' top
        nlinarith only [t,pos.1,pos.2.1]
      subst A
      have dd : d=D := by
        apply mul_left_cancel₀ (mul_pos (sq_pos_of_pos ph) pos.1).ne'; linear_combination -(p-m)/12
      subst D
      have slope : (a*h^2+c)^2=(a*h^2+C)^2 := by
        apply mul_left_cancel₀ (sq_pos_of_pos ph).ne'; linear_combination z
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp slope with e|e
      · exact ⟨rfl,rfl,rfl,rfl,Or.inl (by linarith only [e])⟩
      · exact ⟨rfl,rfl,rfl,rfl,Or.inr (by linarith only [e])⟩
    · rintro ⟨rfl,rfl,rfl,rfl,rfl|rfl⟩ x _
      · rfl
      · rw [expand,expand]; unfold curve; ring
  refine ⟨classify h H pos.2.2.1 pos.2.2.2,?_⟩
  intro k K pk pK ne old new
  obtain ⟨_,_,_,_,s⟩ := (classify h H pos.2.2.1 pos.2.2.2).mp old
  obtain ⟨_,_,_,e,t⟩ := (classify k K pk pK).mp new
  refine ⟨?_,e⟩
  rcases s with s|s
  · exact s.symm
  rcases t with t|t
  · exact t.symm
  have sq : k^2=h^2 := by apply mul_left_cancel₀ pos.1.ne'; linear_combination (t-s)/2
  exact (ne (by nlinarith only [sq,pk,pos.2.2.1])).elim

end MathlibExt.InformationTheory.BlindCubicFoldStride
