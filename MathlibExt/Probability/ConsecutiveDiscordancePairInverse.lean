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
# Conditioned orientations of two successive unequal pairs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition matrices, pp. 35–37; §6.1.1, independent bits, p. 170. Vadhan
distinguishes independent bits from dependent sources and defines finite walk kernels. The
four-bit retained orientation table and its inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.ConsecutiveDiscordancePairInverse

/-- **Orientation table for two consecutive discordant bit pairs.** In a stationary
binary chain let $a$ be the zero-to-one probability and $b$ the one-to-zero probability.
Record zero-one or one-zero separately for bits one and two, then bits three and four. Up
to a common stationary flow factor the four probabilities are the products below; their
sum also absorbs conditioning on retention of both pairs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition matrices, pp. 35–37; §6.1.1, independent bits, p. 170. Vadhan
defines the finite transition matrix. The consecutive unequal-pair experiment and its relative
cell weights are defined here. -/
def table (a b : ℝ) (i j : Bool) :=
  if i=j then a*b else if i then a*(1-a) else b*(1-b)

/-- **Two retained orientations identify non-iid binary transition rates.** Assume
both transition rates are strictly interior and the initial law is stationary. Compare
the joint table only up to a positive common factor, so no fraction of retained blocks is
needed. Ratios of opposite orientations to matching orientations determine both rates
unless their sum is one. At sum one every interior iid bias gives the same uniform retained
table, and that is the only exceptional fiber. The stationary prefix flow is shared by
both orientations, as required for the unnormalized table formula.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition matrices, pp. 35–37; §6.1.1, independent bits, p. 170. Vadhan uses
walk matrices and contrasts independent bits with dependent sources. The conditioned orientation
calibration is proved here. -/
theorem identify (a b : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    let T := table a b; let u := T false true/T false false; let v := T true false/T true true
    (∀ p q : ℝ,p*a=q*b →
      p*a*b*a=p*a*T false false ∧ p*a*(1-b)*b=p*a*T false true ∧
      q*b*(1-a)*a=p*a*T true false ∧ q*b*a*b=p*a*T true true) ∧
      (a+b≠1 → a=(1-v)/(1-u*v) ∧ b=(1-u)/(1-u*v)) ∧
      (∀ x y : ℝ,x∈Set.Ioo (0:ℝ) 1 → y∈Set.Ioo (0:ℝ) 1 →
        ((∃ z : ℝ,0 < z ∧ ∀ i j,table x y i j=z*T i j) ↔
          (x=a ∧ y=b) ∨ (a+b=1 ∧ x+y=1))) := by
  intro T u v
  have uv : u=(1-b)/a ∧ v=(1-a)/b := by
    dsimp [u,v,T,table]; constructor <;> field_simp [ha.1.ne',hb.1.ne']
  have eqs : u*a+b=1 ∧ v*b+a=1 := by
    rw [uv.1,uv.2]; constructor <;> field_simp [ha.1.ne',hb.1.ne'] <;> ring
  have nz (ne : a+b≠1) : 1-u*v≠0 := by
    intro h; apply ne; rw [uv.1,uv.2] at h; field_simp [ha.1.ne',hb.1.ne'] at h; nlinarith only [h]
  refine ⟨?_,?_,?_⟩
  · intro p q h; dsimp [T,table]; rw [h]; exact ⟨by ring,by ring,by ring,by ring⟩
  · intro ne; constructor <;> apply (eq_div_iff (nz ne)).mpr
    · linear_combination eqs.2-v*eqs.1
    · linear_combination eqs.1-u*eqs.2
  · intro x y hx hy; constructor
    · rintro ⟨z,pz,obs⟩; have d := obs false false; have r := obs false true
      have s := obs true false
      dsimp [table,T] at d r s
      have e : (1-y)/x=u ∧ (1-x)/y=v := by
        rw [uv.1,uv.2]; constructor
        · apply (div_eq_div_iff hx.1.ne' ha.1.ne').mpr; apply mul_left_cancel₀ hy.1.ne'
          linear_combination a*r-(1-b)*d
        · apply (div_eq_div_iff hy.1.ne' hb.1.ne').mpr; apply mul_left_cancel₀ hx.1.ne'
          linear_combination b*s-(1-a)*d
      have ex := (div_eq_iff hx.1.ne').mp e.1; have ey := (div_eq_iff hy.1.ne').mp e.2
      by_cases same : a+b=1
      · right; have uu : u=1 := by rw [uv.1]; apply (div_eq_iff ha.1.ne').mpr; linarith
        rw [uu] at ex; exact ⟨same,by linarith⟩
      · left; constructor <;> apply mul_right_cancel₀ (nz same)
        · linear_combination v*ex-ey+v*eqs.1-eqs.2
        · linear_combination u*ey-ex+u*eqs.2-eqs.1
    · rintro (⟨rfl,rfl⟩|⟨h,k⟩)
      · exact ⟨1,zero_lt_one,fun i j ↦ (one_mul _).symm⟩
      · have ea : 1-a=b := by linarith
        have eb : 1-b=a := by linarith
        have ex : 1-x=y := by linarith
        have ey : 1-y=x := by linarith
        refine ⟨(x*y)/(a*b),div_pos (mul_pos hx.1 hy.1) (mul_pos ha.1 hb.1),?_⟩
        intro i j; cases i <;> cases j <;> simp [T,table,ea,eb,ex,ey,mul_comm] <;>
          field_simp [ha.1.ne',hb.1.ne']

end MathlibExt.Probability.ConsecutiveDiscordancePairInverse
