/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Hidden tiers of a tilted collision survey

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, p. 180. Vadhan uses coincidence between independent copies to express collision probability.
Here the copies are drawn under a controllable tilt shared by all atoms within a tier.
-/

@[expose] public section
namespace MathlibExt.Probability.FourTierTiltedCollisionDrift
open Polynomial

/-- **Collision profile of three occupied tiers after a common geometric tilt.**
Normalize the first tier's total weight to one and write $b,c$ for the next
two totals. The tier square sums $u,v,w$ are in the corresponding squared
units. A tilt $t$ multiplies the atom weights by $1,t,t^2$ in the three tiers;
independent coincidences use the sum of the squares of the normalized atom
weights, not the squares of the three tier totals.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, p. 180. Vadhan expresses collision probability by drawing independent copies. Here an
unknown split into smaller atoms persists inside each tier as its total weight is tilted. -/
noncomputable def three (b c u v w t : ℝ) := (u+v*t^2+w*t^4)/(1+b*t+c*t^2)^2

private theorem atoms (m s : ℝ) (pm : 0 < m) (lo : m ^ 2 ≤ 8 * s) (hi : s ≤ m ^ 2) :
    ∃ a b : ℝ,0≤a ∧ 0≤b ∧ a+7*b=m ∧ a^2+7*b^2=s := by
  let d := Real.sqrt ((8*s-m^2)/7); have pd : 0≤d := Real.sqrt_nonneg _
  have zz : d^2=(8*s-m^2)/7 := Real.sq_sqrt (by linarith only [lo])
  have small : d≤m := by nlinarith only [zz,hi,pm,pd,sq_nonneg (d-m)]
  refine ⟨(m+7*d)/8,(m-d)/8,by linarith only [pm,pd],by linarith only [small],by ring,?_⟩
  linear_combination 7*zz/8

/-- **Three positive tier totals are identifiable; four can vary along the entire same curve.**
In both three-tier fits the lowest total is one and the other totals and all
within-tier square sums are positive. Agreement at every positive tilt fixes
the two other totals and all three square sums. For four tiers, every $d$
from one to two gives total weights $(1,1,d,d)$ and the four displayed square
sums. Each tier can be split into one nonnegative atom and seven equal
nonnegative atoms with those sums. All these profiles give the same collision
probability at every positive tilt despite different relative totals.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, p. 180. Vadhan computes collision from individual output masses. Unknown internal splits
here can conceal the size of a whole level, even if every positive tilt is available. -/
theorem tierCount (b c u v w B C U V W : ℝ)
    (live : 0 < b ∧ 0 < c ∧ 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < B ∧ 0 < C ∧ 0 < U ∧ 0 < V ∧ 0 < W) :
    ((∀ t>0,three b c u v w t=three B C U V W t) ↔ b=B ∧ c=C ∧ u=U ∧ v=V ∧ w=W) ∧
      ∀ d∈Set.Icc (1:ℝ) 2,let m : Fin 4 → ℝ := ![1,1,d,d]
        let s : Fin 4 → ℝ := ![1/8,(1+2*d)/8,(2*d+d^2)/8,d^2/8]
        (∀ i,∃ a b : ℝ,0≤a ∧ 0≤b ∧ a+7*b=m i ∧ a^2+7*b^2=s i) ∧
          ∀ t>0,(s 0+s 1*t^2+s 2*t^4+s 3*t^6)/(m 0+m 1*t+m 2*t^2+m 3*t^3)^2=
            (1+t^2)/(8*(1+t)^2) := by
  obtain ⟨pb,pc,pu,pv,pw,pB,pC,pU,pV,pW⟩ := live
  constructor
  · constructor
    · intro obs
      let P (b c : ℝ) : ℝ[X] := monomial 0 1+monomial 1 b+monomial 2 c
      let S (u v w : ℝ) : ℝ[X] := monomial 0 u+monomial 2 v+monomial 4 w
      have eq : S u v w*(P B C)^2=S U V W*(P b c)^2 := by
        apply eq_of_infinite_eval_eq; apply (Set.Ioi_infinite (0:ℝ)).mono; intro t ht
        have pos : 0<t := ht; have o := obs t pos
        change (u+v*t^2+w*t^4)/(1+b*t+c*t^2)^2=(U+V*t^2+W*t^4)/(1+B*t+C*t^2)^2 at o
        have z := (div_eq_div_iff (by positivity) (by positivity)).mp o
        simp only [Set.mem_ofPred_eq,P,S,eval_mul,eval_pow,eval_add,
          eval_monomial,pow_zero,pow_one,mul_one]; exact z
      have calcAt (k : ℕ) := congrArg (fun p : ℝ[X] ↦ p.coeff k) eq
      have z := calcAt 0; have l := calcAt 1; have h := calcAt 7; have endp := calcAt 8
      simp only [P,S,pow_two,mul_add,add_mul,monomial_mul_monomial,coeff_add,
        coeff_monomial,Finsupp.single_apply] at z l h endp
      norm_num at z l h endp
      have eu : u=U := by linear_combination z
      subst U; have eb : b=B := by apply mul_left_cancel₀ pu.ne'; linear_combination -l/2
      subst B; have high : w*C=W*c := by apply mul_left_cancel₀ pb.ne'; linear_combination h/2
      have ec : c=C := by
        apply mul_right_cancel₀ (mul_pos pw pC).ne'; linear_combination c*high-endp
      subst C; have ew := mul_right_cancel₀ pc.ne' high; subst W
      have one := obs 1 (by norm_num); dsimp [three] at one; norm_num at one
      have den : (1+b+c)^2≠0 := (sq_pos_of_pos (by positivity)).ne'
      have same := (div_left_inj₀ den).mp one
      exact ⟨rfl,rfl,rfl,by linarith only [same],rfl⟩
    · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩ _ _; rfl
  · intro d range m s; have pd : 0<d := zero_lt_one.trans_le range.1
    constructor
    · intro i; apply atoms
      all_goals fin_cases i <;> dsimp [m,s] <;>
        nlinarith [range.1,range.2,sq_nonneg d,mul_nonneg pd.le (sub_nonneg.mpr range.1)]
    · intro t pt; dsimp [m,s]; field_simp; ring

end MathlibExt.Probability.FourTierTiltedCollisionDrift
