/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Three-read calibration of a hidden binary walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition matrices and powers, pp. 35–37. Vadhan describes transition
matrices of finite walks. The binary hidden-observation model and its moment inversion are proved
here.
-/

@[expose] public section
namespace MathlibExt.Probability.HiddenBitThreeReadCalibration
open Finset

/-- **Transition table of a stationary hidden bit.** Write $p$ for its mass at true
and $r$ for its persistence coefficient. A transition mixes the equilibrium row with
the identity row. Negative persistence is permitted when the resulting entries remain
nonnegative.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition matrices and powers, pp. 35–37. Vadhan describes finite walk
matrices. This two-state parametrization is used for an identification question with noisy
readings. -/
noncomputable def step (p r : ℝ) (i j : Bool) :=
  (1-r)*(if j then p else 1-p)+r*(if i=j then 1 else 0)

/-- **Three-read moment inversion.** Let low and high be the strictly ordered
conditional means of readings in the two hidden states, and let the positive stationary
bit masses be $1-p,p$. With conditionally independent emissions, the path-weighted
products of centered emission means are the centered products of readings at distinct
times. The lag-two to lag-one ratio recovers nonzero persistence. Normalizing the
three-read product then recovers the emission gap, the hidden mass and both emission
means. The algebra is valid without a convergence hypothesis; the walk interpretation
requires nonnegative transition entries and the emission interpretation requires the
indicated conditional moments.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition matrices and powers, pp. 35–37. Vadhan gives the matrix law of a
finite walk. The noisy binary moment identities and parameter recovery from three reads are
proved here. -/
theorem calibrate (p r l h : ℝ) (pp : 0 < p) (pu : p < 1) (pr : r ≠ 0) (sep : l < h) :
    let π := fun i : Bool ↦ if i then p else 1-p
    let f := fun i : Bool ↦ if i then h else l
    let m := ∑ i,π i*f i; let d := fun i ↦ f i-m
    let path := fun i j k ↦ π i*step p r i j*step p r j k
    let c1 := ∑ i,∑ j,π i*step p r i j*d i*d j
    let c2 := ∑ i,∑ j,∑ k,path i j k*d i*d k
    let c3 := ∑ i,∑ j,∑ k,path i j k*d i*d j*d k
    let ρ := c2/c1; let v := c1/ρ; let b := c3/(ρ^2*v)
    let g := Real.sqrt (b^2+4*v)
    ρ=r ∧ 0<v ∧ g=h-l ∧ p=(1-b/g)/2 ∧ l=m-p*g ∧ h=m+(1-p)*g := by
  intro π f m d path c1 c2 c3 ρ v b g
  have mean : m=l+p*(h-l) := by simp [m,π,f,Fintype.sum_bool]; ring
  let A := p*(1-p)*(h-l)^2
  have pos : 0<A := mul_pos (mul_pos pp (sub_pos.mpr pu)) (sq_pos_of_pos (sub_pos.mpr sep))
  have a1 : c1=r*A := by dsimp [c1,step,d,π,f,A]; rw [mean]; simp; ring
  have a2 : c2=r^2*A := by dsimp [c2,path,step,d,π,f,A]; rw [mean]; simp; ring
  have a3 : c3=r^2*A*((1-2*p)*(h-l)) := by
    dsimp [c3,path,step,d,π,f,A]; rw [mean]; simp; ring
  have rr : ρ=r := by dsimp [ρ]; rw [a1,a2]; field_simp [pr,pos.ne']
  have vv : v=A := by dsimp only [v]; rw [rr,a1]; field_simp [pr]
  have bb : b=(1-2*p)*(h-l) := by dsimp only [b]; rw [rr,vv,a3]; field_simp [pr,pos.ne']
  have gg : g=h-l := by
    dsimp only [g]; rw [bb,vv,show ((1-2*p)*(h-l))^2+4*A=(h-l)^2 by dsimp [A]; ring]
    exact Real.sqrt_sq (sub_nonneg.mpr sep.le)
  refine ⟨rr,vv ▸ pos,gg,?_,?_,?_⟩
  · rw [bb,gg]; field_simp [(sub_pos.mpr sep).ne']; ring
  · rw [gg,mean]; ring
  · rw [gg,mean]; ring

end MathlibExt.Probability.HiddenBitThreeReadCalibration
