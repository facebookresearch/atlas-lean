/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Two-context calibration from binary reader pairs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, repeated decisions, pp. 19–23; §3.5.4, pair moments, pp. 68–69. Vadhan treats random
decisions and pair moments. The shared-reader two-context model and its inverse formulas are
proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.DualContextReaderCalibration

/-- **Mean response in one mixture context.** Linearly mix the low and high class
response probabilities using the proportion of high-class inputs in that context.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, repeated decisions, pp. 19–23; §3.5.4, pair moments, pp. 68–69. Vadhan discusses
randomized binary decisions. This model includes a common unobserved input class. -/
noncomputable def mean (p l h : ℝ) := (1-p)*l+p*h

/-- **Two-context recovery of two binary reader channels.** Both class-conditional
reader means increase with the latent bit and the second context has a larger high-bit
proportion. Assume that the readers are independent within each latent class so that
the joint positive probability mixes the two within-class products. Four marginal means
and both covariances then recover the latent proportions and all four conditional reader
means. The formulas also hold at pure contexts and do not divide by a covariance.
For a probability interpretation all proportions and response probabilities lie in the
unit interval; the inversion itself only uses the indicated strict orderings.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, repeated decisions, pp. 19–23; §3.5.4, pair moments, pp. 68–69. Vadhan discusses
repeated decisions and pair moments. The two-context latent-input identification result and its
explicit formulas are proved here. -/
theorem recover (p q l h u v : ℝ) (pq : p < q) (lh : l < h) (uv : u < v) :
    let X := fun t ↦ mean t l h; let Y := fun t ↦ mean t u v
    let C := fun t ↦ mean t (l*u) (h*v)-X t*Y t
    let dx := X q-X p; let dy := Y q-Y p; let D := dx*dy
    let B := 1+(C q-C p)/D
    let δ := 1/Real.sqrt (B^2+4*C p/D)
    let t := (1-B*δ)/2; let α := dx/δ; let β := dy/δ
    δ=q-p ∧ t=p ∧ t+δ=q ∧ X p-t*α=l ∧ X p+(1-t)*α=h ∧
      Y p-t*β=u ∧ Y p+(1-t)*β=v := by
  intro X Y C dx dy D B δ t α β
  have dpos : 0<q-p := sub_pos.mpr pq
  have a : h-l≠0 := (sub_pos.mpr lh).ne'; have b : v-u≠0 := (sub_pos.mpr uv).ne'
  have x : dx=(q-p)*(h-l) := by dsimp [dx,X,mean]; ring
  have y : dy=(q-p)*(v-u) := by dsimp [dy,Y,mean]; ring
  have c t : C t=t*(1-t)*(h-l)*(v-u) := by dsimp [C,X,Y,mean]; ring
  have d : D=(q-p)^2*((h-l)*(v-u)) := by dsimp only [D]; rw [x,y]; ring
  have slope : B=(1-2*p)/(q-p) := by dsimp only [B]; rw [d,c,c]; field_simp [dpos.ne',a,b]; ring
  have disc : B^2+4*C p/D=(1/(q-p))^2 := by rw [slope,c,d]; field_simp [dpos.ne',a,b]; ring
  have delta : δ=q-p := by dsimp only [δ]; rw [disc,Real.sqrt_sq (one_div_nonneg.mpr dpos.le)]; simp
  have tval : t=p := by dsimp only [t]; rw [slope,delta,div_mul_cancel₀ _ dpos.ne']; ring
  have aval : α=h-l := by dsimp only [α]; rw [x,delta]; field_simp
  have bval : β=v-u := by dsimp only [β]; rw [y,delta]; field_simp
  rw [delta,tval,aval,bval]; dsimp [X,Y,mean]; ring_nf; simp

end MathlibExt.Probability.DualContextReaderCalibration
