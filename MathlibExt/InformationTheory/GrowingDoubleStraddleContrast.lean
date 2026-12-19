/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace InformationTheory

private noncomputable def edgeRead (x y a b : ℝ) (n : ℕ) :=
  a+b*(1-(1-x)^n-(1-y)^n+(1-x-y)^n)

private noncomputable def stepFilter (q : ℝ) (f : ℕ → ℝ) (n : ℕ) := f (n+1)-q*f n

private theorem filter_three (x y a b r u v : ℝ) (n : ℕ) :
    stepFilter r (stepFilter u (stepFilter v (stepFilter 1 (edgeRead x y a b)))) n =
      b*(x*((1-x)-r)*((1-x)-u)*((1-x)-v)*(1-x)^n +
        y*((1-y)-r)*((1-y)-u)*((1-y)-v)*(1-y)^n -
        (x+y)*((1-x-y)-r)*((1-x-y)-u)*((1-x-y)-v)*(1-x-y)^n) := by
  simp only [stepFilter,edgeRead,pow_succ]; ring

private theorem propagate {q : ℝ} {f : ℕ → ℝ} (hq : 0 ≤ q) (h0 : 0 ≤ f 0)
    (hp : ∀ n, 0 ≤ stepFilter q f n) : ∀ n, 0 ≤ f n := by
  intro n; induction n with
  | zero => exact h0
  | succ n ih => have h := hp n; unfold stepFilter at h; linarith [mul_nonneg hq ih]

/-- **A double-straddle discrepancy grows at every larger sample size.**
A batch of independent draws must contain a point on each side of a fixed middle interval.
The left and right tail probabilities $x,y$ are positive and sum to at most one. A detector
with a fixed offset and positive gain reports an affine function of the double-straddle
probability. Allow the second model its own offset and gain. Agreement at sizes one, two and
three fixes the offset, total tail mass and gain times tail product. If the first model has
the smaller tail product, its excess reading at size four is twice that common scaled product
times the difference of the tail products. Its excess then grows strictly at every size.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, Exercise I.19, p. 178, for the ordered observations from independent draws.
Proved here: increasing separation after three calibrated matches for a two-tail detector.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem growing_double_straddle_contrast {x y z w a b c d : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) (hs : x + y ≤ 1) (ht : z + w ≤ 1)
    (hb : 0 < b) (hd : 0 < d) :
    let readout := fun (i j α β : ℝ) (n : ℕ) => α+β*(1-(1-i)^n-(1-j)^n+(1-i-j)^n)
    let gap := fun n => readout x y a b n - readout z w c d n
    gap 1=0 → gap 2=0 → gap 3=0 →
      a=c ∧ x+y=z+w ∧ b*(x*y)=d*(z*w) ∧ (x*y<z*w →
        gap 4=2*(b*(x*y))*(z*w-x*y) ∧ ∀ n : ℕ, gap (n+3)<gap (n+4)) := by
  let f := edgeRead x y a b; let g := edgeRead z w c d
  change f 1-g 1=0 → f 2-g 2=0 → f 3-g 3=0 → _
  intro h1 h2 h3
  dsimp [f,g,edgeRead] at h1 h2 h3
  have ac : a=c := by linarith only [h1]
  have pp : b*(x*y)=d*(z*w) := by linear_combination (h2-ac)/2
  have s : x+y=z+w := by
    have e : b*(x*y)*((x+y)-(z+w))=0 := by
      linear_combination (ac-h3)/3 + (2-(z+w))*pp
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pp ▸ (mul_pos hd (mul_pos hz hw)).ne'))
  refine ⟨ac,s,pp,?_⟩; intro lt
  let J := fun n => stepFilter 1 f n - stepFilter 1 g n
  let V := stepFilter (1-w) J; let U := stepFilter (1-z) V
  have hfilter (n : ℕ) : stepFilter (1-x-y) U n =
      b*(x*y)*(z*w-x*y)*((1-x)^n+(1-y)^n) := by
    have sh : 1-z-w=1-x-y := by linarith
    have px : ((1-x)-(1-z))*((1-x)-(1-w))=z*w-x*y := by
      linear_combination x*s
    have py : ((1-y)-(1-z))*((1-y)-(1-w))=z*w-x*y := by
      linear_combination y*s
    have lin : stepFilter (1-x-y) U n =
        stepFilter (1-x-y) (stepFilter (1-z) (stepFilter (1-w) (stepFilter 1 f))) n -
        stepFilter (1-x-y) (stepFilter (1-z) (stepFilter (1-w) (stepFilter 1 g))) n := by
      simp only [U,V,J,stepFilter]; ring
    rw [lin]; unfold f g; rw [filter_three,filter_three,sh];
    simp only [sub_self,mul_zero,zero_mul,sub_zero,add_zero]
    calc
      _ = b*(x*y)*(((1-x)-(1-z))*((1-x)-(1-w))*(1-x)^n +
          ((1-y)-(1-z))*((1-y)-(1-w))*(1-y)^n) := by ring
      _ = _ := by rw [px,py]; ring
  have pR : 0≤1-x-y := by linarith
  have pZ : 0<1-z := by linarith
  have pW : 0<1-w := by linarith
  have X : 0<1-x := by linarith
  have Y : 0<1-y := by linarith
  have grow (n : ℕ) : 0<stepFilter (1-x-y) U n := by
    rw [hfilter]; exact mul_pos (mul_pos (by positivity) (sub_pos.mpr lt)) (by positivity)
  have zero (k : ℕ) (hk : k ≤ 3) : f k=g k := by
    interval_cases k <;> dsimp [f,g,edgeRead] <;> linarith only [ac,h1,h2,h3]
  have j0 (k : ℕ) (hk : k ≤ 2) : J k=0 := by
    dsimp [J,stepFilter]; rw [zero k (by omega),zero (k+1) (by omega)]; ring
  have u0 : U 0=0 := by simp [U,V,stepFilter,j0]
  have v0 : V 0=0 := by simp [V,stepFilter,j0]
  have pu := propagate pR u0.ge fun n => (grow n).le
  have pv := propagate pZ.le v0.ge pu
  have pj := propagate pW.le (j0 0 (by decide)).ge pv
  have pos (n : ℕ) : 0<J (n+3) := by
    have i := grow n; change 0<U (n+1)-(1-x-y)*U n at i
    have ii : 0<U (n+1) := by linarith [mul_nonneg pR (pu n)]
    change 0<V (n+2)-(1-z)*V (n+1) at ii
    have iii : 0<V (n+2) := by linarith [mul_nonneg pZ.le (pv (n+1))]
    change 0<J (n+3)-(1-w)*J (n+2) at iii
    linarith [mul_nonneg pW.le (pj (n+2))]
  constructor
  · have eqn := hfilter 0; simp only [U,V,stepFilter,Nat.reduceAdd,pow_zero] at eqn
    rw [j0 2 (by decide),j0 1 (by decide),j0 0 (by decide)] at eqn
    simp only [mul_zero,sub_zero] at eqn
    change f 4-g 4=_; change f 4-1*f 3-(g 4-1*g 3)=_ at eqn
    rw [zero 3 (by decide)] at eqn; linarith
  · intro n; have eqn := pos n
    change 0<f (n+4)-1*f (n+3)-(g (n+4)-1*g (n+3)) at eqn
    change f (n+3)-g (n+3)<f (n+4)-g (n+4); linarith

end InformationTheory
