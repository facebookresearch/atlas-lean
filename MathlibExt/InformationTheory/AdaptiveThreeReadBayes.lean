/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

private def readRisk (e c : ℝ) : ℕ → ℝ → ℝ → ℝ :=
  Nat.rec (fun a b => min a b) (fun _ F a b => min (min a b)
    (c*(a+b)+F ((1-e)*a) (e*b)+F (e*a) ((1-e)*b)))

private lemma symRead (e c : ℝ) (n : ℕ) (a b : ℝ) : readRisk e c n a b=readRisk e c n b a := by
  induction n generalizing a b with
  | zero => exact min_comm _ _
  | succ n ih =>
    change min (min a b) (c*(a+b)+readRisk e c n ((1-e)*a) (e*b)+readRisk e c n (e*a) ((1-e)*b)) =
      min (min b a) (c*(b+a)+readRisk e c n ((1-e)*b) (e*a)+readRisk e c n (e*b) ((1-e)*a))
    rw [min_comm a b,ih ((1-e)*a) (e*b),ih (e*a) ((1-e)*b)]; congr 1; ring

private lemma scaleRead (e c t : ℝ) (ht : 0 ≤ t) (n : ℕ) (a b : ℝ) :
    readRisk e c n (t*a) (t*b)=t*readRisk e c n a b := by
  induction n generalizing a b with
  | zero => exact (mul_min_of_nonneg _ _ ht).symm
  | succ n ih =>
    change min (min (t*a) (t*b)) (c*(t*a+t*b)+readRisk e c n _ _+readRisk e c n _ _)=
      t*min (min a b) (c*(a+b)+readRisk e c n ((1-e)*a) (e*b)+readRisk e c n (e*a) ((1-e)*b))
    rw [mul_min_of_nonneg _ _ ht,mul_min_of_nonneg _ _ ht]
    congr 1; rw [mul_left_comm (1-e) t a,mul_left_comm e t b,
      mul_left_comm e t a,mul_left_comm (1-e) t b,ih,ih]; ring

/-- **Three noisy reads with a price per read: the exact sequential Bayes risk.**
A fair hidden bit can be observed at most three times with independent crossover chance
$e\le1/2$; an incorrect decision costs one, and each read costs $c\ge0$. The optimal risk
is the minimum of three values: guess without reading, read once, or read twice and buy
a third read only on disagreement. The last policy has error $3e^2-2e^3$ and mean read
count $2+2e(1-e)$. Its exact break-even price against a single read is
$e(1-e)(1-2e)/(1+2e(1-e))$. The recurrence allows stopping separately after each transcript.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §14.2, pp. 280–282 (binary likelihood tests).
Proved here: the priced three-read stopping curve and the break-even cost.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem adaptive_three_read_bayes (e c : ℝ) (he : e ∈ Set.Icc (0 : ℝ) (1 / 2)) (hc : 0 ≤ c) :
    let V := Nat.rec (motive := fun _ => ℝ → ℝ → ℝ) (fun a b => min a b)
      (fun _ F a b => min (min a b) (c*(a+b)+F ((1-e)*a) (e*b)+F (e*a) ((1-e)*b)))
    let T := 3*e^2-2*e^3+c*(2+2*e*(1-e))
    V 3 (1/2) (1/2) = min (1/2) (min (e+c) T) ∧
      (T≤e+c ↔ c≤e*(1-e)*(1-2*e)/(1+2*e*(1-e))) := by
  intro V T; let g := 1-e
  have ep := he.1; have eg : e≤g := by dsimp [g]; linarith only [he.2]
  have gp := ep.trans eg; have prod := mul_nonneg ep gp
  have symmetric : readRisk e c 2 (e*(1/2)) (g*(1/2)) = readRisk e c 2 (g*(1/2)) (e*(1/2)) :=
    symRead ..
  have half := scaleRead e c (1/2) (by norm_num) 2 g e
  have init : V 3 (1/2) (1/2)=min (1/2) (c+readRisk e c 2 g e) := by
    change min (min (1/2) (1/2)) (_+readRisk e c 2 (g*(1/2)) (e*(1/2))+readRisk e c 2 _ _) = _
    rw [symmetric,mul_comm g (1/2),mul_comm e (1/2),half,min_self]; congr 1; ring
  have tie : readRisk e c 1 (e*g) (g*e)=2*e*g*min (1/2) (c+e) := by
    rw [mul_comm g e]; change min (min _ _) (_+min _ _+min _ _)=_
    rw [min_self,min_eq_right (mul_le_mul_of_nonneg_right eg prod),
      min_eq_left (mul_le_mul_of_nonneg_right eg prod)]
    rw [mul_min_of_nonneg _ _ (by nlinarith only [prod] : 0≤2*e*g)]; congr 1 <;> ring
  have agree : readRisk e c 1 (g*g) (e*e)=e^2 := by
    change min (min (g*g) (e*e)) (_+min (g*(g*g)) (e*(e*e))+min (e*(g*g)) (g*(e*e)))=_
    have aa : e*e ≤ g*g := mul_self_le_mul_self ep eg
    have aaa : e*(e*e) ≤ g*(g*g) := mul_le_mul eg aa (mul_nonneg ep ep) gp
    have aab : g*(e*e) ≤ e*(g*g) := by nlinarith only [mul_nonneg prod (sub_nonneg.mpr eg)]
    rw [min_eq_right aa,min_eq_right aaa,min_eq_right aab,min_eq_left]; · ring
    have cost := mul_nonneg hc (add_nonneg (mul_nonneg gp gp) (mul_nonneg ep ep))
    dsimp only [g] at *; nlinarith only [cost]
  have val : readRisk e c 2 g e = min e (c+e^2+2*e*g*min (1/2) (c+e)) := by
    change min (min g e) (_+readRisk e c 1 (g*g) (e*e)+readRisk e c 1 (e*g) (g*e))=_
    rw [min_eq_right eg,agree,tie]; dsimp only [g]; congr 1; ring
  constructor
  · rw [init,val]; by_cases low : c+e≤1/2
    · rw [min_eq_right low]; dsimp only [g,T]; simp only [min_def]; split_ifs <;> linarith
    · have high := le_of_not_ge low; rw [min_eq_left high]
      have lower : e≤c+e^2+2*e*g*(1/2) := by dsimp only [g]; nlinarith only [hc]
      have ab : 1/2≤T := by
        have factor : 0≤2+2*e*(1-e) := by dsimp only [g] at prod; linarith only [prod]
        have h := mul_nonneg factor (sub_nonneg.mpr high); dsimp only [T]; nlinarith only [h,he.2]
      rw [min_eq_left lower,min_eq_left high,min_eq_left (le_min (by linarith only [high]) ab)]
  · rw [le_div_iff₀ (by dsimp only [g] at prod; linarith only [prod] : 0<1+2*e*(1-e))]
    dsimp only [T]; constructor <;> intro h <;> linarith only [h]

end InformationTheory
