/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.SymmetricChannelCapacity
public import MathlibExt.InformationTheory.Typical.AEP
import MathlibExt.Probability.ProbabilityMassFunction.MapBind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

public section

open scoped BigOperators ENNReal

namespace InformationTheory

private theorem weighted_factor {A : Type*} [Fintype A]
    (p f : A → ℝ) (c : ℝ) :
    (∑ x, p x * (c * f x)) = c * ∑ x, p x * f x := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

variable {A : Type*} [Fintype A] [DecidableEq A]

private theorem erasure_row_eval (ε : ℝ≥0∞) (hε : ε ≤ 1)
    (x : A) (f : Option A → ℝ) :
    (∑ y, ((erasureChannel ε hε x) y).toReal * f y) =
      ε.toReal * f none + (1 - ε.toReal) * f (some x) := by
  classical
  rw [Fintype.sum_option, erasureChannel_none, Finset.sum_eq_single x]
  · simp only [erasureChannel_some, ite_true, ENNReal.toReal_sub_of_le hε ENNReal.one_ne_top,
      ENNReal.toReal_one]
  · intro y _ hy
    simp [erasureChannel_some, hy]
  · simp

private theorem erasure_out_none (p : PMF A) (ε : ℝ≥0∞) (hε : ε ≤ 1) :
    ((p.bind (erasureChannel ε hε)) none).toReal = ε.toReal := by
  have hp : (∑ x, (p x).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun x _ => p.apply_ne_top x),
      ← tsum_fintype (L := .unconditional A), p.tsum_coe, ENNReal.toReal_one]
  rw [PMF.toReal_bind_apply_of_fintype]
  simp only [erasureChannel_none, ← Finset.sum_mul, hp, one_mul]

private theorem erasure_out_some (p : PMF A) (ε : ℝ≥0∞) (hε : ε ≤ 1) (x : A) :
    ((p.bind (erasureChannel ε hε)) (some x)).toReal =
      (p x).toReal * (1 - ε.toReal) := by
  classical
  rw [PMF.toReal_bind_apply_of_fintype, Finset.sum_eq_single x]
  · simp only [erasureChannel_some, ite_true, ENNReal.toReal_sub_of_le hε ENNReal.one_ne_top,
      ENNReal.toReal_one]
  · intro y _ hy
    simp [erasureChannel_some, Ne.symm hy]
  · simp

/-- **Information variance of an erasure channel.**
Let the input have law $p$ on a finite alphabet, let the erasure probability be $e$
with $0\le e\le1$, and let $r=1-e$: the channel $W$ replaces each input symbol by
the erasure symbol with probability $e$ and otherwise outputs it unchanged. Let $Q$
be the output marginal (the law of the channel output when the input has law $p$),
and let $i(x,y)=\log(W(y\mid x)/Q(y))$ be the natural-log information density, with the
conventions $t/0=0$ and $\log0=0$ at impossible pairs. Let $L(x)=-\log p(x)$ when
$p(x)>0$ and $L(x)=0$ otherwise, and let $H=\sum_x p(x)L(x)$. For every input $x$,
the row mean $m(x)=\sum_y W(y\mid x)\,i(x,y)$ equals $rL(x)$, and the row variance
$\sum_y W(y\mid x)(i(x,y)-m(x))^2$ equals $erL(x)^2$; only for $p(x)>0$ are these
the conditional mean and variance given that input. The joint mean
$I=\sum_x p(x)m(x)$ equals $rH$. The average row variance equals
$er\sum_x p(x)L(x)^2$, and the joint variance
$\sum_x p(x)\sum_y W(y\mid x)(i(x,y)-I)^2$ differs from it by the nonnegative
correction $r^2\sum_x p(x)(L(x)-H)^2$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024,
§22.5, Remark 22.2 and the subsequent BEC display, p. 436, for equality
of the conditional and joint variances at the unconstrained optimum and
the binary erasure dispersion. The formulas for arbitrary finite input
laws and both endpoint erasure probabilities are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem erasure_information_variance (p : PMF A) (ε : ℝ≥0∞) (hε : ε ≤ 1) :
    let e := ε.toReal
    let r := 1 - e
    let W := erasureChannel (α := A) ε hε
    let Q := p.bind W
    let i := fun x y => Real.log (((W x) y).toReal / (Q y).toReal)
    let L := selfInformationNatsZeroExtension p
    let H := shannonEntropyNats p
    let m := fun x => ∑ y, ((W x) y).toReal * i x y
    let I := ∑ x, (p x).toReal * m x
    let v := fun x => ∑ y, ((W x) y).toReal * (i x y - m x)^2
    let Vrow := ∑ x, (p x).toReal * v x
    let V := ∑ x, (p x).toReal * ∑ y, ((W x) y).toReal * (i x y - I)^2
    (∀ x, m x = r * L x ∧ v x = e * r * (L x)^2) ∧
    I = r * H ∧
    Vrow = (e * r) * ∑ x, (p x).toReal * (L x)^2 ∧
    V = Vrow + r^2 * ∑ x, (p x).toReal * (L x - H)^2 := by
  classical
  let e := ε.toReal
  let r := 1 - e
  let W := erasureChannel (α := A) ε hε
  let Q := p.bind W
  let i := fun (x : A) (y : Option A) => Real.log (((W x) y).toReal / (Q y).toReal)
  let L := selfInformationNatsZeroExtension p
  let H := shannonEntropyNats p
  let m := fun x => ∑ y, ((W x) y).toReal * i x y
  let I := ∑ x, (p x).toReal * m x
  let v := fun x => ∑ y, ((W x) y).toReal * (i x y - m x)^2
  have hnone (x : A) : i x none = 0 := by
    change Real.log (((erasureChannel ε hε x) none).toReal /
      ((p.bind (erasureChannel ε hε)) none).toReal) = 0
    rw [erasureChannel_none, erasure_out_none]
    by_cases he : ε.toReal = 0 <;> simp [he]
  have hsome (x : A) (hr : r ≠ 0) : i x (some x) = L x := by
    change Real.log (((erasureChannel ε hε x) (some x)).toReal /
      ((p.bind (erasureChannel ε hε)) (some x)).toReal) = _
    rw [erasureChannel_some, ite_eq_left rfl, ENNReal.toReal_sub_of_le hε ENNReal.one_ne_top,
      ENNReal.toReal_one, erasure_out_some]
    change Real.log (r / ((p x).toReal * r)) = L x
    by_cases hx : (p x).toReal = 0
    · simp [L, selfInformationNatsZeroExtension, hx]
    · have hratio : r / ((p x).toReal * r) = (p x).toReal⁻¹ := by
        field_simp [hx, hr]
      rw [hratio, Real.log_inv]
      simp [L, selfInformationNatsZeroExtension, hx]
  have push (x : A) (f : ℝ → ℝ) :
      (∑ y, ((W x) y).toReal * f (i x y)) = e * f 0 + r * f (L x) := by
    calc
      _ = e * f (i x none) + r * f (i x (some x)) :=
        erasure_row_eval ε hε x (fun y => f (i x y))
      _ = _ := by
        rw [hnone]
        by_cases hr : r = 0
        · simp [hr]
        · rw [hsome x hr]
  have hm (x : A) : m x = r * L x := by
    simpa only [m, id_eq, mul_zero, zero_add] using push x id
  have hI : I = r * H := by
    change (∑ x, (p x).toReal * m x) = r * shannonEntropyNats p
    simp_rw [hm]
    rw [shannonEntropyNats_eq_sum_mul_selfInformation]
    exact weighted_factor (fun x => (p x).toReal) L r
  have hv (x : A) : v x = e * r * (L x)^2 := by
    calc
      _ = e * (0 - m x)^2 + r * (L x - m x)^2 :=
        push x (fun z => (z - m x)^2)
      _ = _ := by rw [hm]; dsimp only [r]; ring
  have hrow :
      (∑ x, (p x).toReal * v x) = (e * r) * ∑ x, (p x).toReal * (L x)^2 := by
    simp_rw [hv]
    exact weighted_factor (fun x => (p x).toReal) (fun x => (L x)^2) (e * r)
  have hcenter (x : A) :
      (∑ y, ((W x) y).toReal * (i x y - I)^2) =
        v x + r^2 * (L x - H)^2 := by
    calc
      _ = e * (0 - I)^2 + r * (L x - I)^2 := push x (fun z => (z - I)^2)
      _ = _ := by rw [hI, hv]; dsimp only [r]; ring
  refine ⟨fun x => ⟨hm x, hv x⟩, hI, hrow, ?_⟩
  change (∑ x, (p x).toReal * ∑ y, ((W x) y).toReal * (i x y - I)^2) =
    (∑ x, (p x).toReal * v x) + r^2 * ∑ x, (p x).toReal * (L x - H)^2
  simp_rw [hcenter, mul_add, Finset.sum_add_distrib]
  rw [weighted_factor (fun x => (p x).toReal) (fun x => (L x - H)^2) (r^2)]

end InformationTheory
