/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.PositiveAffineLine.Restrictions
import Mathlib.Tactic

/-!
# The exponential cocycle and the compatibility constraint
-/

public noncomputable section
open Function Topology Real
namespace Topology.PositiveAffineLine
open scoped Topology.PositiveAffineLine

lemma drift_law (f : Endo) (t u : ℝ) :
    drift f (t+u) = drift f t + exp (rate f*t)*drift f u := by
  change shift (f (dl (t+u))) = _; rw [dl_add,map_mul,shift_mul,dilation_time]

lemma weight_forces (f : Endo) (h : weight f ≠ 0) : rate f = 1 := by
  have e := congrArg f (conj_tr 1 1)
  rw [map_mul,map_mul,map_inv,translation_read,translation_read,conjugate_translation,
    dilation_time] at e
  have z := (pair_inj.mp e).1
  simp only [mul_one] at z; rw [mul_comm (weight f)] at z
  exact exp_injective (mul_right_cancel₀ h z)

lemma drift_flat (f : Endo) (h : rate f = 0) (t : ℝ) : drift f t = drift f 1*t := by
  apply scalar_read (drift f) (cont_shift.comp (f.continuous.comp
    (cont_pair continuous_const continuous_id)))
  intro x y; simp [drift_law,h]

lemma denom_ne {r : ℝ} (h : r ≠ 0) : 1-exp r ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm ((Real.exp_eq_one_iff r).not.mpr h))

lemma drift_pivot (f : Endo) (h : rate f ≠ 0) (t : ℝ) :
    drift f t = (drift f 1/(1-exp (rate f)))*(1-exp (rate f*t)) := by
  have z := denom_ne h
  have e := drift_law f t 1; rw [add_comm,drift_law,mul_one] at e
  field_simp [z]; linarith

/-- **Nonzero log-slope rate forces every dilation image to have a common fixed point.**
For a continuous endomorphism of the positive affine group, suppose its log-slope rate is
$r\ne0$. There is a unique $d$ for which the image of each log-dilation $t$ has translation
$d(1-e^{rt})$. Thus the dilation images fix $d$, including those for negative parameters.

Source: Derived here for the example requested in the problem posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §27, Problem 27.8x, printed p. 147.
-/
theorem unique_pivot (f : Endo) (h : rate f ≠ 0) :
    ∃! d : ℝ, ∀ t, drift f t = d*(1-exp (rate f*t)) := by
  refine ⟨_,drift_pivot f h,?_⟩; intro d hd
  have e := hd 1; rw [mul_one] at e
  apply (eq_div_iff (denom_ne h)).mpr
  exact e.symm

end Topology.PositiveAffineLine
