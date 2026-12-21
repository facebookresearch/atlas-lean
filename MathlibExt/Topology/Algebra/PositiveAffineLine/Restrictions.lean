/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.PositiveAffineLine.Translations
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic

/-!
# Reading the two scalar restrictions of a continuous endomorphism
-/

public noncomputable section
open Function Topology Real
namespace Topology.PositiveAffineLine
open scoped Topology.PositiveAffineLine

/-- **The continuous group endomorphisms of `Aff`.** -/
abbrev Endo := Aff →ₜ* Aff
/-- **The translation coordinate of the image of the unit translation**, `shift (f (tr 1))`. -/
abbrev weight (f : Endo) := shift (f (tr 1))
/-- **The log-slope of the image of the unit dilation**, `time (f (dl 1))`. -/
abbrev rate (f : Endo) := time (f (dl 1))
/-- **The translation coordinate of the image of the dilation `dl t`.** -/
abbrev drift (f : Endo) (t : ℝ) := shift (f (dl t))

lemma shift_mul (g h : Aff) : shift (g*h) = shift g + exp (time g)*shift h := rfl
lemma time_mul (g h : Aff) : time (g*h) = time g+time h := rfl

lemma scalar_read (v : ℝ → ℝ) (c : Continuous v) (h : ∀ x y, v (x + y) = v x + v y) (x : ℝ) :
    v x = v 1*x := by
  let F : ℝ →+ ℝ := AddMonoidHom.mk' v h
  exact (by simpa [F,AddMonoidHom.mk',smul_eq_mul] using map_real_smul F c x (1:ℝ) :
    v x = x*v 1).trans (mul_comm ..)

lemma translation_read (f : Endo) (b : ℝ) : f (tr b) = tr (weight f*b) := by
  have z (x : ℝ) : time (f (tr x)) = 0 := time_translation_image f.toMonoidHom x
  have s := scalar_read (fun x => shift (f (tr x)))
    (cont_shift.comp (f.continuous.comp (cont_pair continuous_id continuous_const)))
    (fun x y => by rw [tr_add,map_mul,shift_mul,z,exp_zero,one_mul]) b
  exact (pair_eta _).symm.trans (pair_inj.mpr ⟨s,z b⟩)

lemma dilation_time (f : Endo) (t : ℝ) : time (f (dl t)) = rate f*t :=
  scalar_read (fun u => time (f (dl u)))
    (cont_time.comp (f.continuous.comp (cont_pair continuous_const continuous_id)))
    (fun x y => by rw [dl_add,map_mul,time_mul]) t

lemma dilation_read (f : Endo) (t : ℝ) : f (dl t) = pair (drift f t) (rate f*t) :=
  (pair_eta _).symm.trans (pair_inj.mpr ⟨rfl,dilation_time f t⟩)

/-- **Translation weight and dilation data determine a continuous affine-group endomorphism.**
In translation and log-slope coordinates its value at $(b,t)$ is $(k b+u(t),rt)$.
Here $k$ is the translation coordinate of the image of unit translation, $r$ is the log-slope
of the image of log-slope one dilation, and $u(t)$ is the translation of the image of dilation $t$.

Source: Derived here for the example requested in the problem posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §27, Problem 27.8x, printed p. 147.
-/
theorem image_read (f : Endo) (b t : ℝ) :
    f (pair b t) = pair (weight f*b+drift f t) (rate f*t) := by
  rw [decompose,map_mul,translation_read,dilation_read,mul_pair]; simp

end Topology.PositiveAffineLine
