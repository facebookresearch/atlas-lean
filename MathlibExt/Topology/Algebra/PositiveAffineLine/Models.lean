/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.PositiveAffineLine.Realization
public import MathlibExt.Topology.Algebra.PositiveAffineLine.Cocycle
import Mathlib.Tactic

/-!
# Three explicit families of continuous endomorphisms
-/

public noncomputable section
open Function Topology Real
namespace Topology.PositiveAffineLine
open scoped Topology.PositiveAffineLine

/-- **The endomorphism $(b, t) \mapsto (k b + d(1 - e^t), t)$** in the coordinates of `pair`. -/
@[expose]
def changeFrame (k d : ℝ) : Endo where
  toFun g := pair (k*shift g+d*(1-exp (time g))) (time g)
  map_one' := by change pair (k*0+d*(1-exp 0)) 0 = pair 0 0; simp
  map_mul' g h := by
    rw [shift_mul,time_mul,mul_pair,pair_inj,exp_add]; exact ⟨by ring,rfl⟩
  continuous_toFun := cont_pair ((continuous_const.mul cont_shift).add
    (continuous_const.mul (continuous_const.sub (continuous_exp.comp cont_time)))) cont_time

/-- **The endomorphism $(b, t) \mapsto (d(1 - e^{r t}), r t)$** in the coordinates of `pair`. -/
@[expose]
def pivotMap (r d : ℝ) : Endo where
  toFun g := pair (d*(1-exp (r*time g))) (r*time g)
  map_one' := by change pair (d*(1-exp (r*0))) (r*0) = pair 0 0; simp
  map_mul' g h := by
    rw [time_mul,mul_pair,pair_inj,mul_add,exp_add]; exact ⟨by ring,rfl⟩
  continuous_toFun := cont_pair (continuous_const.mul (continuous_const.sub
    (continuous_exp.comp (continuous_const.mul cont_time)))) (continuous_const.mul cont_time)

/-- **The endomorphism $(b, t) \mapsto (c t, 0)$** in the coordinates of `pair`. -/
@[expose]
def slide (c : ℝ) : Endo where
  toFun g := tr (c*time g)
  map_one' := by change tr (c*0) = tr 0; rw [mul_zero]
  map_mul' g h := by rw [time_mul,mul_add,tr_add]
  continuous_toFun := cont_pair (continuous_const.mul cont_time) continuous_const

lemma change_read (k d b t : ℝ) : changeFrame k d (pair b t) = pair (k*b+d*(1-exp t)) t := rfl
lemma pivot_read (r d b t : ℝ) : pivotMap r d (pair b t) = pair (d*(1-exp (r*t))) (r*t) := rfl
lemma slide_read (c b t : ℝ) : slide c (pair b t) = tr (c*t) := rfl

/-- **Orientation-reversing affine frames also act on the positive affine group.**
Conjugation by $x\mapsto kx+d$ for $k\ne0$ sends the translation/log-slope pair $(b,t)$ to
$(kb+d(1-e^t),t)$. Equivalently, acting before or after that change of frame gives the same
map of the actual real line when the group element is changed by this formula.

Source: Derived here for the example requested in the problem posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §27, Problem 27.8x, printed p. 147.
-/
theorem intertwines (k : ℝˣ) (d : ℝ) (g : Aff) :
    realize (changeFrame k d g) * lineMap k d = lineMap k d * realize g := by
  obtain ⟨b,t⟩ := g; ext x
  change realize (changeFrame k d (pair b.toAdd t.toAdd)) (lineMap k d x) =
    lineMap k d (realize (pair b.toAdd t.toAdd) x)
  rw [change_read,realize_read,lineMap_apply,lineMap_apply,realize_read]; ring

end Topology.PositiveAffineLine
