/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.PositiveAffineLine.Coordinates
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Tactic

/-!
# Identifying the coordinates with actual affine equivalences
-/

public noncomputable section
open Real Function Topology
namespace Topology.PositiveAffineLine
open scoped Topology.PositiveAffineLine

/-- **The affine map $x \mapsto d + k x$ of the real line**, for a unit `k`. -/
@[expose]
def lineMap (k : ℝˣ) (d : ℝ) : ℝ ≃ᵃ[ℝ] ℝ :=
  (AffineEquiv.constVAddHom ℝ ℝ (Multiplicative.ofAdd d)) * (AffineEquiv.homothetyUnitsMulHom 0 k)

lemma lineMap_apply (k : ℝˣ) (d x : ℝ) : lineMap k d x = d+k.val*x := by
  change d + (AffineMap.homothety (0:ℝ) k.val x) = _; simp [AffineMap.homothety_apply]

/-- **The action of `Aff` on the real line**: `g` acts by
$x \mapsto$ `shift g` $+ e^{\mathrm{time}\,g} x$. -/
@[expose]
def realize : Aff →* (ℝ ≃ᵃ[ℝ] ℝ) where
  toFun g := lineMap (Units.mk0 (exp (time g)) (exp_ne_zero _)) (shift g)
  map_one' := by ext x; change lineMap _ 0 x = x; rw [lineMap_apply]; change 0+exp 0*x = x; simp
  map_mul' g h := by
    ext x; change lineMap _ _ x = lineMap _ _ (lineMap _ _ x); simp only [lineMap_apply]
    change shift g+exp (time g)*shift h+exp (time g+time h)*x =
      shift g+exp (time g)*(shift h+exp (time h)*x); rw [exp_add]; ring

lemma realize_read (b t x : ℝ) : realize (pair b t) x = b+exp t*x := lineMap_apply ..

lemma affine_read (e : ℝ ≃ᵃ[ℝ] ℝ) (x : ℝ) : e x = e 0 + e.linear 1*x := by
  have h := congrFun e.toAffineMap.decomp x
  have k := e.linear.map_smul x (1:ℝ)
  simp only [smul_eq_mul,mul_one] at k
  change e x = e.linear x + e 0 at h; rw [h,k]; ring

/-- **Positive affine coordinates realize exactly the increasing affine bijections of the line.**
The element with translation $b$ and log-slope $t$ acts by $x\mapsto b+e^t x$. This is a
faithful group homomorphism whose image consists of all strictly increasing real affine
bijections. In particular the parameters refer to transformations of the actual real line.

Source: Derived here for the example requested in the problem posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §27, Problem 27.8x, printed p. 147.
-/
theorem positive_image : Injective realize ∧ ∀ e : ℝ ≃ᵃ[ℝ] ℝ, e ∈ realize.range ↔ StrictMono e := by
  constructor
  · intro g h eq; obtain ⟨b,t⟩ := g; obtain ⟨c,u⟩ := h
    have z := DFunLike.congr_fun eq 0; have o := DFunLike.congr_fun eq 1
    change realize (pair b.toAdd t.toAdd) _ = realize (pair c.toAdd u.toAdd) _ at z o
    simp only [realize_read,mul_zero,add_zero,mul_one] at z o
    change pair b.toAdd t.toAdd = pair c.toAdd u.toAdd
    exact pair_inj.mpr ⟨z,exp_injective (by rw [z] at o; exact add_left_cancel o)⟩
  · intro e; constructor
    · rintro ⟨⟨b,t⟩,rfl⟩ x y h
      change realize (pair b.toAdd t.toAdd) x < realize (pair b.toAdd t.toAdd) y
      rw [realize_read,realize_read]; linarith [mul_lt_mul_of_pos_left h (exp_pos t.toAdd)]
    · intro h; have pos := h (show (0:ℝ) < 1 by norm_num)
      rw [affine_read e 1,mul_one] at pos; have k : 0 < e.linear 1 := by linarith
      refine ⟨pair (e 0) (log (e.linear 1)),?_⟩; ext x
      rw [realize_read,exp_log k,← affine_read]

end Topology.PositiveAffineLine
