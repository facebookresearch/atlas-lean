/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Connected.ComplexAlgebraicDetours.Height
public import MathlibExt.Topology.Connected.ComplexAlgebraicDetours.Line
import Mathlib.Tactic

/-!
# Actual broken lines in a complex coordinate space
-/

public noncomputable section
open Set AffineMap
namespace Topology.ComplexAlgebraicDetours

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- **Bend point at height $t$.** The point $x+(1/2+it)(y-x)$ on the complex line through $x$ and
$y$. -/
@[expose]
def bend (x y : E) (t : ℝ) : E := lineMap x y (peak t)

/-- **Two-segment detour.** The path from $x$ along the real segment to `bend x y t`, followed
by the real segment from there to $y$. -/
@[expose]
def detour (x y : E) (t : ℝ) : Path x y :=
  (Path.segment x (bend x y t)).trans (Path.segment (bend x y t) y)

/-- **The two-segment detour is the affine image of a triangular track in one complex line.**
The path from $x$ to $y$ with bend $x+(1/2+it)(y-x)$ has image exactly the complex affine
image under $w\mapsto x+w(y-x)$ of the two real segments from $0$ and $1$ to $1/2+it$.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §14, Problem 14.26x, printed p. 80.
-/
theorem trace (x y : E) (t : ℝ) : range (detour x y t) = lineMap (k := ℂ) x y '' track t := by
  let g := lineMap (k := ℂ) x y
  let f : ℂ →ᵃ[ℝ] E := { toFun := g, linear := g.linear.restrictScalars ℝ,
                           map_vadd' := g.map_vadd }
  change range ((Path.segment x (bend x y t)).trans (Path.segment (bend x y t) y)) = f '' _
  rw [Path.trans_range, Path.range_segment, Path.range_segment, track, image_union,
    image_segment, image_segment, segment_symm ℝ (bend x y t) y]
  have f0 : f 0 = x := lineMap_apply_zero x y
  have f1 : f 1 = y := lineMap_apply_one x y
  rw [f0, f1, show f (peak t) = bend x y t by rfl]

variable {σ ι : Type*} [Countable ι]

/-- **Blocked heights.** The heights $t$ for which the range of `detour x y t` meets the union of
the zero loci of the ideals $I_i$. -/
@[expose]
def blocked (I : ι → Ideal (MvPolynomial σ ℂ)) (x y : σ → ℂ) : Set ℝ :=
  {t | (range (detour x y t) ∩ ⋃ i, MvPolynomial.zeroLocus ℂ (I i)).Nonempty}

/-- **Only countably many midpoint heights hit countably many algebraic obstacles.**
For two surviving coordinate tuples $x,y$ in a complex coordinate space, only countably many
real $t$ make either leg of the detour via $x+(1/2+it)(y-x)$ hit a prescribed countable union
of common zero loci of polynomial ideals.

Source: Derived here for the polygonal-connectivity problem posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §14, Problem 14.26x, printed p. 80.
-/
theorem countable_blocked (I : ι → Ideal (MvPolynomial σ ℂ)) {x y : σ → ℂ}
    (hx : ∀ i, x ∉ MvPolynomial.zeroLocus ℂ (I i)) (hy : ∀ i, y ∉ MvPolynomial.zeroLocus ℂ (I i)) :
    (blocked I x y).Countable := by
  let B := lineMap (k := ℂ) x y ⁻¹' ⋃ i, MvPolynomial.zeroLocus ℂ (I i)
  have hb : B.Countable := countable_parameters I hx y
  apply (hb.image (fun w => w.im / (2 * min w.re (1 - w.re)))).mono
  rintro t ⟨p, hp, deletion⟩; rw [trace] at hp; obtain ⟨w, hw, rfl⟩ := hp
  obtain ⟨i, hi⟩ := mem_iUnion.mp deletion
  have w0 : w ≠ 0 := by rintro rfl; exact hx i (by simpa using hi)
  have w1 : w ≠ 1 := by rintro rfl; exact hy i (by simpa using hi)
  exact ⟨w, deletion, ((hit_iff w0 w1 t).mp hw).2.2.symm⟩

end Topology.ComplexAlgebraicDetours
