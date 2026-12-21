/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.LocalGroupChart.Intervals
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
# Interval charts into the multiplicative unit circle
-/

public noncomputable section
open Set Metric Function Topology
open scoped Real Pointwise
namespace Topology.LocalGroupChart

variable {T l u : ℝ}

/-- **Phase of a real number with period $T$.** The point $\exp(2\pi i x/T)$ of the unit circle,
defined through Mathlib's `AddCircle.toCircle`. -/
@[expose]
def phase (T x : ℝ) : Circle := AddCircle.toCircle (x : AddCircle T)

/-- **Formula for `phase`.** `phase T x` is `Circle.exp (2 * π / T * x)`. -/
lemma phase_read (T x : ℝ) : phase T x = Circle.exp (2 * π / T * x) :=
  AddCircle.toCircle_apply_mk x

/-- **`phase` turns sums into products.** `phase T (x + y) = phase T x * phase T y`. -/
lemma phase_add (T x y : ℝ) : phase T (x + y) = phase T x * phase T y := by
  unfold phase; rw [AddCircle.coe_add, AddCircle.toCircle_add]

/-- **A short interval gives a chart into the multiplicative unit circle.**
On $(-l,u)$, with $l,u>0$ and $l+u\le T$ for a positive period $T$, the map
$x\mapsto\exp(2\pi i x/T)$ is a homeomorphism onto its image in the unit circle.

Source: Derived here for the one-sided chart example posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28′4x, Problem 28.19x, printed
p. 154, using Mathlib’s `AddCircle.homeomorphCircle`; the symmetric arc bijection is already in
Mathlib. -/
def circle_chart (hT : 0 < T) (hl : 0 < l) (hu : 0 < u) (width : l + u ≤ T) :
    Ioo (-l) u ≃ₜ phase T '' Ioo (-l) u :=
  let W := Ioo (-l) u
  let f := quotient_chart (AddSubgroup.zmultiples T) W isOpen_Ioo
    ((interval_tests hT hl hu).1.mpr width)
  let g := AddCircle.homeomorphCircle hT.ne'
  (f.trans (g.image _)).trans (.setCongr (by
    rw [image_image]; congr 1; funext x; exact AddCircle.homeomorphCircle_apply hT.ne' _))

/-- **Value of the circle chart.** `circle_chart` sends $x$ to `phase T x`. -/
lemma circle_read (hT hl hu width) (x : Ioo (-l) u) :
    ((circle_chart (T := T) hT hl hu width) x).val = phase T x := by
  change AddCircle.homeomorphCircle hT.ne' _ = _
  rw [AddCircle.homeomorphCircle_apply]; congr 1; exact quotient_read ..

/-- **`phase` is an open map.** For $T>0$ the image under `phase T` of an open set of reals is
open. -/
lemma open_phase (hT : 0 < T) (W : Set ℝ) (ow : IsOpen W) : IsOpen (phase T '' W) := by
  have eq : phase T '' W = AddCircle.homeomorphCircle hT.ne' '' (((↑) : ℝ → AddCircle T) '' W) := by
    rw [image_image]; congr 1; funext x; exact (AddCircle.homeomorphCircle_apply hT.ne' _).symm
  rw [eq]
  exact (AddCircle.homeomorphCircle hT.ne').isOpenMap _ (QuotientAddGroup.isOpenMap_coe _ ow)

/-- **The inverse circle chart respects multiplication exactly before either wrap boundary.**
In a chart of period $T$ on $(-l,u)$ with positive half-widths and $l+u\le T$, sums inside the
source always map to products. For every product staying inside the target arc, the inverse
returns the sum of the inverse coordinates exactly when $2l+u\le T$ and $l+2u\le T$.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28′4x, Problem 28.19x, printed
p. 154. -/
theorem circle_laws (hT : 0 < T) (hl : 0 < l) (hu : 0 < u) (width : l + u ≤ T) :
    let e := circle_chart hT hl hu width
    preserves (· + ·) (· * ·) e ∧
      (preserves (· * ·) (· + ·) e.symm ↔ 2 * l + u ≤ T ∧ l + 2 * u ≤ T) := by
  intro e
  let W := Ioo (-l) u; let L := AddSubgroup.zmultiples T
  let q := quotient_chart L W isOpen_Ioo ((interval_tests hT hl hu).1.mpr width)
  have read (x : W) := circle_read hT hl hu width x
  have qr (x : W) := quotient_read L W isOpen_Ioo ((interval_tests hT hl hu).1.mpr width) x
  have eq (x y z : W) : (e x).val * (e y).val = (e z).val ↔ (q x).val + (q y).val = (q z).val := by
    change (circle_chart hT hl hu width x).val * (circle_chart hT hl hu width y).val = _ ↔ _
    simp only [e, q, read, qr, phase, ← AddCircle.toCircle_add,
      (AddCircle.injective_toCircle hT.ne').eq_iff]
    rfl
  have h := window_laws L W q qr
  refine ⟨fun x y z k => (eq x y z).mpr (h.1 x y z k),
    Iff.trans ?_ (h.2.1.trans (interval_tests hT hl hu).2)⟩
  rw [inverse_iff, inverse_iff]; exact forall_congr' fun x => forall_congr' fun y =>
    forall_congr' fun z => imp_congr_left (eq x y z)

end Topology.LocalGroupChart
