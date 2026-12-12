/-
Copyright (c) 2025 Sphere Packing in Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sphere Packing in Lean contributors
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/Contour/MobiusInv/WedgeSetContour.lean` and, for
`curveIntegral_segment_eq_intervalIntegral`, `tendsto_Ψ₁'_one_within_closure_wedgeSet_of` and
their private helpers, `SpherePacking/MagicFunction/b/Eigenfunction.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved the namespaces `MagicFunction` and
`SpherePacking` into `MathlibExt.Geometry.SpherePacking` and `SpherePacking.ForMathlib` into
`MathlibExt`; adapted the proofs to the current Mathlib API and replaced helpers
by Mathlib or ATLAS declarations;
then renamed, privatized and deduplicated declarations and cited the published sources by
statement number; moved the generic segment and wedge-limit lemmas here from
`MathlibExt/Geometry/SpherePacking/MagicFunction/Dim8/b/Eigenfunction.lean`.
-/

module
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.Topology.Homotopy.Affine
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Measure
public import MathlibExt.Geometry.SpherePacking.MagicFunction.IntegralParametrisations

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.LatticeIntervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.Complex

/-! # Contour identities for `mobiusInv` on `wedgeSet`.

Contains the predicate `ClosedOneFormOn` with its criterion
`closedOneFormOn_scalarOneForm_wedgeSet`, the contour deformations inside `wedgeSet`, and the
assembled `perm_J12` / `perm_I12` identities specialized to `mobiusInv` and `wedgeSet`. Also
includes the underlying continuity, mapped paths, and change-of-variables lemmas for curve
integrals on segments under `mobiusInv`.
-/

namespace MathlibExt.Geometry.SpherePacking.Contour

noncomputable section

open Set Complex
open scoped Interval Topology
open MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations

/-- The affine map $\ell_1 : \mathbb{R} \to \mathbb{C}$, $\ell_1(t) = -1 + i t$; on $[0, 1]$ it
parametrises the segment from $-1$ to $-1 + i$. -/
@[expose] public def z₁line (t : ℝ) : ℂ := (-1 : ℂ) + (Complex.I : ℂ) * (t : ℂ)

/-- The affine map $\ell_2 : \mathbb{R} \to \mathbb{C}$, $\ell_2(t) = -1 + t + i$; on $[0, 1]$ it
parametrises the segment from $-1 + i$ to $i$. -/
@[expose] public def z₂line (t : ℝ) : ℂ := (-1 : ℂ) + (t : ℂ) + Complex.I

/-- The affine map $\ell_3 : \mathbb{R} \to \mathbb{C}$, $\ell_3(t) = 1 + i t$; on $[0, 1]$ it
parametrises the segment from $1$ to $1 + i$. -/
@[expose] public def z₃line (t : ℝ) : ℂ := (1 : ℂ) + (Complex.I : ℂ) * (t : ℂ)

/-- The affine map $\ell_4 : \mathbb{R} \to \mathbb{C}$, $\ell_4(t) = 1 - t + i$; on $[0, 1]$ it
parametrises the segment from $1 + i$ to $i$. -/
@[expose] public def z₄line (t : ℝ) : ℂ := (1 : ℂ) - (t : ℂ) + Complex.I

/-- The map $t \mapsto -1 + i t$ (`z₁line`) from $\mathbb{R}$ to $\mathbb{C}$ is continuous. -/
public lemma continuous_z₁line : Continuous z₁line := by unfold z₁line; fun_prop

/-- The map $t \mapsto -1 + t + i$ (`z₂line`) from $\mathbb{R}$ to $\mathbb{C}$ is continuous. -/
public lemma continuous_z₂line : Continuous z₂line := by unfold z₂line; fun_prop

/-- For every real $t$, $\operatorname{Im} \ell_1(t) = t$, where $\ell_1(t) = -1 + i t$ is `z₁line`.
-/
public lemma z₁line_im (t : ℝ) : (z₁line t).im = t := by simp [z₁line]

/-- For every real $t$, $\operatorname{Im} \ell_2(t) = 1$, where $\ell_2(t) = -1 + t + i$ is
`z₂line`. -/
@[simp] public lemma z₂line_im (t : ℝ) : (z₂line t).im = 1 := by simp [z₂line, add_assoc]

/-- For every real $t$, $\operatorname{Im} \ell_4(t) = 1$, where $\ell_4(t) = 1 - t + i$ is
`z₄line`. -/
@[simp] public lemma z₄line_im (t : ℝ) : (z₄line t).im = 1 := by
  simp [z₄line, sub_eq_add_neg, add_assoc]

/-- For $0 < t \le 1$, $\operatorname{Im} \ell_1(t) > 0$, where $\ell_1(t) = -1 + i t$ is `z₁line`.
-/
public lemma z₁line_im_pos_Ioc {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : 0 < (z₁line t).im := by
  simpa [z₁line_im t] using ht.1

/-- For every real $t$, the point $a + t\,(b - a)$ of the line through $a = -1$ and $b = -1 + i$
(Mathlib's `AffineMap.lineMap a b t`) equals $\ell_1(t)$, where $\ell_1(t) = -1 + i t$ is `z₁line`.
-/
public lemma lineMap_z₁line (t : ℝ) :
    AffineMap.lineMap (-1 : ℂ) ((-1 : ℂ) + Complex.I) t = z₁line t := by
  simp [AffineMap.lineMap_apply_module', z₁line, Complex.real_smul]; ring

/-- For every real $t$, the point $a + t\,(b - a)$ of the line through $a = -1 + i$ and $b = i$
(Mathlib's `AffineMap.lineMap a b t`) equals $\ell_2(t)$, where $\ell_2(t) = -1 + t + i$ is
`z₂line`. -/
public lemma lineMap_z₂line (t : ℝ) :
    AffineMap.lineMap ((-1 : ℂ) + Complex.I) Complex.I t = z₂line t := by
  simp [AffineMap.lineMap_apply_module', z₂line, Complex.real_smul]; ring

/-- The affine map from `1` to `1 + I` evaluated at `t` is `z₃line t`. -/
private lemma lineMap_z₃line (t : ℝ) :
    AffineMap.lineMap (1 : ℂ) ((1 : ℂ) + Complex.I) t = z₃line t := by
  simp [AffineMap.lineMap_apply_module', z₃line, Complex.real_smul]; ring

/-- The affine map from `1 + I` to `I` evaluated at `t` is `z₄line t`. -/
private lemma lineMap_z₄line (t : ℝ) :
    AffineMap.lineMap ((1 : ℂ) + Complex.I) Complex.I t = z₄line t := by
  simp [AffineMap.lineMap_apply_module', z₄line, Complex.real_smul]; ring

/-- $(-1 + i) - (-1) = i$: the direction vector of the segment from $-1$ to $-1 + i$. -/
public lemma dir_z₁line : ((-1 : ℂ) + Complex.I) - (-1 : ℂ) = (Complex.I : ℂ) := by ring

/-- $i - (-1 + i) = 1$: the direction vector of the segment from $-1 + i$ to $i$. -/
public lemma dir_z₂line : Complex.I - ((-1 : ℂ) + Complex.I) = (1 : ℂ) := by ring

/-- For $0 \le t \le 1$, the extended parametrisation `z₁'` agrees with $\ell_1$:
$z_1'(t) = \ell_1(t)$, where $\ell_1(t) = -1 + i t$ is `z₁line`. -/
public lemma z₁'_eq_z₁line (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : z₁' t = z₁line t := by
  simpa [z₁line, mul_assoc, mul_left_comm, mul_comm] using z₁'_eq_of_mem (t := t) ht

/-- For $0 \le t \le 1$, the extended parametrisation `z₂'` agrees with $\ell_2$:
$z_2'(t) = \ell_2(t)$, where $\ell_2(t) = -1 + t + i$ is `z₂line`. -/
public lemma z₂'_eq_z₂line (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : z₂' t = z₂line t := by
  simpa [z₂line, add_assoc] using z₂'_eq_of_mem (t := t) ht

/-- For $0 \le t \le 1$, the point $a + t\,(b - a)$ of the segment from $a = 1$ to $b = 1 + i$
(Mathlib's `AffineMap.lineMap a b t`) equals $z_3'(t) = 1 + i t$, the extended parametrisation
`z₃'`. -/
public lemma lineMap_z₃_eq_z₃' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap (1 : ℂ) ((1 : ℂ) + Complex.I) t = z₃' t := by
  simpa [z₃line, lineMap_z₃line (t := t), mul_assoc, mul_left_comm, mul_comm]
    using (z₃'_eq_of_mem (t := t) ht).symm

/-- For $0 \le t \le 1$, the point $a + t\,(b - a)$ of the segment from $a = 1 + i$ to $b = i$
(Mathlib's `AffineMap.lineMap a b t`) equals $z_4'(t) = 1 - t + i$, the extended parametrisation
`z₄'`. -/
public lemma lineMap_z₄_eq_z₄' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap ((1 : ℂ) + Complex.I) Complex.I t = z₄' t := by
  simpa [z₄line, lineMap_z₄line (t := t), sub_eq_add_neg, add_assoc]
    using (z₄'_eq_of_mem (t := t) ht).symm

/-- For every real $t$, $\ell_1(t) + 1 = i t$, where $\ell_1(t) = -1 + i t$ is `z₁line`. -/
@[simp] public lemma z₁line_add_one (t : ℝ) : z₁line t + 1 = (Complex.I : ℂ) * (t : ℂ) := by
  simp [z₁line, add_left_comm, add_comm]

/-- For every real $t$, $\ell_2(t) + 1 = t + i$, where $\ell_2(t) = -1 + t + i$ is `z₂line`. -/
@[simp] public lemma z₂line_add_one (t : ℝ) : z₂line t + 1 = (t : ℂ) + Complex.I := by
  simp [z₂line, add_left_comm, add_comm]

end

end MathlibExt.Geometry.SpherePacking.Contour

namespace MathlibExt.Geometry.SpherePacking

noncomputable section

open Complex

/-- The segment `-1 → -1 + I` avoids `0`. -/
private lemma segment_z₁_ne_zero (t : Set.Icc (0 : ℝ) 1) :
    (AffineMap.lineMap (-1 : ℂ) ((-1 : ℂ) + Complex.I) (t : ℝ)) ≠ 0 := fun hz => by
  simpa [Contour.lineMap_z₁line, Contour.z₁line] using congrArg Complex.re hz

/-- The segment `-1 + I → I` avoids `0`. -/
private lemma segment_z₂_ne_zero (t : Set.Icc (0 : ℝ) 1) :
    (AffineMap.lineMap ((-1 : ℂ) + Complex.I) Complex.I (t : ℝ)) ≠ 0 := fun hz => by
  simpa [Contour.lineMap_z₂line, Contour.z₂line] using congrArg Complex.im hz

/-- The open wedge with vertex $1$ used for the contour deformation: the set of $z \in \mathbb{C}$
with $\operatorname{Im} z > 0$, $\operatorname{Re} z - 1 < \operatorname{Im} z$ and
$1 - \operatorname{Re} z < \operatorname{Im} z$, that is,
$\lvert \operatorname{Re} z - 1\rvert < \operatorname{Im} z$. -/
public def wedgeSet : Set ℂ := {z : ℂ | 0 < z.im ∧ z.re - 1 < z.im ∧ 1 - z.re < z.im}

/-- A complex number $z$ lies in `wedgeSet` if and only if $\operatorname{Im} z > 0$,
$\operatorname{Re} z - 1 < \operatorname{Im} z$ and $1 - \operatorname{Re} z < \operatorname{Im} z$.
-/
@[simp] public lemma wedgeSet_iff {z : ℂ} :
    z ∈ wedgeSet ↔ 0 < z.im ∧ z.re - 1 < z.im ∧ 1 - z.re < z.im := Iff.rfl

/-- The wedge `wedgeSet`
$= \{z \in \mathbb{C} : \lvert \operatorname{Re} z - 1\rvert < \operatorname{Im} z\}$ is open in
$\mathbb{C}$. -/
public lemma isOpen_wedgeSet : IsOpen wedgeSet := by
  simpa [wedgeSet, and_left_comm, and_assoc, and_comm, Set.ofPred_and] using
    (isOpen_lt continuous_const continuous_im).inter
      ((isOpen_lt (continuous_re.sub continuous_const) continuous_im).inter
        (isOpen_lt (continuous_const.sub continuous_re) continuous_im))

/-- The wedge set is convex. -/
private lemma convex_wedgeSet : Convex ℝ wedgeSet := by
  have hEq : wedgeSet = {z : ℂ | (0 : ℝ) < z.im} ∩
        ({z : ℂ | z.re - z.im < (1 : ℝ)} ∩ {z : ℂ | (1 : ℝ) < z.re + z.im}) := by
    ext z
    refine ⟨fun hz => ⟨hz.1, by simp; linarith [hz.2.1], by simp; linarith [hz.2.2]⟩, ?_⟩
    rintro ⟨hA, hB, hC⟩
    exact ⟨hA, by simp at hB hC; constructor <;> linarith⟩
  simpa [hEq, Set.inter_assoc, Set.inter_left_comm, Set.inter_comm] using
    (show Convex ℝ {z : ℂ | (0 : ℝ) < z.im} by
      simpa using convex_halfSpace_gt (f := fun z : ℂ => z.im) (.mk add_im smul_im) (0 : ℝ)).inter
    ((convex_halfSpace_lt (f := fun z : ℂ => z.re - z.im)
        (.mk (fun z w => by simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm])
          (fun c z => by
            change ((c : ℂ) * z).re - ((c : ℂ) * z).im = c • (z.re - z.im)
            simp [Complex.mul_re, Complex.mul_im, smul_eq_mul, mul_sub])) (1 : ℝ)).inter
      (convex_halfSpace_gt (f := fun z : ℂ => z.re + z.im)
        (.mk (fun z w => by simp [add_left_comm, add_comm])
          (fun c z => by
            change ((c : ℂ) * z).re + ((c : ℂ) * z).im = c • (z.re + z.im)
            simp [Complex.mul_re, Complex.mul_im, smul_eq_mul, mul_add])) (1 : ℝ)))

/-- The wedge `wedgeSet`
$= \{z \in \mathbb{C} : \lvert \operatorname{Re} z - 1\rvert < \operatorname{Im} z\}$ is contained
in the upper half-plane $\mathbb{H} = \{z \in \mathbb{C} : \operatorname{Im} z > 0\}$. -/
public lemma wedgeSet_subset_upperHalfPlaneSet :
    wedgeSet ⊆ UpperHalfPlane.upperHalfPlaneSet := fun _ hz => hz.1

/-- Every $z$ in the closure of `wedgeSet`
$= \{z \in \mathbb{C} : \lvert \operatorname{Re} z - 1\rvert < \operatorname{Im} z\}$ satisfies
$\lvert \operatorname{Re} z - 1\rvert \le \operatorname{Im} z$. -/
public lemma closure_wedgeSet_subset_abs_re_sub_one_le_im :
    closure wedgeSet ⊆ {z : ℂ | |z.re - 1| ≤ z.im} :=
  closure_minimal (fun _ hz => abs_le.2 ⟨by linarith [hz.2.2], le_of_lt hz.2.1⟩)
    (isClosed_le (continuous_abs.comp (continuous_re.sub continuous_const)) continuous_im)

/-- For $z \in \mathbb{C}$ with $\operatorname{Im} z > 0$, $z \ne 1$ and
$\lvert \operatorname{Re} z - 1\rvert \le \operatorname{Im} z$,
$\frac{1}{2 \operatorname{Im} z} \le \frac{\operatorname{Im} z}{\lvert z - 1\rvert^2}$. -/
public lemma one_div_two_im_le_im_div_normSq_sub_one
    {z : ℂ} (hz_im_pos : 0 < z.im) (hz1 : z ≠ (1 : ℂ))
    (habs_re : |z.re - 1| ≤ z.im) :
    (1 : ℝ) / (2 * z.im) ≤ z.im / Complex.normSq (z - 1) := by
  have hnormSq_pos : 0 < Complex.normSq (z - 1) :=
    Complex.normSq_pos.2 (sub_ne_zero.mpr hz1)
  have hnormSq_le : Complex.normSq (z - 1) ≤ 2 * z.im ^ 2 := by
    have hre_sq : (z.re - 1) ^ 2 ≤ z.im ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs_re 2
    nlinarith [show Complex.normSq (z - 1) = (z.re - 1) ^ 2 + z.im ^ 2 by
      simp [Complex.normSq, sub_eq_add_neg, pow_two, add_comm], hre_sq]
  calc (1 : ℝ) / (2 * z.im) = z.im * ((1 : ℝ) / (2 * z.im ^ 2)) := by field_simp
    _ ≤ z.im * ((1 : ℝ) / Complex.normSq (z - 1)) := mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le hnormSq_pos hnormSq_le) hz_im_pos.le
    _ = z.im / Complex.normSq (z - 1) := by simp [div_eq_mul_inv]

/-- Every $z \ne 1$ in the closure of `wedgeSet`
$= \{z \in \mathbb{C} : \lvert \operatorname{Re} z - 1\rvert < \operatorname{Im} z\}$ lies in the
upper half-plane $\mathbb{H} = \{z \in \mathbb{C} : \operatorname{Im} z > 0\}$. -/
public lemma mem_upperHalfPlane_of_mem_closure_wedgeSet_ne_one
    {z : ℂ} (hz : z ∈ closure wedgeSet) (hne : z ≠ (1 : ℂ)) :
    z ∈ UpperHalfPlane.upperHalfPlaneSet := by
  refine (lt_of_le_of_ne (closure_minimal (fun w (hw : w ∈ wedgeSet) => le_of_lt hw.1)
    (isClosed_le continuous_const continuous_im) hz) fun hzIm => hne ?_ : 0 < z.im)
  exact Complex.ext (by simp [sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (by simpa [hzIm] using closure_wedgeSet_subset_abs_re_sub_one_le_im hz)
    (abs_nonneg _) : |z.re - 1| = 0))]) (by simp [hzIm])

private lemma re_lineMap_smul (a b : ℂ) (t : ℝ) :
    (AffineMap.lineMap a b t).re = (1 - t) * a.re + t * b.re := by
  simp [AffineMap.lineMap_apply_module, Complex.add_re, Complex.real_smul, Complex.mul_re]

private lemma im_lineMap_smul (a b : ℂ) (t : ℝ) :
    (AffineMap.lineMap a b t).im = (1 - t) * a.im + t * b.im := by
  simp [AffineMap.lineMap_apply_module, Complex.add_im, Complex.real_smul, Complex.mul_im]

/-- Membership in `wedgeSet` for the vertical line segment from `1` to `1 + I`. -/
private lemma lineMap_z₃line_mem_wedgeSet {t : ℝ} (ht0 : 0 < t) :
    AffineMap.lineMap (1 : ℂ) ((1 : ℂ) + Complex.I) t ∈ wedgeSet := by
  simp [wedgeSet, re_lineMap_smul, im_lineMap_smul, Complex.I_re, Complex.I_im, Complex.one_re,
    Complex.one_im, Complex.add_re, Complex.add_im, ht0]

/-- Membership in `wedgeSet` for the line segment from `1 + I` to `I`, for `t ∈ (0, 1)`. -/
private lemma lineMap_z₄line_mem_wedgeSet {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    AffineMap.lineMap ((1 : ℂ) + Complex.I) Complex.I t ∈ wedgeSet := by
  refine wedgeSet_iff.mpr ⟨?_, ?_, ?_⟩ <;>
    simp [re_lineMap_smul, im_lineMap_smul] <;> linarith

/-- The Möbius inversion $z \mapsto -z^{-1} = -1/z$ on $\mathbb{C}$, with Lean's convention
$0^{-1} = 0$, so that it sends $0$ to $0$. -/
@[expose] public def mobiusInv (z : ℂ) : ℂ := -z⁻¹

/-- For every $z \in \mathbb{C}$, the complex derivative of `mobiusInv`, $w \mapsto -1/w$, at $z$ is
$1/z^2$. At $z = 0$ both sides are $0$, by Lean's conventions that the derivative at a point of
non-differentiability is $0$ and that $1/0 = 0$. -/
public lemma deriv_mobiusInv (z : ℂ) : deriv mobiusInv z = (1 : ℂ) / z ^ (2 : ℕ) := by
  simp [show mobiusInv = (fun z : ℂ => -z⁻¹) from rfl, deriv_inv, div_eq_mul_inv]

private lemma continuousOn_mobiusInv_segment_of_ne_zero (a b : ℂ)
    (segment_ne_zero : ∀ t : Set.Icc (0 : ℝ) 1, Path.segment a b t ≠ 0) :
    ContinuousOn mobiusInv (Set.range (Path.segment a b)) := by
  rintro _ ⟨t, rfl⟩
  exact (continuousAt_inv₀ (segment_ne_zero t)).neg.continuousWithinAt

/-- `mobiusInv` is continuous on the segment `-1 → -1 + I`. -/
private lemma continuousOn_mobiusInv_segment_z₁ :
    ContinuousOn mobiusInv (Set.range (Path.segment (-1 : ℂ) ((-1 : ℂ) + Complex.I))) := by
  simpa using continuousOn_mobiusInv_segment_of_ne_zero (-1) (-1 + I) segment_z₁_ne_zero

/-- `mobiusInv` is continuous on the segment `-1 + I → I`. -/
private lemma continuousOn_mobiusInv_segment_z₂ :
    ContinuousOn mobiusInv (Set.range (Path.segment ((-1 : ℂ) + Complex.I) Complex.I)) := by
  simpa using continuousOn_mobiusInv_segment_of_ne_zero (-1 + I) I segment_z₂_ne_zero

/-- The segment `-1 → -1 + I` mapped by `mobiusInv`, bundled as a path. -/
private abbrev mobiusInv_segment_z₁ :
    Path (mobiusInv (-1 : ℂ)) (mobiusInv ((-1 : ℂ) + Complex.I)) :=
  (Path.segment (-1 : ℂ) ((-1 : ℂ) + Complex.I)).map'
    (f := mobiusInv) (by simpa using continuousOn_mobiusInv_segment_z₁)

/-- The segment `-1 + I → I` mapped by `mobiusInv`, bundled as a path. -/
private abbrev mobiusInv_segment_z₂ :
    Path (mobiusInv ((-1 : ℂ) + Complex.I)) (mobiusInv Complex.I) :=
  (Path.segment ((-1 : ℂ) + Complex.I) Complex.I).map'
    (f := mobiusInv) (by simpa using continuousOn_mobiusInv_segment_z₂)

end

end MathlibExt.Geometry.SpherePacking

namespace MathlibExt.Geometry.SpherePacking.Contour

noncomputable section

open MeasureTheory MathlibExt.Geometry.SpherePacking.MagicFunction

/-- Change-of-variables for curve integrals on a straight segment: given a relation between `Ψ`
and `Ψ'` involving the derivative of `f`, rewrite the curve integral on `Path.segment a b` via
the mapped path `(Path.segment a b).map' f`. -/
private lemma curveIntegral_segment_eq_neg_curveIntegral_segment_map'_of
    {Ψ Ψ' : ℝ → ℂ → ℂ} (a b : ℂ) {f : ℂ → ℂ}
    (hf : ContinuousOn f (Set.range (Path.segment a b)))
    (hΨ : ∀ r : ℝ, ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 →
        (b - a) * Ψ r (AffineMap.lineMap a b t) =
          -(deriv (fun s : ℝ => f (AffineMap.lineMap a b s)) t) *
            Ψ' r (f (AffineMap.lineMap a b t)))
    (r : ℝ) :
    (∫ᶜ z in Path.segment a b, scalarOneForm (Ψ r) z) =
      -∫ᶜ z in (Path.segment a b).map' (f := f) hf, scalarOneForm (Ψ' r) z := by
  let γw : Path (f a) (f b) := (Path.segment a b).map' (f := f) hf
  have hExt : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 →
      γw.extend t = f (AffineMap.lineMap a b t) :=
    fun {t} ht => (γw.extend_apply ⟨ht.1.le, ht.2.le⟩).trans rfl
  rw [curveIntegral_segment (ω := scalarOneForm (Ψ r)) a b,
    curveIntegral_eq_intervalIntegral_deriv (ω := scalarOneForm (Ψ' r)) γw,
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr_ae_restrict (μ := (volume : Measure ℝ)) ?_
  simpa [Set.uIoc_of_le zero_le_one] using show
      (fun t : ℝ => scalarOneForm (Ψ r) (AffineMap.lineMap a b t) (b - a)) =ᵐ[
        (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)] fun t : ℝ =>
          -(scalarOneForm (Ψ' r) (γw.extend t) (deriv γw.extend t)) by
    filter_upwards [show ∀ᵐ t : ℝ ∂((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)),
        t ∈ Set.Ioo (0 : ℝ) 1 by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        Measure.ae_ne (volume.restrict (Set.Ioc 0 1)) 1] with t ht htne1
      exact ⟨ht.1, lt_of_le_of_ne ht.2 htne1⟩] with t ht
    simp [scalarOneForm_apply, hExt ht,
      show deriv γw.extend t = deriv (fun s : ℝ => f (AffineMap.lineMap a b s)) t by
        simpa using
          (Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => hExt hs).deriv_eq,
      hΨ r t ht]

end

end MathlibExt.Geometry.SpherePacking.Contour

namespace MathlibExt.Geometry.SpherePacking.MobiusInv

open Complex MathlibExt.Geometry.SpherePacking.MagicFunction

/-- Hypotheses for applying the Mobius inversion contour-change lemma on a segment `a → b`:
the segment stays in the upper half-plane, and `mobiusInv` is continuous on it. -/
private class SegmentHyp (a b : ℂ) : Prop where
  lineMap_im_pos : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 → 0 < (AffineMap.lineMap a b t).im
  continuousOn_mobiusInv_segment : ContinuousOn mobiusInv (Set.range (Path.segment a b))

/-- `SegmentHyp` for the segment `-1 → -1 + I`. -/
private instance segmentHyp_z₁ : SegmentHyp (-1 : ℂ) ((-1 : ℂ) + Complex.I) where
  lineMap_im_pos := fun t ht => by
    simpa [Contour.lineMap_z₁line, Contour.z₁line_im] using ht.1
  continuousOn_mobiusInv_segment := continuousOn_mobiusInv_segment_z₁

/-- `SegmentHyp` for the segment `-1 + I → I`. -/
private instance segmentHyp_z₂ : SegmentHyp ((-1 : ℂ) + Complex.I) Complex.I where
  lineMap_im_pos := fun _ _ => by simp [Contour.lineMap_z₂line]
  continuousOn_mobiusInv_segment := continuousOn_mobiusInv_segment_z₂

/-- Specialize `curveIntegral_segment_eq_neg_curveIntegral_segment_map'_of` to `mobiusInv`,
in the "minus derivative" form used in `perm_J12` contour changes. -/
private lemma curveIntegral_segment_neg_inv
    {Ψ₁_fourier Ψ₁' : ℝ → ℂ → ℂ} (a b : ℂ) [hs : SegmentHyp (a := a) (b := b)]
    (Ψ₁_fourier_eq_neg_deriv_mul : ∀ r : ℝ, ∀ z : ℂ, 0 < z.im →
        Ψ₁_fourier r z = -(deriv mobiusInv z) * Ψ₁' r (mobiusInv z))
    (r : ℝ) :
    (∫ᶜ z in Path.segment a b, scalarOneForm (Ψ₁_fourier r) z) =
      -∫ᶜ z in (Path.segment a b).map' (f := mobiusInv) (hs.continuousOn_mobiusInv_segment),
        scalarOneForm (Ψ₁' r) z := by
  refine
    Contour.curveIntegral_segment_eq_neg_curveIntegral_segment_map'_of
      (Ψ := Ψ₁_fourier) (Ψ' := Ψ₁') a b (f := mobiusInv) (hf := hs.continuousOn_mobiusInv_segment)
      (hΨ := fun r t ht => ?_) (r := r)
  have hz_im : 0 < (AffineMap.lineMap a b t).im := hs.lineMap_im_pos t ht
  have hz0 : AffineMap.lineMap a b t ≠ 0 := fun hz0 => (ne_of_gt hz_im) (by simp [hz0])
  have hfderiv : HasFDerivAt (𝕜 := ℝ) mobiusInv
      (ContinuousLinearMap.mulLeftRight ℝ ℂ (AffineMap.lineMap a b t)⁻¹
        (AffineMap.lineMap a b t)⁻¹) (AffineMap.lineMap a b t) := by
    have h := (hasFDerivAt_inv' (𝕜 := ℝ) (R := ℂ) hz0).neg
    rw [neg_neg] at h
    exact h
  have hderiv :=
    (show HasDerivAt (fun s : ℝ => mobiusInv (AffineMap.lineMap a b s))
        ((b - a) / (AffineMap.lineMap a b t) ^ (2 : ℕ)) t by
      simpa [mobiusInv, Function.comp_def, div_eq_mul_inv, pow_two, mul_assoc, mul_left_comm,
          mul_comm] using
        (hfderiv.comp_hasDerivAt t
          (AffineMap.hasDerivAt_lineMap (a := a) (b := b) (x := t)))).deriv
  simpa [hderiv, MathlibExt.Geometry.SpherePacking.deriv_mobiusInv, div_eq_mul_inv, mul_assoc,
    mul_left_comm, mul_comm] using
    congrArg (fun z => (b - a) * z)
      (Ψ₁_fourier_eq_neg_deriv_mul (r := r) (z := AffineMap.lineMap a b t) hz_im)

/-- Variant of `curveIntegral_segment_neg_inv` where the Fourier-side identity uses
`+(deriv mobiusInv)`. -/
private lemma curveIntegral_segment_pos_inv
    {Ψ₁_fourier Ψ₁' : ℝ → ℂ → ℂ} (a b : ℂ) [hs : SegmentHyp (a := a) (b := b)]
    (Ψ₁_fourier_eq_deriv_mul : ∀ r : ℝ, ∀ z : ℂ, 0 < z.im →
        Ψ₁_fourier r z = (deriv mobiusInv z) * Ψ₁' r (mobiusInv z))
    (r : ℝ) :
    (∫ᶜ z in Path.segment a b, scalarOneForm (Ψ₁_fourier r) z) =
      ∫ᶜ z in (Path.segment a b).map' (f := mobiusInv) (hs.continuousOn_mobiusInv_segment),
        scalarOneForm (Ψ₁' r) z := by
  have hω : (fun z : ℂ => scalarOneForm (fun z : ℂ => -Ψ₁' r z) z) =
      fun z : ℂ => -scalarOneForm (Ψ₁' r) z := by
    funext z; ext; simp [scalarOneForm_apply, mul_neg]
  simpa [hω] using curveIntegral_segment_neg_inv (Ψ₁_fourier := Ψ₁_fourier)
    (Ψ₁' := fun r z => -Ψ₁' r z) a b
    (Ψ₁_fourier_eq_neg_deriv_mul := fun r z hz => by
      simpa [neg_mul, mul_neg, neg_neg] using (Ψ₁_fourier_eq_deriv_mul (r := r) (z := z) hz)) r

end MathlibExt.Geometry.SpherePacking.MobiusInv

open MeasureTheory
open MathlibExt.Geometry.SpherePacking.MagicFunction

namespace MathlibExt.Geometry.SpherePacking.Contour

/-- For a map $\omega$ from $\mathbb{C}$ to the continuous $\mathbb{C}$-linear maps
$\mathbb{C} \to \mathbb{C}$ and a set $s \subseteq \mathbb{C}$, `ClosedOneFormOn ω s` says: $\omega$
is real-differentiable on $s$ and continuous on its closure (`DiffContOnCl ℝ ω s`), and for every
$x \in s$ and all $u$, $v$ in the tangent cone of $s$ at $x$, the real derivative $D\omega(x)$ of
$\omega$ within $s$ satisfies $D\omega(x)(u)(v) = D\omega(x)(v)(u)$. These are the hypotheses of
Mathlib's homotopy invariance of curve integrals. -/
public structure ClosedOneFormOn (ω : ℂ → ℂ →L[ℂ] ℂ) (s : Set ℂ) : Prop where
  diffContOnCl : DiffContOnCl ℝ ω s
  fderivWithin_symm :
    ∀ x ∈ s, ∀ u ∈ tangentConeAt ℝ s x, ∀ v ∈ tangentConeAt ℝ s x,
      fderivWithin ℝ ω s x u v = fderivWithin ℝ ω s x v u

/-- If $f : \mathbb{C} \to \mathbb{C}$ is holomorphic on the upper half-plane
$\mathbb{H} = \{z \in \mathbb{C} : \operatorname{Im} z > 0\}$ and continuous at $1$ within the
closure of `wedgeSet`, then the one-form $f(z)\,dz$ (`scalarOneForm f`) satisfies `ClosedOneFormOn`
on `wedgeSet`. -/
public lemma closedOneFormOn_scalarOneForm_wedgeSet {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hf1 : ContinuousWithinAt f (closure wedgeSet) 1) :
    ClosedOneFormOn (scalarOneForm f) wedgeSet where
  diffContOnCl := by
    refine MagicFunction.diffContOnCl_scalarOneForm
      ⟨(hf.restrictScalars ℝ).mono wedgeSet_subset_upperHalfPlaneSet, fun z hz => ?_⟩
    by_cases h1 : z = 1
    · subst h1; exact hf1
    · exact (hf.continuousOn.continuousAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds
        (mem_upperHalfPlane_of_mem_closure_wedgeSet_ne_one hz h1))).continuousWithinAt
  fderivWithin_symm _ hx _ _ _ _ :=
    MagicFunction.fderivWithin_scalarOneForm_symm_of_isOpen isOpen_wedgeSet hx
      (hf.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds
        (wedgeSet_subset_upperHalfPlaneSet hx)))

/-- Hypotheses for `perm_J12_contour_h1` independent of the specific 1-form `scalarOneForm`:
the homotopy stays inside `wedgeSet` and is `C²` on `Icc (0,1)²`. -/
private structure PermJ12ContourH1Hyp (m : ℂ → ℂ) (W : Set ℂ) : Prop where
  continuousOn_mobiusInv_segment_z₁ :
    ContinuousOn m (Set.range (Path.segment (-1 : ℂ) ((-1 : ℂ) + Complex.I)))
  mobiusInv_neg_one : m (-1 : ℂ) = 1
  homotopy_mem_wedgeSet :
    ∀ {x y : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 → y ∈ Set.Ioo (0 : ℝ) 1 →
      (AffineMap.lineMap (k := ℝ)
            (m (AffineMap.lineMap (-1 : ℂ) ((-1 : ℂ) + Complex.I) y))
            (AffineMap.lineMap (1 : ℂ) ((1 : ℂ) + Complex.I) y)) x ∈ W
  contDiffOn_homotopy :
    ContDiffOn ℝ 2
      (fun xy : ℝ × ℝ =>
        (AffineMap.lineMap (k := ℝ)
          (m (AffineMap.lineMap (-1 : ℂ) ((-1 : ℂ) + Complex.I) xy.2))
          (AffineMap.lineMap (1 : ℂ) ((1 : ℂ) + Complex.I) xy.2)) xy.1)
      (Set.Icc (0 : ℝ × ℝ) 1)

/-- Hypotheses for `perm_J12_contour_h2` (analogue of `PermJ12ContourH1Hyp`). -/
private structure PermJ12ContourH2Hyp (m : ℂ → ℂ) (W : Set ℂ) : Prop where
  continuousOn_mobiusInv_segment_z₂ :
    ContinuousOn m (Set.range (Path.segment ((-1 : ℂ) + Complex.I) Complex.I))
  mobiusInv_I : m Complex.I = Complex.I
  homotopy_mem_wedgeSet :
    ∀ {x y : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 → y ∈ Set.Ioo (0 : ℝ) 1 →
      (AffineMap.lineMap (k := ℝ)
            (m (AffineMap.lineMap ((-1 : ℂ) + Complex.I) Complex.I y))
            (AffineMap.lineMap ((1 : ℂ) + Complex.I) Complex.I y)) x ∈ W
  contDiffOn_homotopy :
    ContDiffOn ℝ 2
      (fun xy : ℝ × ℝ =>
        (AffineMap.lineMap (k := ℝ)
          (m (AffineMap.lineMap ((-1 : ℂ) + Complex.I) Complex.I xy.2))
          (AffineMap.lineMap ((1 : ℂ) + Complex.I) Complex.I xy.2)) xy.1)
      (Set.Icc (0 : ℝ × ℝ) 1)

/-- Bundled inputs to `perm_J12_contour_h1` (excluding the parameter `r`). -/
private structure PermJ12ContourH1Args (m : ℂ → ℂ) (Ψ₁' : ℝ → ℂ → ℂ)
    (W : Set ℂ) : Prop where
  closed_ω_wedgeSet : ∀ r : ℝ, ClosedOneFormOn (scalarOneForm (Ψ₁' r)) W
  hyp : PermJ12ContourH1Hyp m W

/-- Bundled inputs to `perm_J12_contour_h2` (excluding the parameter `r`). -/
private structure PermJ12ContourH2Args (m : ℂ → ℂ) (Ψ₁' : ℝ → ℂ → ℂ)
    (W : Set ℂ) : Prop where
  closed_ω_wedgeSet : ∀ r : ℝ, ClosedOneFormOn (scalarOneForm (Ψ₁' r)) W
  hyp : PermJ12ContourH2Hyp m W

private lemma perm_J12_contour_h_aux {m : ℂ → ℂ} {Ψ₁' : ℝ → ℂ → ℂ} {W : Set ℂ}
    (closed_ω_wedgeSet : ∀ r : ℝ, ClosedOneFormOn (scalarOneForm (Ψ₁' r)) W)
    (p0 p1 q0 q1 : ℂ)
    (continuousOn_mobiusInv_segment :
      ContinuousOn m (Set.range (Path.segment p0 p1)))
    (homotopy_mem_wedgeSet : ∀ {x y : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 → y ∈ Set.Ioo (0 : ℝ) 1 →
      (AffineMap.lineMap (k := ℝ) (m (AffineMap.lineMap p0 p1 y))
        (AffineMap.lineMap q0 q1 y)) x ∈ W)
    (contDiffOn_homotopy : ContDiffOn ℝ 2
      (fun xy : ℝ × ℝ => (AffineMap.lineMap (k := ℝ) (m (AffineMap.lineMap p0 p1 xy.2))
        (AffineMap.lineMap q0 q1 xy.2)) xy.1)
      (Set.Icc (0 : ℝ × ℝ) 1))
    (r : ℝ) :
    (∫ᶜ z in (Path.segment p0 p1).map' continuousOn_mobiusInv_segment,
          scalarOneForm (Ψ₁' r) z) +
        ∫ᶜ z in Path.segment (m p1) q1,
          scalarOneForm (Ψ₁' r) z =
      (∫ᶜ z in Path.segment (m p0) q0,
            scalarOneForm (Ψ₁' r) z) +
        ∫ᶜ z in Path.segment q0 q1, scalarOneForm (Ψ₁' r) z := by
  let ω : ℂ → ℂ →L[ℂ] ℂ := scalarOneForm (Ψ₁' r)
  let γ : Path (m p0) (m p1) :=
    (Path.segment p0 p1).map' continuousOn_mobiusInv_segment
  let δ : Path q0 q1 := Path.segment q0 q1; let I01 : Set ℝ := unitInterval
  let φ : (γ : C(I01, ℂ)).Homotopy δ := .affine ..
  have hφt : ∀ a ∈ Set.Ioo 0 1, ∀ b ∈ Set.Ioo 0 1, φ (a, b) ∈ W := fun a ha b hb => by
    exact homotopy_mem_wedgeSet (x := (a : ℝ)) (y := (b : ℝ)) ha hb
  have hcontdiff : ContDiffOn ℝ 2
      (fun xy : ℝ × ℝ ↦ Set.IccExtend zero_le_one (φ.extend xy.1) xy.2)
      (Set.Icc (0 : ℝ × ℝ) 1) := by
    refine (contDiffOn_congr ?_).2 contDiffOn_homotopy
    rintro ⟨x, y⟩ ⟨h0, h1⟩
    let xI : I01 := ⟨x, h0.1, h1.1⟩; let yI : I01 := ⟨y, h0.2, h1.2⟩
    calc Set.IccExtend (h := (zero_le_one : (0 : ℝ) ≤ 1)) (φ.extend x) y = (φ.extend x) yI := by
          simpa [yI] using
            (Set.IccExtend_of_mem (h := (zero_le_one : (0 : ℝ) ≤ 1)) (f := φ.extend x) ⟨h0.2, h1.2⟩)
      _ = φ (xI, yI) := by
          simpa [xI, yI] using
            (ContinuousMap.Homotopy.extend_apply_of_mem_I (F := φ) (ht := ⟨h0.1, h1.1⟩) (x := yI))
      _ = (Path.segment (γ yI) (δ yI) xI : ℂ) := rfl
      _ = _ := rfl
  have h :
      (∫ᶜ z in γ, ω z) + ∫ᶜ z in Path.segment (γ (1 : I01)) (δ (1 : I01)), ω z =
        (∫ᶜ z in δ, ω z) + ∫ᶜ z in Path.segment (γ (0 : I01)) (δ (0 : I01)), ω z := by
    simpa [show φ.evalAt (0 : I01) = Path.segment (γ (0 : I01)) (δ (0 : I01)) from rfl,
      show φ.evalAt (1 : I01) = Path.segment (γ (1 : I01)) (δ (1 : I01)) from rfl] using
      ContinuousMap.Homotopy.curveIntegral_add_curveIntegral_eq_of_diffContOnCl
        (𝕜 := ℂ) (E := ℂ) (F := ℂ) (γ₁ := γ) (γ₂ := δ) (t := W) (ω := ω) (φ := φ)
        hφt (by simpa [ω] using (closed_ω_wedgeSet (r := r)).diffContOnCl)
        (by simpa [ω] using (closed_ω_wedgeSet (r := r)).fderivWithin_symm) hcontdiff
  have h0 : γ (0 : I01) = m p0 := γ.source
  have h1 : γ (1 : I01) = m p1 := γ.target
  have h0' : δ (0 : I01) = q0 := δ.source
  have h1' : δ (1 : I01) = q1 := δ.target
  rw [h0, h1, h0', h1'] at h
  rw [add_comm (∫ᶜ z in Path.segment (m p0) q0, scalarOneForm (Ψ₁' r) z)]
  exact h

/-- Contour deformation `h1`: from mapped segment `(-1 → -1 + I)` to vertical segment
`(1 → 1 + I)` inside `wedgeSet`. -/
private lemma perm_J12_contour_h1 {m : ℂ → ℂ} {Ψ₁' : ℝ → ℂ → ℂ} {W : Set ℂ}
    (h : PermJ12ContourH1Args m Ψ₁' W) (r : ℝ) :
    (∫ᶜ z in
          (Path.segment (-1 : ℂ) ((-1 : ℂ) + Complex.I)).map'
            (h.hyp.continuousOn_mobiusInv_segment_z₁),
          scalarOneForm (Ψ₁' r) z) +
        ∫ᶜ z in Path.segment (m ((-1 : ℂ) + Complex.I)) ((1 : ℂ) + Complex.I),
          scalarOneForm (Ψ₁' r) z =
      ∫ᶜ z in Path.segment (1 : ℂ) ((1 : ℂ) + Complex.I), scalarOneForm (Ψ₁' r) z := by
  simpa [add_assoc, show (∫ᶜ z in Path.segment (m (-1 : ℂ)) (1 : ℂ),
      scalarOneForm (Ψ₁' r) z) = 0 by rw [h.hyp.mobiusInv_neg_one]; simp [Path.segment_same]] using
    perm_J12_contour_h_aux h.closed_ω_wedgeSet
      (-1 : ℂ) ((-1 : ℂ) + Complex.I) (1 : ℂ) ((1 : ℂ) + Complex.I)
      h.hyp.continuousOn_mobiusInv_segment_z₁ (@h.hyp.homotopy_mem_wedgeSet)
      h.hyp.contDiffOn_homotopy r

/-- Contour deformation `h2`: from mapped segment `(-1 + I → I)` to vertical segment
`(1 + I → I)` inside `wedgeSet`. -/
private lemma perm_J12_contour_h2 {m : ℂ → ℂ} {Ψ₁' : ℝ → ℂ → ℂ} {W : Set ℂ}
    (h : PermJ12ContourH2Args m Ψ₁' W) (r : ℝ) :
    ∫ᶜ z in
          (Path.segment ((-1 : ℂ) + Complex.I) Complex.I).map'
            (h.hyp.continuousOn_mobiusInv_segment_z₂),
          scalarOneForm (Ψ₁' r) z =
      (∫ᶜ z in Path.segment ((1 : ℂ) + Complex.I) Complex.I,
            scalarOneForm (Ψ₁' r) z) +
        ∫ᶜ z in Path.segment (m ((-1 : ℂ) + Complex.I)) ((1 : ℂ) + Complex.I),
          scalarOneForm (Ψ₁' r) z := by
  simpa [add_assoc, add_left_comm, add_comm, show (∫ᶜ z in Path.segment (m Complex.I)
      Complex.I, scalarOneForm (Ψ₁' r) z) = 0 by rw [h.hyp.mobiusInv_I]; simp [Path.segment_same]]
    using perm_J12_contour_h_aux h.closed_ω_wedgeSet
      (((-1 : ℂ) + Complex.I)) Complex.I (((1 : ℂ) + Complex.I)) Complex.I
      h.hyp.continuousOn_mobiusInv_segment_z₂ (@h.hyp.homotopy_mem_wedgeSet)
      h.hyp.contDiffOn_homotopy r

end MathlibExt.Geometry.SpherePacking.Contour

namespace MathlibExt.Geometry.SpherePacking

noncomputable section

open MathlibExt.Geometry.SpherePacking.Contour

private lemma mobiusInv_re_im (x y : ℝ) :
    (-( ((x : ℂ) + Complex.I * (y : ℂ)) )⁻¹ : ℂ).re = (-x) / (x ^ 2 + y ^ 2) ∧
      (-( ((x : ℂ) + Complex.I * (y : ℂ)) )⁻¹ : ℂ).im = y / (x ^ 2 + y ^ 2) := by
  constructor <;>
    simp [Complex.inv_re, Complex.inv_im, Complex.normSq, pow_two, neg_div]

/-- Along `-1 → -1 + I`, the Mobius inversion map lands in `wedgeSet`. -/
private lemma mobiusInv_lineMap_z₁_mem_wedgeSet
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    mobiusInv (AffineMap.lineMap (-1 : ℂ) ((-1 : ℂ) + Complex.I) t) ∈ wedgeSet := by
  rw [Contour.lineMap_z₁line, show mobiusInv (Contour.z₁line t) =
    -(↑(-1 : ℝ) + Complex.I * ↑t)⁻¹ from by simp [mobiusInv, Contour.z₁line]]
  obtain ⟨hre, him⟩ := mobiusInv_re_im (-1) t
  refine wedgeSet_iff.mpr ⟨by rw [him]; positivity, ?_⟩
  rw [hre, him]; simp only [fieldLt]
  constructor <;> nlinarith only [ht0, ht1]

/-- Along `-1 + I → I`, the Mobius inversion map lands in `wedgeSet`. -/
private lemma mobiusInv_lineMap_z₂_mem_wedgeSet
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    mobiusInv (AffineMap.lineMap ((-1 : ℂ) + Complex.I) Complex.I t) ∈ wedgeSet := by
  rw [Contour.lineMap_z₂line, show mobiusInv (Contour.z₂line t) =
      -(↑(t - 1) + Complex.I * ↑(1 : ℝ))⁻¹ from by
    simp [sub_eq_add_neg, add_comm, mobiusInv, Contour.z₂line]]
  obtain ⟨hre, him⟩ := mobiusInv_re_im (t - 1) 1
  refine wedgeSet_iff.mpr ⟨by rw [him]; positivity, ?_⟩
  rw [hre, him]; simp only [fieldLt, one_pow]
  constructor <;> nlinarith only [ht0, ht1]

/-- `C^2` smoothness of the homotopy map
`(x,y) ↦ lineMap (mobiusInv (lineMap p0 p1 y)) (lineMap q0 q1 y) x`
on the unit square, assuming `lineMap p0 p1 y ≠ 0` throughout. -/
private lemma contDiffOn_lineMap_mobiusInv_lineMap (p0 p1 q0 q1 : ℂ)
    (hne : ∀ xy ∈ Set.Icc (0 : ℝ × ℝ) 1, (AffineMap.lineMap p0 p1 xy.2) ≠ 0) :
    ContDiffOn ℝ 2
      (fun xy : ℝ × ℝ =>
        (AffineMap.lineMap (k := ℝ)
            (mobiusInv (AffineMap.lineMap p0 p1 xy.2))
            (AffineMap.lineMap q0 q1 xy.2)) xy.1)
      (Set.Icc (0 : ℝ × ℝ) 1) := by
  have hline (a b : ℂ) :
      ContDiffOn ℝ 2 (fun xy => AffineMap.lineMap a b xy.2) (Set.Icc (0 : ℝ × ℝ) 1) := by
    simp only [AffineMap.lineMap_apply_module]
    exact (((contDiff_const.sub contDiff_snd).smul_const a).contDiffOn).add
      ((contDiff_snd.smul_const b).contDiffOn)
  have hA : ContDiffOn ℝ 2 (fun xy : ℝ × ℝ => mobiusInv (AffineMap.lineMap p0 p1 xy.2))
      (Set.Icc (0 : ℝ × ℝ) 1) := by simpa [mobiusInv] using ((hline p0 p1).inv hne).neg
  simpa [AffineMap.lineMap_apply_module] using
    ((by fun_prop : ContDiffOn ℝ 2 (fun xy => (1 : ℝ) - xy.1) (Set.Icc (0 : ℝ × ℝ) 1)).smul hA).add
      ((by fun_prop : ContDiffOn ℝ 2 (fun xy => xy.1) (Set.Icc (0 : ℝ × ℝ) 1)).smul (hline q0 q1))

lemma perm_J12_contour_h1_mobiusInv_wedgeSet {Ψ₁' : ℝ → ℂ → ℂ}
    (closed_ω_wedgeSet : ∀ r : ℝ, ClosedOneFormOn (scalarOneForm (Ψ₁' r)) wedgeSet) (r : ℝ) :
    (∫ᶜ z in mobiusInv_segment_z₁, scalarOneForm (Ψ₁' r) z) +
        ∫ᶜ z in Path.segment (mobiusInv ((-1 : ℂ) + Complex.I)) ((1 : ℂ) + Complex.I),
          scalarOneForm (Ψ₁' r) z =
      ∫ᶜ z in Path.segment (1 : ℂ) ((1 : ℂ) + Complex.I), scalarOneForm (Ψ₁' r) z :=
  perm_J12_contour_h1 (m := mobiusInv) (Ψ₁' := Ψ₁') (W := wedgeSet)
    ⟨closed_ω_wedgeSet,
      { continuousOn_mobiusInv_segment_z₁ := continuousOn_mobiusInv_segment_z₁
        mobiusInv_neg_one := by simp [mobiusInv]
        homotopy_mem_wedgeSet := fun hx hy => convex_wedgeSet.lineMap_mem
          (mobiusInv_lineMap_z₁_mem_wedgeSet hy.1 hy.2)
          (lineMap_z₃line_mem_wedgeSet hy.1) ⟨hx.1.le, hx.2.le⟩
        contDiffOn_homotopy :=
          contDiffOn_lineMap_mobiusInv_lineMap (-1) (-1 + Complex.I) 1 (1 + Complex.I)
            fun ⟨_x, y⟩ ⟨h0, h1⟩ => segment_z₁_ne_zero ⟨y, ⟨h0.2, h1.2⟩⟩ }⟩ r

lemma perm_J12_contour_h2_mobiusInv_wedgeSet {Ψ₁' : ℝ → ℂ → ℂ}
    (closed_ω_wedgeSet : ∀ r : ℝ, ClosedOneFormOn (scalarOneForm (Ψ₁' r)) wedgeSet) (r : ℝ) :
    ∫ᶜ z in mobiusInv_segment_z₂, scalarOneForm (Ψ₁' r) z =
      (∫ᶜ z in Path.segment ((1 : ℂ) + Complex.I) Complex.I, scalarOneForm (Ψ₁' r) z) +
        ∫ᶜ z in Path.segment (mobiusInv ((-1 : ℂ) + Complex.I)) ((1 : ℂ) + Complex.I),
          scalarOneForm (Ψ₁' r) z :=
  perm_J12_contour_h2 (m := mobiusInv) (Ψ₁' := Ψ₁') (W := wedgeSet)
    ⟨closed_ω_wedgeSet,
      { continuousOn_mobiusInv_segment_z₂ := continuousOn_mobiusInv_segment_z₂
        mobiusInv_I := by simp [mobiusInv]
        homotopy_mem_wedgeSet := fun hx hy => convex_wedgeSet.lineMap_mem
          (mobiusInv_lineMap_z₂_mem_wedgeSet hy.1 hy.2)
          (lineMap_z₄line_mem_wedgeSet hy.1 hy.2) ⟨hx.1.le, hx.2.le⟩
        contDiffOn_homotopy :=
          contDiffOn_lineMap_mobiusInv_lineMap (-1 + Complex.I) Complex.I (1 + Complex.I) Complex.I
            fun ⟨_x, y⟩ ⟨h0, h1⟩ => segment_z₂_ne_zero ⟨y, ⟨h0.2, h1.2⟩⟩ }⟩ r

private lemma perm_12_contour_mobiusInv_wedgeSet_aux
    {Ψ₁_fourier Ψ₁' : ℝ → ℂ → ℂ} (s : ℂ)
    (closed_ω_wedgeSet : ∀ r : ℝ, ClosedOneFormOn (scalarOneForm (Ψ₁' r)) wedgeSet) (r : ℝ)
    (hseg1 : (∫ᶜ z in Path.segment (-1 : ℂ) ((-1 : ℂ) + Complex.I),
          scalarOneForm (Ψ₁_fourier r) z) =
        s * ∫ᶜ z in mobiusInv_segment_z₁, scalarOneForm (Ψ₁' r) z)
    (hseg2 : (∫ᶜ z in Path.segment ((-1 : ℂ) + Complex.I) Complex.I,
          scalarOneForm (Ψ₁_fourier r) z) =
        s * ∫ᶜ z in mobiusInv_segment_z₂, scalarOneForm (Ψ₁' r) z) :
    (∫ᶜ z in Path.segment (-1 : ℂ) ((-1 : ℂ) + Complex.I),
          scalarOneForm (Ψ₁_fourier r) z) +
        ∫ᶜ z in Path.segment ((-1 : ℂ) + Complex.I) Complex.I,
          scalarOneForm (Ψ₁_fourier r) z =
      s * ((∫ᶜ z in Path.segment (1 : ℂ) ((1 : ℂ) + Complex.I), scalarOneForm (Ψ₁' r) z) +
        ∫ᶜ z in Path.segment ((1 : ℂ) + Complex.I) Complex.I, scalarOneForm (Ψ₁' r) z) := by
  have := perm_J12_contour_h1_mobiusInv_wedgeSet closed_ω_wedgeSet r
  have := perm_J12_contour_h2_mobiusInv_wedgeSet closed_ω_wedgeSet r
  grind only

/-- Let $\Psi, \Psi' : \mathbb{R} \times \mathbb{C} \to \mathbb{C}$ (the variables `Ψ₁_fourier` and
`Ψ₁'`) and let $m(z) = -1/z$ be `mobiusInv`. Suppose that $\Psi(r, z) = -m'(z)\,\Psi'(r, m(z))$ for
every real $r$ and every $z$ with $\operatorname{Im} z > 0$, where $m'$ is the complex derivative of
$m$, and that for every real $r$ the one-form $\Psi'(r, z)\,dz$ satisfies `ClosedOneFormOn` on
`wedgeSet`. Then for every real $r$,

$$
\int_{[-1, -1 + i]} \Psi(r, z)\,dz + \int_{[-1 + i, i]} \Psi(r, z)\,dz
  = -\left(\int_{[1, 1 + i]} \Psi'(r, z)\,dz + \int_{[1 + i, i]} \Psi'(r, z)\,dz\right),
$$

where $\int_{[a, b]} F(z)\,dz$ is the curve integral of the one-form `scalarOneForm F` along the
segment path `Path.segment a b` from $a$ to $b$. -/
public lemma perm_J12_contour_mobiusInv_wedgeSet
    {Ψ₁_fourier Ψ₁' : ℝ → ℂ → ℂ}
    (Ψ₁_fourier_eq_neg_deriv_mul :
      ∀ r : ℝ, ∀ z : ℂ, 0 < z.im →
        Ψ₁_fourier r z = -(deriv mobiusInv z) * Ψ₁' r (mobiusInv z))
    (closed_ω_wedgeSet : ∀ r : ℝ, ClosedOneFormOn (scalarOneForm (Ψ₁' r)) wedgeSet)
    (r : ℝ) :
    (∫ᶜ z in Path.segment (-1 : ℂ) ((-1 : ℂ) + Complex.I),
          scalarOneForm (Ψ₁_fourier r) z) +
        ∫ᶜ z in Path.segment ((-1 : ℂ) + Complex.I) Complex.I,
          scalarOneForm (Ψ₁_fourier r) z =
      -((∫ᶜ z in Path.segment (1 : ℂ) ((1 : ℂ) + Complex.I),
            scalarOneForm (Ψ₁' r) z) +
          ∫ᶜ z in Path.segment ((1 : ℂ) + Complex.I) Complex.I,
            scalarOneForm (Ψ₁' r) z) := by
  simpa using
    perm_12_contour_mobiusInv_wedgeSet_aux (s := (-1 : ℂ)) closed_ω_wedgeSet r
      (hseg1 := by
        simpa [neg_one_mul] using MobiusInv.curveIntegral_segment_neg_inv
          (Ψ₁' := Ψ₁') (-1 : ℂ) ((-1 : ℂ) + Complex.I) Ψ₁_fourier_eq_neg_deriv_mul r)
      (hseg2 := by
        simpa [neg_one_mul] using MobiusInv.curveIntegral_segment_neg_inv
          (Ψ₁' := Ψ₁') ((-1 : ℂ) + Complex.I) Complex.I Ψ₁_fourier_eq_neg_deriv_mul r)

/-- Let $\Psi, \Psi' : \mathbb{R} \times \mathbb{C} \to \mathbb{C}$ (the variables `Ψ₁_fourier` and
`Ψ₁'`) and let $m(z) = -1/z$ be `mobiusInv`. Suppose that $\Psi(r, z) = m'(z)\,\Psi'(r, m(z))$ for
every real $r$ and every $z$ with $\operatorname{Im} z > 0$, where $m'$ is the complex derivative of
$m$, and that for every real $r$ the one-form $\Psi'(r, z)\,dz$ satisfies `ClosedOneFormOn` on
`wedgeSet`. Then for every real $r$,

$$
\int_{[-1, -1 + i]} \Psi(r, z)\,dz + \int_{[-1 + i, i]} \Psi(r, z)\,dz
  = \int_{[1, 1 + i]} \Psi'(r, z)\,dz + \int_{[1 + i, i]} \Psi'(r, z)\,dz,
$$

where $\int_{[a, b]} F(z)\,dz$ is the curve integral of the one-form `scalarOneForm F` along the
segment path `Path.segment a b` from $a$ to $b$. -/
public lemma perm_I12_contour_mobiusInv_wedgeSet
    {Ψ₁_fourier Ψ₁' : ℝ → ℂ → ℂ}
    (Ψ₁_fourier_eq_deriv_mul :
      ∀ r : ℝ, ∀ z : ℂ, 0 < z.im →
        Ψ₁_fourier r z = (deriv mobiusInv z) * Ψ₁' r (mobiusInv z))
    (closed_ω_wedgeSet : ∀ r : ℝ, ClosedOneFormOn (scalarOneForm (Ψ₁' r)) wedgeSet)
    (r : ℝ) :
    (∫ᶜ z in Path.segment (-1 : ℂ) ((-1 : ℂ) + Complex.I),
          scalarOneForm (Ψ₁_fourier r) z) +
        ∫ᶜ z in Path.segment ((-1 : ℂ) + Complex.I) Complex.I,
          scalarOneForm (Ψ₁_fourier r) z =
      (∫ᶜ z in Path.segment (1 : ℂ) ((1 : ℂ) + Complex.I),
            scalarOneForm (Ψ₁' r) z) +
          ∫ᶜ z in Path.segment ((1 : ℂ) + Complex.I) Complex.I,
            scalarOneForm (Ψ₁' r) z := by
  simpa using
    perm_12_contour_mobiusInv_wedgeSet_aux (s := (1 : ℂ)) closed_ω_wedgeSet r
      (hseg1 := by
        simpa using MobiusInv.curveIntegral_segment_pos_inv (Ψ₁' := Ψ₁')
          (-1 : ℂ) ((-1 : ℂ) + Complex.I) Ψ₁_fourier_eq_deriv_mul r)
      (hseg2 := by
        simpa using MobiusInv.curveIntegral_segment_pos_inv (Ψ₁' := Ψ₁')
          ((-1 : ℂ) + Complex.I) Complex.I Ψ₁_fourier_eq_deriv_mul r)

end

end MathlibExt.Geometry.SpherePacking

namespace MathlibExt.Geometry.SpherePacking.Contour

noncomputable section

open Set Filter MeasureTheory
open MathlibExt.Geometry.SpherePacking.MagicFunction
open scoped Topology Interval Complex

/-- For $a, b \in \mathbb{C}$, $f : \mathbb{C} \to \mathbb{C}$ and $g : \mathbb{R} \to \mathbb{C}$
with $g(t) = a + t\,(b - a)$ for every $t \in [0, 1]$ (that is, $g$ agrees there with
`AffineMap.lineMap a b`), the curve integral of the one-form $f(z)\,dz$ (`scalarOneForm f`) along
the segment path `Path.segment a b` equals $\int_0^1 (b - a)\,f(g(t))\,dt$. -/
public lemma curveIntegral_segment_eq_intervalIntegral (a b : ℂ) (f : ℂ → ℂ) (g : ℝ → ℂ)
    (hg : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → AffineMap.lineMap a b t = g t) :
    (∫ᶜ z in Path.segment a b, scalarOneForm f z) = ∫ t in (0 : ℝ)..1, (b - a) * f (g t) := by
  refine (curveIntegral_segment (ω := scalarOneForm f) a b).trans ?_
  refine intervalIntegral.integral_congr (μ := (volume : Measure ℝ)) fun t ht => ?_
  rw [scalarOneForm_apply]
  exact congrArg ((b - a) * f ·) (hg t (by simpa [Set.uIcc_of_le zero_le_one] using ht))

private def expNorm (r : ℝ) (z : ℂ) : ℝ := ‖cexp (z * (Complex.I * ((r : ℂ) * (Real.pi : ℂ))))‖

/-- From a function tending to `0` at `atImInfty`, get a height threshold `A > 0` past which the
norm is at most `1`. -/
private lemma exists_height_norm_le_one_of_tendsto_zero
    {ψS : UpperHalfPlane → ℂ} (hψS : Tendsto ψS UpperHalfPlane.atImInfty (𝓝 (0 : ℂ))) :
    ∃ A : ℝ, 0 < A ∧ ∀ τ : UpperHalfPlane, A ≤ τ.im → ‖ψS τ‖ ≤ (1 : ℝ) := by
  rcases (UpperHalfPlane.atImInfty_mem (S := {τ : UpperHalfPlane | ‖ψS τ‖ < (1 : ℝ)})).1
    (((tendsto_zero_iff_norm_tendsto_zero).1 hψS).eventually
      (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))) with ⟨A0, hA0⟩
  exact ⟨max A0 1, zero_lt_one.trans_le (le_max_right _ _),
    fun τ hτ => (hA0 τ ((le_max_left _ _).trans hτ)).le⟩

/-- Continuity of `expNorm r` at `1` gives a `δ`-neighbourhood where `expNorm r z ≤ M`. -/
private lemma exists_expNorm_bound (r M : ℝ) (hM : expNorm r 1 < M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {z : ℂ}, dist z (1 : ℂ) < δ → expNorm r z ≤ M := by
  rcases (Metric.continuousAt_iff.1 (by
    exact (continuousAt_id.mul continuousAt_const).cexp.norm :
    ContinuousAt (expNorm r) (1 : ℂ))) (M - expNorm r 1) (by linarith) with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun {z} hz => ?_⟩
  have := (abs_sub_lt_iff.1 (by simpa [Real.dist_eq] using hδ hz)).1
  linarith

/-- The image height `(gAct zH).im` is `≥ A` when `z` is close enough to `1`. -/
private lemma A_le_gAct_im_of {W : Set ℂ}
    {gAct : UpperHalfPlane → UpperHalfPlane}
    (hgAct_im : ∀ {z : ℂ} (hz : 0 < z.im),
      (gAct (⟨z, hz⟩ : UpperHalfPlane)).im = z.im / Complex.normSq (z - 1))
    (hre : ∀ {z : ℂ}, z ∈ closure W → |z.re - 1| ≤ z.im)
    {z : ℂ} (hzcl : z ∈ closure W) (hz1 : z ≠ (1 : ℂ)) (hz_im_pos : 0 < z.im)
    {A : ℝ} (hApos : 0 < A) (hdist_im : dist z (1 : ℂ) < 1 / (2 * A)) :
    A ≤ (gAct ⟨z, hz_im_pos⟩).im := by
  have hz_im_lt : z.im < 1 / (2 * A) := lt_of_le_of_lt
    (by simpa [abs_of_nonneg hz_im_pos.le] using Complex.abs_im_le_norm (z - 1))
    (by simpa [dist_eq_norm] using hdist_im)
  have hbound : (1 : ℝ) / (2 * z.im) ≤ z.im / Complex.normSq (z - 1) :=
    one_div_two_im_le_im_div_normSq_sub_one hz_im_pos hz1
      (hre hzcl)
  simpa [hgAct_im (z := z) (hz := hz_im_pos)] using ((lt_div_iff₀
    (by positivity : (0:ℝ) < 2 * z.im)).2 (by simpa [mul_assoc, mul_left_comm, mul_comm] using
      (lt_div_iff₀ (by positivity : (0:ℝ) < 2 * A)).1 hz_im_lt)).trans_le hbound |>.le

/-- Norm bound `‖Ψ₁' r z‖ ≤ (dist z 1)^k * M` from the structural hypotheses. -/
private lemma norm_Ψ₁'_le_of {ψS : UpperHalfPlane → ℂ} {ψT' : ℂ → ℂ}
    {Ψ₁' : ℝ → ℂ → ℂ} {gAct : UpperHalfPlane → UpperHalfPlane} {k : ℕ}
    (hΨ₁' : ∀ r : ℝ, ∀ z : ℂ, Ψ₁' r z = ψT' z * cexp ((Real.pi : ℂ) * Complex.I * (r : ℂ) * z))
    (hψT' : ∀ {z : ℂ} (hz : 0 < z.im),
      ψT' z = -ψS (gAct (⟨z, hz⟩ : UpperHalfPlane)) * (z - 1) ^ k) {r M : ℝ}
    {z : ℂ} (hz_im_pos : 0 < z.im)
    (hψS_le : ‖ψS (gAct ⟨z, hz_im_pos⟩)‖ ≤ 1) (hexpZ : expNorm r z ≤ M) :
    ‖Ψ₁' r z‖ ≤ (dist z (1 : ℂ)) ^ k * M := by
  have hψT_norm : ‖ψT' z‖ ≤ ‖(z - 1) ^ k‖ :=
    calc ‖ψT' z‖ = ‖ψS (gAct ⟨z, hz_im_pos⟩)‖ * ‖(z - 1) ^ k‖ := by
          simp [show ψT' z = -ψS (gAct ⟨z, hz_im_pos⟩) * (z - 1) ^ k from
            hψT' (z := z) (hz := hz_im_pos), norm_neg]
      _ ≤ 1 * ‖(z - 1) ^ k‖ := mul_le_mul_of_nonneg_right hψS_le (norm_nonneg _)
      _ = _ := by simp
  calc ‖Ψ₁' r z‖ = ‖ψT' z‖ * expNorm r z := by
        simp [hΨ₁', expNorm, show ((Real.pi : ℂ) * Complex.I * (r : ℂ) * z) =
          z * (Complex.I * ((r : ℂ) * (Real.pi : ℂ))) by ac_rfl]
    _ ≤ ‖(z - 1) ^ k‖ * expNorm r z :=
        mul_le_mul_of_nonneg_right hψT_norm (by simp [expNorm])
    _ ≤ ‖(z - 1) ^ k‖ * M := mul_le_mul_of_nonneg_left hexpZ (norm_nonneg _)
    _ = (dist z (1 : ℂ)) ^ k * M := by simp [dist_eq_norm, norm_pow]

/-- Let $W \subseteq \mathbb{C}$ and let $k \ge 1$ be an integer. Let
$\psi_S : \mathbb{H} \to \mathbb{C}$ (`ψS`) tend to $0$ as $\operatorname{Im} \tau \to \infty$, let
$g : \mathbb{H} \to \mathbb{H}$ (`gAct`) satisfy
$\operatorname{Im} g(z) = \operatorname{Im} z / \lvert z - 1\rvert^2$ for $z \in \mathbb{H}$, and
let $\psi_T : \mathbb{C} \to \mathbb{C}$ (`ψT'`) satisfy $\psi_T(1) = 0$ and
$\psi_T(z) = -\psi_S(g(z))\,(z - 1)^k$ for $z \in \mathbb{H}$. Let
$\Psi : \mathbb{R} \times \mathbb{C} \to \mathbb{C}$ (`Ψ₁'`) be
$\Psi(r, z) = \psi_T(z)\,e^{\pi i r z}$. If every $z \ne 1$ in the closure $\overline{W}$ lies in
$\mathbb{H}$, and every $z \in \overline{W}$ satisfies
$\lvert \operatorname{Re} z - 1\rvert \le \operatorname{Im} z$, then for every real $r$,
$\Psi(r, z) \to 0$ as $z \to 1$ within $\overline{W}$. Here $\mathbb{H}$ is the upper half-plane
$\{z \in \mathbb{C} : \operatorname{Im} z > 0\}$. -/
public lemma tendsto_Ψ₁'_one_within_closure_wedgeSet_of {W : Set ℂ}
    {ψS : UpperHalfPlane → ℂ} {ψT' : ℂ → ℂ} {Ψ₁' : ℝ → ℂ → ℂ}
    {gAct : UpperHalfPlane → UpperHalfPlane} {k : ℕ} (hk : 1 ≤ k)
    (hΨ₁' : ∀ r : ℝ, ∀ z : ℂ, Ψ₁' r z = ψT' z * cexp ((Real.pi : ℂ) * Complex.I * (r : ℂ) * z))
    (hψT'_one : ψT' (1 : ℂ) = 0)
    (hψS : Tendsto ψS UpperHalfPlane.atImInfty (𝓝 (0 : ℂ)))
    (hgAct_im : ∀ {z : ℂ} (hz : 0 < z.im),
      (gAct (⟨z, hz⟩ : UpperHalfPlane)).im = z.im / Complex.normSq (z - 1))
    (hψT' : ∀ {z : ℂ} (hz : 0 < z.im),
      ψT' z = -ψS (gAct (⟨z, hz⟩ : UpperHalfPlane)) * (z - 1) ^ k)
    (hmem : ∀ {z : ℂ}, z ∈ closure W → z ≠ (1 : ℂ) →
      z ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hre : ∀ {z : ℂ}, z ∈ closure W → |z.re - 1| ≤ z.im) (r : ℝ) :
    Tendsto (Ψ₁' r) (𝓝[closure W] (1 : ℂ)) (𝓝 0) := by
  set M : ℝ := expNorm r (1 : ℂ) + 1
  have hMpos : 0 < M := by linarith [show 0 ≤ expNorm r 1 from norm_nonneg _]
  obtain ⟨δexp, hδexp_pos, hExpBound⟩ := exists_expNorm_bound r M (by linarith)
  obtain ⟨A, hApos, hA⟩ := exists_height_norm_le_one_of_tendsto_zero hψS
  refine (Metric.tendsto_nhdsWithin_nhds).2 fun ε hε =>
    ⟨min δexp (min (min 1 (ε / M)) (1 / (2 * A))),
      lt_min hδexp_pos (lt_min (lt_min (by norm_num) (div_pos hε hMpos)) (by positivity)),
      fun z hzcl hdistz => ?_⟩
  by_cases hz1 : z = (1 : ℂ)
  · subst hz1; simpa [hΨ₁', hψT'_one] using hε
  have hz_im_pos : 0 < z.im := by
    simpa [UpperHalfPlane.upperHalfPlaneSet] using
      hmem hzcl hz1
  have hd1 := lt_of_lt_of_le hdistz (min_le_right _ _)
  have hd2 := lt_of_lt_of_le hd1 (min_le_left _ _)
  have hd3 := lt_of_lt_of_le hd2 (min_le_left _ _)
  have hdist_pow : (dist z (1 : ℂ)) ^ k < ε / M :=
    ((pow_le_pow_of_le_one dist_nonneg hd3.le hk).trans (by simp)).trans_lt
      (lt_of_lt_of_le hd2 (min_le_right _ _))
  have hmain := norm_Ψ₁'_le_of hΨ₁' hψT' hz_im_pos
    (hA _ <| A_le_gAct_im_of hgAct_im hre hzcl hz1 hz_im_pos hApos
      (lt_of_lt_of_le hd1 (min_le_right _ _)))
    (hExpBound (lt_of_lt_of_le hdistz (min_le_left _ _)))
  simpa [dist_eq_norm] using hmain.trans_lt ((lt_div_iff₀ hMpos).mp hdist_pow)

end

end MathlibExt.Geometry.SpherePacking.Contour
