/-
Copyright (c) 2025 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/MagicFunction/IntegralParametrisations.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved the namespaces `MagicFunction` and
`SpherePacking` into `MathlibExt.Geometry.SpherePacking` and `SpherePacking.ForMathlib` into
`MathlibExt`; adapted the proofs to the current Mathlib API and replaced helpers
by Mathlib or ATLAS declarations;
then renamed, privatized and deduplicated declarations and cited the published sources by
statement number.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic

/-!
# Integral parametrisations

Explicit complex-valued parametrisations `z₁`--`z₆` used to rewrite contour integrals in the magic
function argument, together with their extensions `z₁'`--`z₆'` to all real parameters.
-/

namespace MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations

open Set Complex Real

local notation "ℍ₀" => UpperHalfPlane.upperHalfPlaneSet

noncomputable section Parametrisations

/-- The vertical segment from $-1$ to $-1 + i$, parametrised by $t \in [0, 1]$: $z_1(t) = -1 + i t$.
-/
@[expose] public def z₁ (t : Icc (0 : ℝ) 1) : ℂ := -1 + I * t
/-- The horizontal segment from $-1 + i$ to $i$, parametrised by $t \in [0, 1]$:
$z_2(t) = -1 + t + i$. -/
@[expose] public def z₂ (t : Icc (0 : ℝ) 1) : ℂ := -1 + t + I
/-- The vertical segment from $1$ to $1 + i$, parametrised by $t \in [0, 1]$: $z_3(t) = 1 + i t$. -/
@[expose] public def z₃ (t : Icc (0 : ℝ) 1) : ℂ := 1 + I * t
/-- The horizontal segment from $1 + i$ to $i$, parametrised by $t \in [0, 1]$:
$z_4(t) = 1 - t + i$. -/
@[expose] public def z₄ (t : Icc (0 : ℝ) 1) : ℂ := 1 - t + I
/-- The vertical segment from $0$ to $i$, parametrised by $t \in [0, 1]$: $z_5(t) = i t$. -/
@[expose] public def z₅ (t : Icc (0 : ℝ) 1) : ℂ := I * t
/-- The vertical ray from $i$ upwards, parametrised by real $t \ge 1$: $z_6(t) = i t$. -/
@[expose] public def z₆ (t : Ici (1 : ℝ)) : ℂ := I * t

/-- The extension of `z₁` to all real $t$ that is constant outside $[0, 1]$:
$z_1'(t) = z_1(\max(0, \min(1, t)))$. Thus $z_1'(t) = -1 + i t$ for $0 \le t \le 1$, $z_1'(t) = -1$
for $t < 0$ and $z_1'(t) = -1 + i$ for $t > 1$. -/
@[expose] public def z₁' (t : ℝ) : ℂ := IccExtend (zero_le_one) z₁ t
/-- The extension of `z₂` to all real $t$ that is constant outside $[0, 1]$:
$z_2'(t) = z_2(\max(0, \min(1, t)))$. Thus $z_2'(t) = -1 + t + i$ for $0 \le t \le 1$,
$z_2'(t) = -1 + i$ for $t < 0$ and $z_2'(t) = i$ for $t > 1$. -/
@[expose] public def z₂' (t : ℝ) : ℂ := IccExtend (zero_le_one) z₂ t
/-- The extension of `z₃` to all real $t$ that is constant outside $[0, 1]$:
$z_3'(t) = z_3(\max(0, \min(1, t)))$. Thus $z_3'(t) = 1 + i t$ for $0 \le t \le 1$, $z_3'(t) = 1$
for $t < 0$ and $z_3'(t) = 1 + i$ for $t > 1$. -/
@[expose] public def z₃' (t : ℝ) : ℂ := IccExtend (zero_le_one) z₃ t
/-- The extension of `z₄` to all real $t$ that is constant outside $[0, 1]$:
$z_4'(t) = z_4(\max(0, \min(1, t)))$. Thus $z_4'(t) = 1 - t + i$ for $0 \le t \le 1$,
$z_4'(t) = 1 + i$ for $t < 0$ and $z_4'(t) = i$ for $t > 1$. -/
@[expose] public def z₄' (t : ℝ) : ℂ := IccExtend (zero_le_one) z₄ t
/-- The extension of `z₅` to all real $t$ that is constant outside $[0, 1]$:
$z_5'(t) = z_5(\max(0, \min(1, t)))$. Thus $z_5'(t) = i t$ for $0 \le t \le 1$, $z_5'(t) = 0$ for
$t < 0$ and $z_5'(t) = i$ for $t > 1$. -/
@[expose] public def z₅' (t : ℝ) : ℂ := IccExtend (zero_le_one) z₅ t
/-- The extension of `z₆` to all real $t$ that is constant on $(-\infty, 1]$:
$z_6'(t) = z_6(\max(1, t))$. Thus $z_6'(t) = i t$ for $t \ge 1$ and $z_6'(t) = i$ for $t < 1$. -/
@[expose] public def z₆' (t : ℝ) : ℂ := IciExtend z₆ t

/-- For every real $t$, the extended horizontal segment `z₂'` has $\operatorname{Im} z_2'(t) = 1$.
-/
@[simp] public lemma im_z₂'_eq_one (t : ℝ) : (z₂' t).im = (1 : ℝ) := by
  simp [z₂', Set.IccExtend_apply, z₂]
/-- For every real $t$, the extended horizontal segment `z₄'` has $\operatorname{Im} z_4'(t) = 1$.
-/
@[simp] public lemma im_z₄'_eq_one (t : ℝ) : (z₄' t).im = (1 : ℝ) := by
  simp [z₄', Set.IccExtend_apply, z₄]
/-- For every real $t$, the extended horizontal segment `z₂'` has $\operatorname{Im} z_2'(t) > 0$.
-/
public lemma im_z₂'_pos_all (t : ℝ) : 0 < (z₂' t).im := by simp [im_z₂'_eq_one]
/-- For every real $t$, the extended horizontal segment `z₄'` has $\operatorname{Im} z_4'(t) > 0$.
-/
public lemma im_z₄'_pos_all (t : ℝ) : 0 < (z₄' t).im := by simp [im_z₄'_eq_one]

/-- For every real $t$, the extended segment `z₅'` satisfies $\lvert z_5'(t)\rvert \le 1$. -/
public lemma norm_z₅'_le_one (t : ℝ) : ‖z₅' t‖ ≤ 1 := by
  simp [z₅', Set.IccExtend_apply, z₅, Complex.norm_real, abs_of_nonneg]

/-- For every real $t$, the extended segment `z₁'` satisfies $\lvert z_1'(t)\rvert \le 2$. -/
public lemma norm_z₁'_le_two (t : ℝ) : ‖z₁' t‖ ≤ 2 := by
  set u : ℝ := max 0 (min 1 t) with hu
  rw [show z₁' t = (-1 : ℂ) + (I : ℂ) * (u : ℂ) from by simp [z₁', Set.IccExtend_apply, z₁, hu]]
  refine (norm_add_le _ _).trans ?_
  simp [Complex.norm_real, abs_of_nonneg (by simp [hu] : (0 : ℝ) ≤ u)]
  linarith [show u ≤ 1 by simp [hu]]

/-- For every real $t$, the extended segment `z₂'` satisfies $\lvert z_2'(t)\rvert \le 2$. -/
public lemma norm_z₂'_le_two (t : ℝ) : ‖z₂' t‖ ≤ 2 := by
  set u : ℝ := max 0 (min 1 t) with hu
  have hnorm : ‖(-1 : ℂ) + (u : ℂ)‖ ≤ 1 := by
    rw [show ‖(-1 : ℂ) + (u : ℂ)‖ = |u - 1| from by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using Complex.norm_real (u - 1)]
    grind only [= max_def, = min_def, = abs.eq_1]
  rw [show z₂' t = ((-1 : ℂ) + (u : ℂ)) + (I : ℂ) from by simp [z₂', Set.IccExtend_apply, z₂, hu]]
  exact (norm_add_le _ _).trans (by linarith [hnorm, show ‖(I : ℂ)‖ = 1 by simp])

/-- For every real $t$, the extended segment `z₄'` satisfies $\lvert z_4'(t)\rvert \le 2$. -/
public lemma norm_z₄'_le_two (t : ℝ) : ‖z₄' t‖ ≤ 2 := by
  set u : ℝ := max 0 (min 1 t) with hu
  have hnorm : ‖(1 : ℂ) - (u : ℂ)‖ ≤ 1 := by
    rw [show ‖(1 : ℂ) - (u : ℂ)‖ = |1 - u| from by simpa using Complex.norm_real (1 - u),
      abs_of_nonneg (sub_nonneg.mpr (by simp [hu] : u ≤ 1))]
    linarith [show (0 : ℝ) ≤ u by simp [hu]]
  rw [show z₄' t = ((1 : ℂ) - (u : ℂ)) + (I : ℂ) from by
    simp [z₄', Set.IccExtend_apply, z₄, hu, sub_eq_add_neg]]
  exact (norm_add_le _ _).trans (by linarith [hnorm, show ‖(I : ℂ)‖ = 1 by simp])

end Parametrisations

section UpperHalfPlane

open scoped UpperHalfPlane

private lemma im_pos_of_mapsto {s : Set ℝ} {f : ℝ → ℂ} (hf : MapsTo f s ℍ₀) {t : ℝ} (ht : t ∈ s) :
    0 < (f t).im := by simpa [UpperHalfPlane.upperHalfPlaneSet] using hf ht

/-- `z₁'` sends `Ioc 0 1` into ℍ. -/
private lemma z₁'_mapsto : MapsTo z₁' (Ioc 0 1) ℍ₀ := fun _ ht => by
  simpa [UpperHalfPlane.upperHalfPlaneSet, z₁', IccExtend_of_mem, mem_Icc_of_Ioc ht, z₁] using ht.1
/-- For $0 < t \le 1$, the extended segment `z₁'` has $\operatorname{Im} z_1'(t) > 0$. -/
public lemma im_z₁'_pos {t : ℝ} (ht : t ∈ Ioc 0 1) : 0 < (z₁' t).im :=
  im_pos_of_mapsto z₁'_mapsto ht
/-- The extended segment `z₂'` maps $[0, 1]$ into the upper half-plane
$\mathbb{H} = \{z \in \mathbb{C} : \operatorname{Im} z > 0\}$. -/
public lemma z₂'_mapsto : MapsTo z₂' (Icc 0 1) ℍ₀ := fun _ ht => by
  simp [UpperHalfPlane.upperHalfPlaneSet, z₂', IccExtend_of_mem zero_le_one z₂ ht, z₂]
/-- For $0 \le t \le 1$, the extended segment `z₂'` has $\operatorname{Im} z_2'(t) > 0$. -/
public lemma im_z₂'_pos {t : ℝ} (ht : t ∈ Icc 0 1) : 0 < (z₂' t).im :=
  im_pos_of_mapsto z₂'_mapsto ht
/-- `z₃'` sends `Ioc 0 1` into ℍ. -/
private lemma z₃'_mapsto : MapsTo z₃' (Ioc 0 1) ℍ₀ := fun _ ht => by
  simpa [UpperHalfPlane.upperHalfPlaneSet, z₃', IccExtend_of_mem, mem_Icc_of_Ioc ht, z₃] using ht.1
/-- For $0 < t \le 1$, the extended segment `z₃'` has $\operatorname{Im} z_3'(t) > 0$. -/
public lemma im_z₃'_pos {t : ℝ} (ht : t ∈ Ioc 0 1) : 0 < (z₃' t).im :=
  im_pos_of_mapsto z₃'_mapsto ht
/-- The extended segment `z₄'` maps $[0, 1]$ into the upper half-plane
$\mathbb{H} = \{z \in \mathbb{C} : \operatorname{Im} z > 0\}$. -/
public lemma z₄'_mapsto : MapsTo z₄' (Icc 0 1) ℍ₀ := fun _ ht => by
  simp [UpperHalfPlane.upperHalfPlaneSet, z₄', IccExtend_of_mem zero_le_one z₄ ht, z₄]
/-- For $0 \le t \le 1$, the extended segment `z₄'` has $\operatorname{Im} z_4'(t) > 0$. -/
public lemma im_z₄'_pos {t : ℝ} (ht : t ∈ Icc 0 1) : 0 < (z₄' t).im :=
  im_pos_of_mapsto z₄'_mapsto ht
/-- `z₅'` sends `Ioc 0 1` into ℍ. -/
private lemma z₅'_mapsto : MapsTo z₅' (Ioc 0 1) ℍ₀ := fun _ ht => by
  simpa [UpperHalfPlane.upperHalfPlaneSet, z₅', IccExtend_of_mem, mem_Icc_of_Ioc ht, z₅] using ht.1
/-- For $0 < t \le 1$, the extended segment `z₅'` has $\operatorname{Im} z_5'(t) > 0$. -/
public lemma im_z₅'_pos {t : ℝ} (ht : t ∈ Ioc 0 1) : 0 < (z₅' t).im :=
  im_pos_of_mapsto z₅'_mapsto ht
/-- The extended ray `z₆'` maps $[1, \infty)$ into the upper half-plane
$\mathbb{H} = \{z \in \mathbb{C} : \operatorname{Im} z > 0\}$. -/
public lemma z₆'_mapsto : MapsTo z₆' (Ici 1) ℍ₀ := fun _ ht => by
  simpa [UpperHalfPlane.upperHalfPlaneSet, z₆', IciExtend_of_mem, ht, z₆] using one_pos.trans_le ht

end UpperHalfPlane

/-- For $0 \le t \le 1$, the extended segment `z₁'` satisfies $z_1'(t) = -1 + i t$. -/
public lemma z₁'_eq_of_mem {t : ℝ} (ht : t ∈ Icc 0 1) : z₁' t = -1 + I * t := by
  rw [z₁', IccExtend_of_mem zero_le_one z₁ ht, z₁]
/-- For $0 \le t \le 1$, the extended segment `z₂'` satisfies $z_2'(t) = -1 + t + i$. -/
public lemma z₂'_eq_of_mem {t : ℝ} (ht : t ∈ Icc 0 1) : z₂' t = -1 + t + I := by
  rw [z₂', IccExtend_of_mem zero_le_one z₂ ht, z₂]
/-- For $0 \le t \le 1$, the extended segment `z₃'` satisfies $z_3'(t) = 1 + i t$. -/
public lemma z₃'_eq_of_mem {t : ℝ} (ht : t ∈ Icc 0 1) : z₃' t = 1 + I * t := by
  rw [z₃', IccExtend_of_mem zero_le_one z₃ ht, z₃]
/-- For $0 \le t \le 1$, the extended segment `z₄'` satisfies $z_4'(t) = 1 - t + i$. -/
public lemma z₄'_eq_of_mem {t : ℝ} (ht : t ∈ Icc 0 1) : z₄' t = 1 - t + I := by
  rw [z₄', IccExtend_of_mem zero_le_one z₄ ht, z₄]
/-- For $0 \le t \le 1$, the extended segment `z₅'` satisfies $z_5'(t) = i t$. -/
public lemma z₅'_eq_of_mem {t : ℝ} (ht : t ∈ Icc 0 1) : z₅' t = I * t := by
  rw [z₅', IccExtend_of_mem zero_le_one z₅ ht, z₅]
/-- For $t \ge 1$, the extended ray `z₆'` satisfies $z_6'(t) = i t$. -/
public lemma z₆'_eq_of_mem {t : ℝ} (ht : t ∈ Ici 1) : z₆' t = I * t := by
  rw [z₆', IciExtend_of_mem z₆ ht, z₆]

/-! ### Continuity of `z₁'`--`z₅'` -/

/-- The extended segment `z₁'`, as a function $\mathbb{R} \to \mathbb{C}$, is continuous. -/
@[fun_prop] public lemma continuous_z₁' : Continuous z₁' :=
  Continuous.Icc_extend' (f := z₁) <| by unfold z₁; fun_prop

/-- The extended segment `z₂'`, as a function $\mathbb{R} \to \mathbb{C}$, is continuous. -/
@[fun_prop] public lemma continuous_z₂' : Continuous z₂' :=
  Continuous.Icc_extend' (f := z₂) <| by unfold z₂; fun_prop

/-- The extended segment `z₃'`, as a function $\mathbb{R} \to \mathbb{C}$, is continuous. -/
@[fun_prop] public lemma continuous_z₃' : Continuous z₃' :=
  Continuous.Icc_extend' (f := z₃) <| by unfold z₃; fun_prop

/-- The extended segment `z₄'`, as a function $\mathbb{R} \to \mathbb{C}$, is continuous. -/
@[fun_prop] public lemma continuous_z₄' : Continuous z₄' :=
  Continuous.Icc_extend' (f := z₄) <| by unfold z₄; fun_prop

/-- The extended segment `z₅'`, as a function $\mathbb{R} \to \mathbb{C}$, is continuous. -/
@[fun_prop] public lemma continuous_z₅' : Continuous z₅' :=
  Continuous.Icc_extend' (f := z₅) <| by unfold z₅; fun_prop

end MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
