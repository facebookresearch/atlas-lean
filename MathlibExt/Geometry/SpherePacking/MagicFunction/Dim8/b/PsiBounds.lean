/-
Copyright (c) 2025 Sphere Packing in Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sphere Packing in Lean contributors
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/MagicFunction/b/PsiBounds.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved the namespaces `MagicFunction` and
`SpherePacking` into `MathlibExt.Geometry.SpherePacking` and the root-level declarations into
`MathlibExt.Geometry.SpherePacking.MagicFunction.b`; adapted the proofs to
the current Mathlib API and replaced helpers by Mathlib or ATLAS declarations;
then renamed, privatized and deduplicated declarations and cited the published sources by
statement number.
-/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import MathlibExt.Geometry.SpherePacking.MagicFunction.IntegralParametrisations
public import MathlibExt.NumberTheory.ModularForms.Discriminant.Basic
public import MathlibExt.NumberTheory.ModularForms.ThetaConstants.Basic
public import MathlibExt.NumberTheory.ModularForms.ThetaConstants.Positivity
public import MathlibExt.NumberTheory.ModularForms.ThetaConstants.SlashActions
public import MathlibExt.NumberTheory.ModularForms.ThetaConstants.JacobiIdentity
public import MathlibExt.NumberTheory.ModularForms.ImaginaryAxis.Restriction

import Mathlib.NumberTheory.ModularForms.JacobiTheta.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.Compact
import MathlibExt.Analysis.Distribution.RadialSchwartzCutoff
import MathlibExt.NumberTheory.ModularForms.SlashGenerators.Helpers

/-!
# Definitions and bounds for the `ψ`-functions

Defines `ψI`, `ψT`, `ψS` (and their `ℂ`-extensions `ψI'`, `ψT'`, `ψS'`) in terms of Jacobi
theta functions, used in the definition of the `-1`-eigenfunction `b`. Also packages the six
contour integrals `J₁'`-`J₆'` and the radial profile `b'`.

Provides the analytic bounds on `ψS` needed to prove the Schwartz decay of the integrals
defining Viazovska's magic function `b`, including `‖H₂(it)‖ ≤ C * exp(-π t)` for `t ≥ 1` and
`‖ψS(it)‖ ≤ C * exp(-π t)` for `t ≥ 1`.

Here `H₂ = θ₁₀⁴`, `H₃ = θ₀₀⁴` and `H₄ = θ₀₁⁴`, so `h`, `ψI`, `ψT` and `ψS` are the functions of
[Via, (42)–(45)], and `J₁'`–`J₆'` split the contour integrals of [Via, (52)] into six segments.

## References

* [Via] M. S. Viazovska, *The sphere packing problem in dimension 8*, Ann. of Math. (2) 185 (2017),
  no. 3, 991–1015, arXiv:1603.04246; equations and propositions are numbered as in the
  Annals version.
-/

open MathlibExt.ThetaConstants MathlibExt.Discriminant MathlibExt.SlashGenerators
  MathlibExt.ImaginaryAxis MathlibExt.QSeries

open UpperHalfPlane hiding I
open Complex Real Asymptotics Filter Topology Manifold SlashInvariantForm Matrix ModularGroup
  ModularForm SlashAction MatrixGroups

local notation "GL(" n ", " R ")" "⁺" => Matrix.GLPos (Fin n) R

namespace MathlibExt.Geometry.SpherePacking.MagicFunction.b

noncomputable section defs

/-- The function $h = 128\,(H_3 + H_4)/H_2^2$ on $\mathbb{H}$ of [Via, (42)], where
$H_2 = \Theta_2^4$, $H_3 = \Theta_3^4$ and $H_4 = \Theta_4^4$; the $\psi$-functions are built from
it by slash actions. -/
@[expose] public def h : ℍ → ℂ := 128 • (H₃_MF + H₄_MF) / (H₂_MF ^ 2)

/-- The function $\psi_I = h - h|_{-2}(ST)$ on $\mathbb{H}$ [Via, (43)], where $|_{-2}$ is the
weight $-2$ slash action, $(f|_{-2}\gamma)(z) = (cz + d)^2 f(\gamma z)$ for
$\gamma \in \mathrm{SL}(2, \mathbb{Z})$ with bottom row $(c, d)$, and $S$, $T$ are the elements of
$\mathrm{SL}(2, \mathbb{Z})$ acting by $Sz = -1/z$ and $Tz = z + 1$. -/
@[expose] public def ψI : ℍ → ℂ := h - h ∣[-2] (S * T)

/-- The function $\psi_T = \psi_I|_{-2}T$ on $\mathbb{H}$ [Via, (44)], where $|_{-2}$ is the weight
$-2$ slash action and $T \in \mathrm{SL}(2, \mathbb{Z})$ acts by $Tz = z + 1$. -/
@[expose] public def ψT : ℍ → ℂ := ψI ∣[-2] T

/-- The function $\psi_S = \psi_I|_{-2}S$ on $\mathbb{H}$ [Via, (45)], where $|_{-2}$ is the weight
$-2$ slash action and $S \in \mathrm{SL}(2, \mathbb{Z})$ acts by $Sz = -1/z$. -/
@[expose] public def ψS : ℍ → ℂ := ψI ∣[-2] S

/-- The extension $\psi_I'$ of $\psi_I$ to $\mathbb{C}$: $\psi_I'(z) = \psi_I(z)$ if
$\operatorname{Im} z > 0$ and $\psi_I'(z) = 0$ otherwise. -/
@[expose] public def ψI' (z : ℂ) : ℂ := if hz : 0 < z.im then ψI ⟨z, hz⟩ else 0

/-- The extension $\psi_S'$ of $\psi_S$ to $\mathbb{C}$: $\psi_S'(z) = \psi_S(z)$ if
$\operatorname{Im} z > 0$ and $\psi_S'(z) = 0$ otherwise. -/
@[expose] public def ψS' (z : ℂ) : ℂ := if hz : 0 < z.im then ψS ⟨z, hz⟩ else 0

/-- The extension $\psi_T'$ of $\psi_T$ to $\mathbb{C}$: $\psi_T'(z) = \psi_T(z)$ if
$\operatorname{Im} z > 0$ and $\psi_T'(z) = 0$ otherwise. -/
@[expose] public def ψT' (z : ℂ) : ℂ := if hz : 0 < z.im then ψT ⟨z, hz⟩ else 0
end defs

section eq

section aux

lemma z_plus_one_nonzero (z : ℍ) : (z + 1 : ℂ) ≠ 0 := fun hz =>
  lt_irrefl (0 : ℝ) (by simpa [hz] using (by simpa using z.2 : 0 < (z + 1 : ℂ).im))

/-- For $z \in \mathbb{H}$ and $F : \mathbb{H} \to \mathbb{C}$, the weight $-2$ slash action of
$S$ satisfies $(F|_{-2}S)(z) = F(Sz)\,z^2$, where $Sz = -1/z$. -/
public lemma slashS' (z : ℍ) (F : ℍ → ℂ) :
    (F ∣[(-2 : ℤ)] (S)) (z) = F (S • z) * (z : ℂ) ^ (2 : ℕ) := by
  simp [SL_slash_apply, S, denom, pow_two]

lemma slashS'' (z : ℍ) (F : ℍ → ℂ) :
    F (S • z) = (F ∣[(2 : ℤ)] (S)) (z) * (z : ℂ) ^ (2 : ℕ) := by
  simp [SL_slash_apply, S, denom, pow_two, UpperHalfPlane.ne_zero z, mul_assoc]

lemma slashT (z : ℍ) (F : ℍ → ℂ) : (F ∣[(2 : ℤ)] T) z = F (T • z) := by
  simp [SL_slash_apply, T, denom]

lemma slashT' (z : ℍ) (F : ℍ → ℂ) : (F ∣[(-2 : ℤ)] T) z = F (T • z) := by
  simp [SL_slash_apply, T, denom]

/-- For $z \in \mathbb{H}$ and $F : \mathbb{H} \to \mathbb{C}$, the weight $-2$ slash action of
$ST$ satisfies $(F|_{-2}ST)(z) = F(STz)\,(z + 1)^2$, where $STz = -1/(z + 1)$. -/
public lemma slashST' (z : ℍ) (F : ℍ → ℂ) :
    (F ∣[(-2 : ℤ)] (S * T)) z = F ((S * T) • z) * (z + 1 : ℂ) ^ (2 : ℕ) := by
  rw [SL_slash_apply, ModularGroup.denom_apply]
  simp [pow_two]

lemma slashST'' (z : ℍ) (F : ℍ → ℂ) :
    F ((S * T) • z) = (F ∣[(2 : ℤ)] (S * T)) (z) * (z + 1 : ℂ) ^ 2 := by
  rw [SL_slash_apply, ModularGroup.denom_apply]
  simp [pow_two, z_plus_one_nonzero z, mul_assoc]

end aux

/-- The modular form `H₂_MF` of level $\Gamma(2)$ and weight $2$ has underlying function
$H_2 = \Theta_2^4$. -/
@[simp] public lemma coe_H₂_MF : (H₂_MF : ℍ → ℂ) = H₂ := rfl

/-- The modular form `H₃_MF` of level $\Gamma(2)$ and weight $2$ has underlying function
$H_3 = \Theta_3^4$. -/
@[simp] public lemma coe_H₃_MF : (H₃_MF : ℍ → ℂ) = H₃ := rfl

/-- The modular form `H₄_MF` of level $\Gamma(2)$ and weight $2$ has underlying function
$H_4 = \Theta_4^4$. -/
@[simp] public lemma coe_H₄_MF : (H₄_MF : ℍ → ℂ) = H₄ := rfl

/-- As functions on $\mathbb{H}$,
$\psi_I = 128\,\big((H_3 + H_4)/H_2^2 + (H_4 - H_2)/H_3^2\big)$. -/
public lemma ψI_eq :
    ψI = 128 • ((H₃_MF + H₄_MF) / (H₂_MF ^ 2) + (H₄_MF - H₂_MF) / H₃_MF ^ 2) := by
  rw [ψI, h]
  conv_rhs => rw [smul_add]
  conv_lhs => rw [sub_eq_add_neg, smul_div_assoc 128 (⇑H₃_MF + ⇑H₄_MF) (⇑H₂_MF ^ 2)]
  simp only [Int.reduceNeg, add_right_inj]
  ext z
  have hz1 : (z + 1 : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (z_plus_one_nonzero z)
  rw [Pi.neg_apply, slashST',
    show (128 • ((⇑H₃_MF + ⇑H₄_MF) / (⇑H₂_MF ^ 2))) ((S * T) • z) =
        128 • ((H₃_MF ((S * T) • z) + H₄_MF ((S * T) • z)) / ((H₂_MF ((S * T) • z)) ^ 2)) from by
      simp only [nsmul_eq_mul, Nat.cast_ofNat, sl_moeb, map_mul, Pi.div_apply, Pi.add_apply,
        Pi.mul_apply, Pi.ofNat_apply, Pi.pow_apply],
    slashST'' z ⇑H₂_MF, slashST'' z ⇑H₃_MF, slashST'' z ⇑H₄_MF,
    coe_H₂_MF, coe_H₃_MF, coe_H₄_MF, slash_mul, slash_mul, slash_mul, H₂_S_action, H₃_S_action,
    H₄_S_action, SlashAction.neg_slash, SlashAction.neg_slash, SlashAction.neg_slash, H₂_T_action,
    H₃_T_action, H₄_T_action, neg_neg, ← add_mul]
  nth_rw 2 [pow_two]
  rw [← mul_assoc, mul_div_mul_comm, div_self hz1, mul_one]
  nth_rw 2 [mul_comm]
  rw [← mul_assoc, ← pow_two, ← div_div, smul_mul_assoc, div_mul_comm, div_self hz1, one_mul,
    ← neg_nsmul, neg_div', add_comm ]
  simp only [Pi.neg_apply, neg_add_rev, neg_neg, even_two, Even.neg_pow, nsmul_eq_mul,
    Nat.cast_ofNat, Pi.smul_apply, Pi.div_apply, Pi.sub_apply, Pi.pow_apply, mul_eq_mul_left_iff,
    OfNat.ofNat_ne_zero, or_false]
  rw [sub_eq_add_neg]

/-- As functions on $\mathbb{H}$,
$\psi_T = 128\,\big((H_3 + H_4)/H_2^2 + (H_2 + H_3)/H_4^2\big)$. -/
public lemma ψT_eq :
    ψT = 128 * ((H₃_MF + H₄_MF) / (H₂_MF ^ 2) + (H₂_MF + H₃_MF) / H₄_MF ^ 2) := by
  rw [ψT, ψI_eq]
  ext z
  rw [slashT']
  simp only [Pi.smul_apply, Pi.add_apply, Pi.div_apply, Pi.pow_apply, Pi.sub_apply, smul_add,
    nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply]
  rw [← slashT z ⇑H₂_MF, ← slashT z ⇑H₃_MF, ← slashT z ⇑H₄_MF,
    coe_H₂_MF, coe_H₃_MF, coe_H₄_MF, H₂_T_action, H₃_T_action, H₄_T_action]
  simp [← mul_add, add_comm (H₄ z) (H₃ z), add_comm (H₃ z) (H₂ z)]

/-- As functions on $\mathbb{H}$,
$\psi_S = 128\,\big((H_4 - H_2)/H_3^2 - (H_2 + H_3)/H_4^2\big)$. -/
public lemma ψS_eq' :
    ψS = 128 * ((H₄_MF - H₂_MF) / (H₃_MF ^ 2) - (H₂_MF + H₃_MF) / H₄_MF ^ 2) := by
  rw [ψS, ψI_eq]
  ext z
  rw [slashS']
  simp only [Pi.smul_apply, Pi.add_apply, Pi.div_apply, Pi.pow_apply,
    Pi.sub_apply, smul_add, nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply]
  rw [slashS'' z ⇑H₂_MF, slashS'' z ⇑H₃_MF, slashS'' z ⇑H₄_MF,
    coe_H₂_MF, coe_H₃_MF, coe_H₄_MF, H₂_S_action, H₃_S_action, H₄_S_action]
  simp only [Pi.neg_apply]
  field_simp [show (z : ℂ) ≠ 0 from ne_zero z]; ring

/-- A rearranged explicit formula for `ψS`, derived from `ψS_eq'`. -/
private lemma ψS_eq :
    ψS = 128 * (- ((H₂_MF + H₃_MF) / H₄_MF ^ 2) - (H₂_MF - H₄_MF) / (H₃_MF ^ 2)) := by
  rw [ψS_eq']; ext z; simp [sub_eq_add_neg]; ring

/-- $\psi_I = \psi_T + \psi_S$ as functions on $\mathbb{H}$. -/
public lemma ψI_eq_add_ψT_ψS : ψI = ψT + ψS := by
  ext z; simp [ψI_eq, ψT_eq, ψS_eq, sub_eq_add_neg]; ring

end eq

section rels

/-- $\psi_T|_{-2}T = \psi_I$, where $|_{-2}$ is the weight $-2$ slash action. -/
public lemma ψT_slash_T : ψT ∣[-2] T = ψI := by
  ext z
  rw [ψT_eq, ψI_eq, slashT']
  simp only [Pi.mul_apply, Pi.ofNat_apply, Pi.add_apply, Pi.div_apply, Pi.pow_apply, Pi.smul_apply,
    Pi.sub_apply, smul_add, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← slashT z ⇑H₂_MF, ← slashT z ⇑H₃_MF, ← slashT z ⇑H₄_MF,
    coe_H₂_MF, coe_H₃_MF, coe_H₄_MF, H₂_T_action, H₃_T_action, H₄_T_action]
  simp [← mul_add, add_comm (H₄ z) (H₃ z), add_comm (-H₂ z) (H₄ z), sub_eq_add_neg]

/-- $\psi_S|_{-2}S = \psi_I$, where $|_{-2}$ is the weight $-2$ slash action. -/
public lemma ψS_slash_S : ψS ∣[-2] S = ψI := by
  rw [ψS, ← slash_mul, ModularGroup.S_mul_S_eq]; norm_num

/-- $\psi_S|_{-2}(ST) = \psi_T$, where $|_{-2}$ is the weight $-2$ slash action. -/
public lemma ψS_slash_ST : ψS ∣[-2] (S * T) = ψT := by
  rw [ψS, ψT, ← slash_mul, ← mul_assoc, ModularGroup.S_mul_S_eq]
  simp [show Even (-2 : ℤ) from ⟨-1, by ring⟩]

/-- $\psi_S|_{-2}T = -\psi_S$, where $|_{-2}$ is the weight $-2$ slash action; this matches the
half-integral powers of $q$ in the expansion of $\psi_S$ [Via, (51)]. -/
public lemma ψS_slash_T : ψS ∣[-2] T = -ψS := by
  ext z
  rw [ψS_eq', slashT']
  simp only [Pi.mul_apply, Pi.add_apply, Pi.div_apply, Pi.pow_apply, Pi.sub_apply]
  rw [← slashT z ⇑H₂_MF, ← slashT z ⇑H₃_MF, ← slashT z ⇑H₄_MF,
    coe_H₂_MF, coe_H₃_MF, coe_H₄_MF, H₂_T_action, H₃_T_action, H₄_T_action]
  simp [sub_eq_add_neg, add_comm]; ring

/-- $\psi_T|_{-2}S = -\psi_T$, where $|_{-2}$ is the weight $-2$ slash action. -/
public lemma ψT_slash_S : ψT ∣[-2] S = -ψT := by
  ext z
  rw [ψT_eq, slashS']
  simp only [Pi.mul_apply, Pi.ofNat_apply, Pi.add_apply, Pi.div_apply, Pi.pow_apply, Pi.neg_apply]
  rw [slashS'' z ⇑H₂_MF, slashS'' z ⇑H₃_MF, slashS'' z ⇑H₄_MF,
    coe_H₂_MF, coe_H₃_MF, coe_H₄_MF, H₂_S_action, H₃_S_action, H₄_S_action]
  simp only [Pi.neg_apply, neg_mul, even_two, Even.neg_pow]
  field_simp [show (z : ℂ) ≠ 0 from ne_zero z]; ring

/-- $\psi_S|_{-2}(STS) = -\psi_T$, where $|_{-2}$ is the weight $-2$ slash action. -/
public lemma ψS_slash_STS : ψS ∣[-2] (S * T * S) = -ψT := by
  ext z
  rw [slash_mul, slash_mul, ψS_slash_S]
  simpa [ψT] using congrArg (fun f => f z) (ψT_slash_S : ψT ∣[-2] S = -ψT)

end rels

end MathlibExt.Geometry.SpherePacking.MagicFunction.b

namespace MathlibExt.Geometry.SpherePacking.MagicFunction.b.PsiParamRelations

open Set MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations

private lemma ψT'_eq_ψI'_of_ψT_eq_ψI {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (h : ψT ⟨z, hz⟩ = ψI ⟨w, hw⟩) : ψT' z = ψI' w := by
  simpa [ψT', ψI', hz, hw] using h

/-- For $t \in [0, 1]$, $\psi_T'(-1 + it) = \psi_I'(it)$, that is,
$\psi_T'(z_1'(t)) = \psi_I'(z_5'(t))$ for the parametrisations `z₁'` and `z₅'`, where $\psi_T'$ and
$\psi_I'$ are the extensions of $\psi_T$ and $\psi_I$ to $\mathbb{C}$ by $0$ off $\mathbb{H}$ (at
$t = 0$ both sides are $0$). -/
public lemma ψT'_z₁'_eq_ψI'_z₅' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ψT' (z₁' t) = ψI' (z₅' t) := by
  by_cases ht0 : t = 0
  · subst ht0
    simp [ψT', ψI', z₁'_eq_of_mem (t := 0) (by simp), z₅'_eq_of_mem (t := 0) (by simp)]
  · have htIoc : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
    have hz1 : 0 < (z₁' t).im := im_z₁'_pos (t := t) htIoc
    have hz5 : 0 < (z₅' t).im := im_z₅'_pos (t := t) htIoc
    refine ψT'_eq_ψI'_of_ψT_eq_ψI hz1 hz5 ?_
    have heq : ((1 : ℝ) +ᵥ (⟨z₁' t, hz1⟩ : ℍ) : ℍ) = ⟨z₅' t, hz5⟩ := by
      ext1; simp [z₁'_eq_of_mem (t := t) ht, z₅'_eq_of_mem (t := t) ht, add_left_comm, add_comm]
    simpa [heq] using (show ψT (⟨z₁' t, hz1⟩ : ℍ) = ψI ((1 : ℝ) +ᵥ ⟨z₁' t, hz1⟩) by
      simp [ψT, modular_slash_T_apply])

/-- For $t \in [0, 1]$, $\psi_T'(1 + it) = \psi_I'(it)$, that is,
$\psi_T'(z_3'(t)) = \psi_I'(z_5'(t))$ for the parametrisations `z₃'` and `z₅'`, where $\psi_T'$ and
$\psi_I'$ are the extensions of $\psi_T$ and $\psi_I$ to $\mathbb{C}$ by $0$ off $\mathbb{H}$ (at
$t = 0$ both sides are $0$). -/
public lemma ψT'_z₃'_eq_ψI'_z₅' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ψT' (z₃' t) = ψI' (z₅' t) := by
  by_cases ht0 : t = 0
  · subst ht0
    simp [ψT', ψI', z₃'_eq_of_mem (t := 0) (by simp), z₅'_eq_of_mem (t := 0) (by simp)]
  · have htIoc : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
    have hz3 : 0 < (z₃' t).im := im_z₃'_pos (t := t) htIoc
    have hz5 : 0 < (z₅' t).im := im_z₅'_pos (t := t) htIoc
    refine ψT'_eq_ψI'_of_ψT_eq_ψI hz3 hz5 ?_
    simpa [show ((1 : ℝ) +ᵥ (⟨z₅' t, hz5⟩ : ℍ) : ℍ) = ⟨z₃' t, hz3⟩ from rfl] using
      (show ψT ((1 : ℝ) +ᵥ (⟨z₅' t, hz5⟩ : ℍ)) = ψI (⟨z₅' t, hz5⟩ : ℍ) by
        simpa [modular_slash_T_apply] using congrFun ψT_slash_T (⟨z₅' t, hz5⟩ : ℍ))

end MathlibExt.Geometry.SpherePacking.MagicFunction.b.PsiParamRelations

noncomputable section bDefs

local notation "V" => EuclideanSpace ℝ (Fin 8)

open Set Complex Real MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations

namespace MathlibExt.Geometry.SpherePacking.MagicFunction.b.RealIntegrals

/-- The first of the six contour integrals defining the radial profile of $b$: for real $x$,
$J_1'(x) = \int_0^1 i\,\psi_T'(z)\,e^{\pi i x z}\,dt$ with $z = z_1'(t) = -1 + it$, the vertical
segment from $-1$ to $-1 + i$. -/
@[expose] public def J₁' (x : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, I * ψT' (z₁' t) * cexp (π * I * x * (z₁' t))
/-- The contour integral $J_2'$ in the radial profile of $b$: for real $x$,
$J_2'(x) = \int_0^1 \psi_T'(z)\,e^{\pi i x z}\,dt$ with $z = z_2'(t) = -1 + t + i$, the horizontal
segment from $-1 + i$ to $i$. -/
@[expose] public def J₂' (x : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, ψT' (z₂' t) * cexp (π * I * x * (z₂' t))
/-- The contour integral $J_3'$ in the radial profile of $b$: for real $x$,
$J_3'(x) = \int_0^1 i\,\psi_T'(z)\,e^{\pi i x z}\,dt$ with $z = z_3'(t) = 1 + it$, the vertical
segment from $1$ to $1 + i$. -/
@[expose] public def J₃' (x : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, I * ψT' (z₃' t) * cexp (π * I * x * (z₃' t))
/-- The contour integral $J_4'$ in the radial profile of $b$: for real $x$,
$J_4'(x) = \int_0^1 -\psi_T'(z)\,e^{\pi i x z}\,dt$ with $z = z_4'(t) = 1 - t + i$, the horizontal
segment from $1 + i$ to $i$. -/
@[expose] public def J₄' (x : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, -1 * ψT' (z₄' t) * cexp (π * I * x * (z₄' t))
/-- The contour integral $J_5'$ in the radial profile of $b$: for real $x$,
$J_5'(x) = -2 \int_0^1 i\,\psi_I'(z)\,e^{\pi i x z}\,dt$ with $z = z_5'(t) = it$, the vertical
segment from $0$ to $i$. -/
@[expose] public def J₅' (x : ℝ) : ℂ :=
  -2 * ∫ t in (0 : ℝ)..1, I * ψI' (z₅' t) * cexp (π * I * x * (z₅' t))
/-- The contour integral $J_6'$ in the radial profile of $b$: for real $x$,
$J_6'(x) = -2 \int_{[1, \infty)} i\,\psi_S'(it)\,e^{-\pi x t}\,dt$, along the ray $z_6'(t) = it$,
$t \ge 1$ (a Bochner integral, so $J_6'(x) = 0$ when the integrand is not integrable). -/
@[expose] public def J₆' (x : ℝ) : ℂ :=
  -2 * ∫ t in Ici (1 : ℝ), I * ψS' (z₆' t) * cexp (π * I * x * (z₆' t))

/-- The function $b'(x) = J_1'(x) + J_2'(x) + J_3'(x) + J_4'(x) + J_5'(x) + J_6'(x)$ of real $x$,
the radial profile of the magic function $b$ in the variable $x = \lVert v\rVert^2$. -/
@[expose] public def b' (x : ℝ) := J₁' x + J₂' x + J₃' x + J₄' x + J₅' x + J₆' x

end MathlibExt.Geometry.SpherePacking.MagicFunction.b.RealIntegrals
open MathlibExt.Geometry.SpherePacking.MagicFunction.b.RealIntegrals

namespace MathlibExt.Geometry.SpherePacking.MagicFunction.b.RadialFunctions

/-- The radial function $x \mapsto J_1'(\lVert x\rVert^2)$ on $\mathbb{R}^8$. -/
@[expose] public def J₁ (x : V) : ℂ := J₁' (‖x‖ ^ 2)
/-- The radial function $x \mapsto J_2'(\lVert x\rVert^2)$ on $\mathbb{R}^8$. -/
@[expose] public def J₂ (x : V) : ℂ := J₂' (‖x‖ ^ 2)
/-- The radial function $x \mapsto J_3'(\lVert x\rVert^2)$ on $\mathbb{R}^8$. -/
@[expose] public def J₃ (x : V) : ℂ := J₃' (‖x‖ ^ 2)
/-- The radial function $x \mapsto J_4'(\lVert x\rVert^2)$ on $\mathbb{R}^8$. -/
@[expose] public def J₄ (x : V) : ℂ := J₄' (‖x‖ ^ 2)
/-- The radial function $x \mapsto J_5'(\lVert x\rVert^2)$ on $\mathbb{R}^8$. -/
@[expose] public def J₅ (x : V) : ℂ := J₅' (‖x‖ ^ 2)
/-- The radial function $x \mapsto J_6'(\lVert x\rVert^2)$ on $\mathbb{R}^8$. -/
@[expose] public def J₆ (x : V) : ℂ := J₆' (‖x‖ ^ 2)

end MathlibExt.Geometry.SpherePacking.MagicFunction.b.RadialFunctions

end bDefs

namespace MathlibExt.Geometry.SpherePacking.MagicFunction.b.PsiBounds

open scoped Topology UpperHalfPlane Manifold
open Complex Real Filter Topology UpperHalfPlane Set

/-- For $z \in \mathbb{H}$,

$$\psi_S(z) = \frac{-128\,H_2\,(2H_2^2 + 5H_2 H_4 + 5H_4^2)}{H_3^2\,H_4^2},$$

where $H_j$ stands for $H_j(z)$. -/
public lemma ψS_apply_eq_factor (z : ℍ) :
    ψS z =
      (-128 : ℂ) *
        (H₂ z * (2 * (H₂ z) ^ 2 + 5 * (H₂ z) * (H₄ z) + 5 * (H₄ z) ^ 2)) /
          ((H₃ z) ^ 2 * (H₄ z) ^ 2) := by
  have hJ : H₃ z = H₂ z + H₄ z := by
    simpa using congrArg (fun f : ℍ → ℂ => f z) jacobi_identity.symm
  refine (eq_div_iff (mul_ne_zero (pow_ne_zero 2 (H₃_ne_zero z))
    (pow_ne_zero 2 (H₄_ne_zero z)))).2 ?_
  rw [show ψS z = 128 * (((H₄ z - H₂ z) / (H₃ z) ^ 2) - ((H₂ z + H₃ z) / (H₄ z) ^ 2)) by
    simpa using congrArg (fun f : ℍ → ℂ => f z) ψS_eq']
  field_simp [H₃_ne_zero z, H₄_ne_zero z]
  simp [hJ]; ring_nf

/-- $\psi_S$ is continuous on $\mathbb{H}$. -/
public lemma continuous_ψS : Continuous ψS := by
  have hH2 := mdifferentiable_H₂.continuous; have hH3 := mdifferentiable_H₃.continuous
  have hH4 := mdifferentiable_H₄.continuous
  rw [ψS_eq']
  exact continuous_const.mul
    (((hH4.sub hH2).div (hH3.pow 2) (fun z => pow_ne_zero 2 (H₃_ne_zero z))).sub
      ((hH2.add hH3).div (hH4.pow 2) (fun z => pow_ne_zero 2 (H₄_ne_zero z))))

/-- $\psi_T$ is continuous on $\mathbb{H}$. -/
public lemma continuous_ψT : Continuous ψT := by
  have hH2 := mdifferentiable_H₂.continuous; have hH3 := mdifferentiable_H₃.continuous
  have hH4 := mdifferentiable_H₄.continuous
  rw [ψT_eq]
  exact continuous_const.mul
    (((hH3.add hH4).div (hH2.pow 2) (fun z => pow_ne_zero 2 (H₂_ne_zero z))).add
      ((hH2.add hH3).div (hH4.pow 2) (fun z => pow_ne_zero 2 (H₄_ne_zero z))))

/-- $\psi_I$ is continuous on $\mathbb{H}$. -/
public lemma continuous_ψI : Continuous ψI := by
  have hH2 := mdifferentiable_H₂.continuous; have hH3 := mdifferentiable_H₃.continuous
  have hH4 := mdifferentiable_H₄.continuous
  rw [show ψI = fun z : ℍ =>
        (128 : ℂ) * ((H₃ z + H₄ z) / (H₂ z) ^ 2) +
          (128 : ℂ) * ((H₄ z - H₂ z) / (H₃ z) ^ 2) from funext fun z => by
    simpa [nsmul_eq_mul, mul_add, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm,
      mul_comm] using congrArg (fun f : ℍ → ℂ => f z) ψI_eq]
  exact (continuous_const.mul
    ((hH3.add hH4).div (hH2.pow 2) (fun z => pow_ne_zero 2 (H₂_ne_zero z)))).add
    (continuous_const.mul
      ((hH4.sub hH2).div (hH3.pow 2) (fun z => pow_ne_zero 2 (H₃_ne_zero z))))

/-- $\psi_S(z) \to 0$ as $\operatorname{Im} z \to \infty$. -/
public theorem tendsto_ψS_atImInfty : Tendsto ψS atImInfty (𝓝 (0 : ℂ)) := by
  have hH2 := H₂_tendsto_atImInfty; have hH4 := H₄_tendsto_atImInfty
  have hpoly :
      Tendsto (fun z : ℍ => 2 * (H₂ z) ^ 2 + 5 * (H₂ z) * (H₄ z) + 5 * (H₄ z) ^ 2)
        atImInfty (𝓝 (5 : ℂ)) := by
    have h1 : Tendsto (fun z : ℍ => 2 * (H₂ z) ^ 2) atImInfty (𝓝 (0 : ℂ)) := by
      simpa using tendsto_const_nhds.mul (hH2.pow 2)
    have h2 : Tendsto (fun z : ℍ => 5 * (H₂ z) * (H₄ z)) atImInfty (𝓝 (0 : ℂ)) := by
      simpa [mul_assoc] using tendsto_const_nhds.mul (hH2.mul hH4)
    have h3 : Tendsto (fun z : ℍ => 5 * (H₄ z) ^ 2) atImInfty (𝓝 (5 : ℂ)) := by
      simpa using tendsto_const_nhds.mul (hH4.pow 2)
    simpa [add_assoc] using (h1.add h2).add h3
  rw [show ψS = fun z : ℍ =>
        -((128 : ℂ) *
            (H₂ z * (2 * (H₂ z) ^ 2 + 5 * (H₂ z) * (H₄ z) + 5 * (H₄ z) ^ 2))) /
          ((H₃ z) ^ 2 * (H₄ z) ^ 2) from funext fun z => by simp [ψS_apply_eq_factor]]
  convert ((tendsto_const_nhds (x := (128 : ℂ))).mul (hH2.mul hpoly)).neg.div
    (by simpa using (H₃_tendsto_atImInfty.pow 2).mul (hH4.pow 2)) (by norm_num : (1 : ℂ) ≠ 0)
    using 2
  simp

/-- There is $M$ with $\lvert \psi_S(it)\rvert \le M$ for all real $t \ge 1$. -/
public lemma exists_bound_norm_ψS_resToImagAxis_Ici_one :
    ∃ M, ∀ t : ℝ, 1 ≤ t → ‖ψS.resToImagAxis t‖ ≤ M := by
  rcases eventually_atTop.1 <|
    ((tendsto_zero_iff_norm_tendsto_zero).1 (by
      simpa using Function.tendsto_resToImagAxis_atImInfty (F := ψS) (l := (0 : ℂ))
        tendsto_ψS_atImInfty : Tendsto (fun t : ℝ => ψS.resToImagAxis t) atTop (𝓝 (0 : ℂ)))
      ).eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)) with ⟨A, hA⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 1) (b := max A 1)).bddAbove_image
    (hf := continuous_norm.comp_continuousOn <|
      (Function.continuousOn_resToImagAxis_Ioi_of (F := ψS) continuous_ψS).mono fun _ ht =>
        lt_of_lt_of_le (by norm_num) ht.1)
  refine ⟨max C 1, fun t ht => ?_⟩
  by_cases htB : t ≤ max A 1
  · exact (hC (Set.mem_image_of_mem _ ⟨ht, htB⟩)).trans (le_max_left _ _)
  · exact (hA t (le_trans (le_max_left _ _) (le_of_not_ge htB))).le.trans (le_max_right _ _)

end MathlibExt.Geometry.SpherePacking.MagicFunction.b.PsiBounds

namespace MathlibExt.Geometry.SpherePacking.MagicFunction

open scoped Interval

open Complex Real Set
open MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations UpperHalfPlane

/-- Let $k \in \mathbb{N}$, $\psi_S : \mathbb{H} \to \mathbb{C}$,
$\psi_T' : \mathbb{C} \to \mathbb{C}$ and $z : \mathbb{R} \to \mathbb{C}$ be arbitrary (here `ψS`
and `ψT'` are arguments, not the functions of those names). If $t \mapsto \psi_S(it)$ is continuous
on $[1, \infty)$ and $\psi_T'(z(t)) = \psi_S(i/t)\,(it)^k$ for all $t \in (0, 1]$, then
$t \mapsto \psi_T'(z(t))$ is continuous on $(0, 1]$. -/
public lemma continuousOn_ψT'_Ioc_of (k : ℕ) (ψS : ℍ → ℂ) (ψT' : ℂ → ℂ) (z : ℝ → ℂ)
    (hψS : ContinuousOn ψS.resToImagAxis (Ici (1 : ℝ)))
    (hEq : ∀ t : ℝ, t ∈ Ioc (0 : ℝ) 1 →
      ψT' (z t) = ψS.resToImagAxis (1 / t) * ((Complex.I : ℂ) * (t : ℂ)) ^ k) :
    ContinuousOn (fun t : ℝ => ψT' (z t)) (Ioc (0 : ℝ) 1) := by
  have hcont_one_div : ContinuousOn (fun t : ℝ => (1 / t : ℝ)) (Ioc (0 : ℝ) 1) := fun t ht =>
    (continuousAt_const.div continuousAt_id (ne_of_gt ht.1)).continuousWithinAt
  exact ((hψS.comp hcont_one_div (fun t ht => one_le_one_div ht.1 ht.2)).mul
    (by fun_prop : Continuous fun t : ℝ => ((Complex.I : ℂ) * (t : ℂ)) ^ k).continuousOn).congr hEq

/-- Let $k \in \mathbb{N}$, $\psi_S : \mathbb{H} \to \mathbb{C}$ and
$\psi_T' : \mathbb{C} \to \mathbb{C}$ be arbitrary (here `ψS` and `ψT'` are arguments, not the
functions of those names). If $t \mapsto \psi_S(it)$ is continuous on $[1, \infty)$ and
$\psi_T'(z_1'(t)) = \psi_S(i/t)\,(it)^k$ for all $t \in (0, 1]$, where $z_1'(t) = -1 + it$, then
$t \mapsto \psi_T'(z_1'(t))$ is continuous on $(0, 1)$. -/
public lemma continuousOn_ψT'_z₁'_of (k : ℕ) (ψS : ℍ → ℂ) (ψT' : ℂ → ℂ)
    (hψS : ContinuousOn ψS.resToImagAxis (Ici (1 : ℝ)))
    (hEq : ∀ t : ℝ, t ∈ Ioc (0 : ℝ) 1 →
      ψT' (z₁' t) = ψS.resToImagAxis (1 / t) * ((Complex.I : ℂ) * (t : ℂ)) ^ k) :
    ContinuousOn (fun t : ℝ => ψT' (z₁' t)) (Ioo (0 : ℝ) 1) :=
  (continuousOn_ψT'_Ioc_of (k := k) (ψS := ψS) (ψT' := ψT') (z := z₁') hψS hEq).mono
    fun _ ht => ⟨ht.1, le_of_lt ht.2⟩

/-- Let $k \in \mathbb{N}$, $\psi_S : \mathbb{H} \to \mathbb{C}$ and
$\psi_T' : \mathbb{C} \to \mathbb{C}$ be arbitrary (here `ψS` and `ψT'` are arguments, not the
functions of those names). If $\lvert \psi_S(it)\rvert \le M$ for some $M$ and all $t \ge 1$, and
$\psi_T'(z_1'(t)) = \psi_S(i/t)\,(it)^k$ for all $t \in (0, 1]$, where $z_1'(t) = -1 + it$, then
there is $M'$ with $\lvert \psi_T'(z_1'(t))\rvert \le M'$ for all $t \in (0, 1)$. -/
public lemma exists_bound_norm_ψT'_z₁'_of (k : ℕ) (ψS : ℍ → ℂ) (ψT' : ℂ → ℂ)
    (hBound : ∃ M : ℝ, ∀ t : ℝ, 1 ≤ t → ‖ψS.resToImagAxis t‖ ≤ M)
    (hEq : ∀ t : ℝ, t ∈ Ioc (0 : ℝ) 1 →
      ψT' (z₁' t) = ψS.resToImagAxis (1 / t) * ((Complex.I : ℂ) * (t : ℂ)) ^ k) :
    ∃ M : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1, ‖ψT' (z₁' t)‖ ≤ M := by
  obtain ⟨M, hM⟩ := hBound
  refine ⟨M, fun t ht => ?_⟩
  have hψS : ‖ψS.resToImagAxis (1 / t)‖ ≤ M := hM (1 / t) (one_le_one_div ht.1 ht.2.le)
  calc
    ‖ψT' (z₁' t)‖ = ‖ψS.resToImagAxis (1 / t)‖ * ‖((Complex.I : ℂ) * (t : ℂ)) ^ k‖ := by
      simp [hEq t ⟨ht.1, ht.2.le⟩]
    _ = ‖ψS.resToImagAxis (1 / t)‖ * t ^ k := by
      simp [norm_pow, Complex.norm_real, abs_of_nonneg ht.1.le]
    _ ≤ M * t ^ k := mul_le_mul_of_nonneg_right hψS (pow_nonneg ht.1.le k)
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left
        (by simpa using pow_le_one₀ (n := k) ht.1.le ht.2.le) ((norm_nonneg _).trans hψS)
    _ = M := mul_one M

/-- Let $k \in \mathbb{N}$, $\psi_S : \mathbb{H} \to \mathbb{C}$,
$\psi_Z : \mathbb{C} \to \mathbb{C}$ and $z : \mathbb{R} \to \mathbb{C}$ be arbitrary, with
$\psi_Z(z(s)) = \psi_S(i/s)\,(is)^k$ for all $s \in (0, 1]$. If $t \in (0, 1]$ and
$\lvert \psi_S(i/t)\rvert \le B$, then $\lvert \psi_Z(z(t))\rvert \le B\,t^k$. -/
public lemma norm_modular_rewrite_Ioc_bound (k : ℕ) (ψS : ℍ → ℂ) (ψZ : ℂ → ℂ) (z : ℝ → ℂ)
    (hEq : ∀ t : ℝ, t ∈ Ioc (0 : ℝ) 1 →
      ψZ (z t) = ψS.resToImagAxis (1 / t) * ((Complex.I : ℂ) * (t : ℂ)) ^ k)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) {B : ℝ} (hB : ‖ψS.resToImagAxis (1 / t)‖ ≤ B) :
    ‖ψZ (z t)‖ ≤ B * t ^ k := by
  calc
    ‖ψZ (z t)‖ = ‖ψS.resToImagAxis (1 / t)‖ * ‖((Complex.I : ℂ) * (t : ℂ)) ^ k‖ := by
      simp [hEq t ht]
    _ = ‖ψS.resToImagAxis (1 / t)‖ * t ^ k := by
      simp [norm_pow, Complex.norm_real, abs_of_nonneg ht.1.le]
    _ ≤ B * t ^ k := mul_le_mul_of_nonneg_right hB (pow_nonneg ht.1.le k)

/-- Let $k \in \mathbb{N}$, $C \in \mathbb{R}$, $\psi_S : \mathbb{H} \to \mathbb{C}$,
$\psi_Z : \mathbb{C} \to \mathbb{C}$ and $z : \mathbb{R} \to \mathbb{C}$ be arbitrary, with
$\lvert \psi_S(iy)\rvert \le C e^{-\pi y}$ for all $y \ge 1$ and
$\psi_Z(z(s)) = \psi_S(i/s)\,(is)^k$ for all $s \in (0, 1]$. Then
$\lvert \psi_Z(z(t))\rvert \le C e^{-\pi/t}\,t^k$ for every $t \in (0, 1]$. -/
public lemma norm_modular_rewrite_Ioc_exp_bound (k : ℕ) (Cψ : ℝ) (ψS : ℍ → ℂ) (ψZ : ℂ → ℂ)
    (z : ℝ → ℂ)
    (hCψ : ∀ y : ℝ, 1 ≤ y → ‖ψS.resToImagAxis y‖ ≤ Cψ * Real.exp (-Real.pi * y))
    (hEq : ∀ t : ℝ, t ∈ Ioc (0 : ℝ) 1 →
      ψZ (z t) = ψS.resToImagAxis (1 / t) * ((Complex.I : ℂ) * (t : ℂ)) ^ k)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ‖ψZ (z t)‖ ≤ Cψ * Real.exp (-Real.pi * (1 / t)) * t ^ k :=
  norm_modular_rewrite_Ioc_bound k ψS ψZ z hEq ht (hCψ (1 / t) (one_le_one_div ht.1 ht.2))

end MathlibExt.Geometry.SpherePacking.MagicFunction

namespace MathlibExt.Geometry.SpherePacking.MagicFunction.b.PsiBounds.PsiExpBounds

open scoped Topology UpperHalfPlane
open Complex Real Filter Topology UpperHalfPlane Set HurwitzKernelBounds

lemma norm_Θ₂_resToImagAxis_le (t : ℝ) (ht : 0 < t) :
    ‖Θ₂.resToImagAxis t‖ ≤
      (2 * rexp (-π * ((1 / 2 : ℝ) ^ 2) * t)) / (1 - rexp (-π * t)) := by
  set τ : ℍ := ⟨Complex.I * t, by simp [ht]⟩
  have hτ : (τ : ℂ) = (Complex.I : ℂ) * t := rfl
  have hΘ (n : ℤ) : ‖Θ₂_term n τ‖ = f_int 0 (1 / 2 : ℝ) t n := by
    have hnorm_pref : ‖cexp (π * (Complex.I : ℂ) * (τ : ℂ) / 4)‖ = rexp (-π * (t / 4)) := by
      simp [Complex.norm_exp, hτ, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    have hnorm_core :
        ‖jacobiTheta₂_term n ((τ : ℂ) / 2) (τ : ℂ)‖ =
          rexp (-(π * (n : ℝ) ^ 2 * t) - 2 * π * (n : ℝ) * (t / 2)) := by
      rw [show ‖jacobiTheta₂_term n ((τ : ℂ) / 2) (τ : ℂ)‖ =
        rexp (-π * (n : ℝ) ^ 2 * t - 2 * π * (n : ℝ) * (t / 2)) by
          simpa [hτ] using norm_jacobiTheta₂_term n ((τ : ℂ) / 2) (τ : ℂ)]
      ring_nf
    simp [HurwitzKernelBounds.f_int, pow_zero, one_mul,
      show ‖Θ₂_term n τ‖ = rexp (-π * (((n : ℝ) + (1 / 2)) ^ 2) * t) from
        calc ‖Θ₂_term n τ‖ =
                ‖cexp (π * (Complex.I : ℂ) * (τ : ℂ) / 4)‖ *
                  ‖jacobiTheta₂_term n ((τ : ℂ) / 2) (τ : ℂ)‖ := by
                  simp [Θ₂_term_as_jacobiTheta₂_term, hτ, mul_assoc]
          _ = rexp (-π * (((n : ℝ) + (1 / 2)) ^ 2) * t) := by
                  rw [hnorm_pref, hnorm_core, ← Real.exp_add]; congr 1; ring]
  have hsumm : Summable (fun n : ℤ => ‖Θ₂_term n τ‖) :=
    (summable_f_int 0 (1 / 2 : ℝ) ht).congr (fun n => by simpa using (hΘ n).symm)
  have hbd_nat' :
      F_nat 0 (1 / 2 : ℝ) t ≤ rexp (-π * ((1 / 2 : ℝ) ^ 2) * t) / (1 - rexp (-π * t)) := by
    have hnonneg' : 0 ≤ F_nat 0 (2⁻¹ : ℝ) t :=
      tsum_nonneg (fun n : ℕ => by simp only [HurwitzKernelBounds.f_nat, pow_zero]; positivity)
    simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg'] using
      (F_nat_zero_le (a := (1 / 2 : ℝ)) (ha := by norm_num) ht)
  calc ‖Θ₂.resToImagAxis t‖
      ≤ ∑' n : ℤ, ‖Θ₂_term n τ‖ := by
        simpa [Function.resToImagAxis, Θ₂, τ, ht] using (norm_tsum_le_tsum_norm hsumm)
    _ = F_int 0 ((1 / 2 : ℝ) : UnitAddCircle) t := by
        simpa [HurwitzKernelBounds.F_int] using tsum_congr fun n => by simpa using hΘ n
    _ = F_nat 0 (1 / 2 : ℝ) t + F_nat 0 (1 / 2 : ℝ) t := by
        simpa [show (1 : ℝ) - (2⁻¹ : ℝ) = (2⁻¹ : ℝ) by norm_num] using
          F_int_eq_of_mem_Icc 0 (a := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩ ht
    _ ≤ _ := by rw [show (2 * rexp (-π * ((1 / 2 : ℝ) ^ 2) * t)) / (1 - rexp (-π * t)) =
                    rexp (-π * ((1 / 2 : ℝ) ^ 2) * t) / (1 - rexp (-π * t)) +
                    rexp (-π * ((1 / 2 : ℝ) ^ 2) * t) / (1 - rexp (-π * t)) from by ring]; gcongr

/-- Exponential decay bound for `H₂` on the positive imaginary axis. -/
private lemma exists_bound_norm_H₂_resToImagAxis_exp_Ici_one :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → ‖H₂.resToImagAxis t‖ ≤ C * rexp (-π * t) := by
  let Cθ : ℝ := (2 : ℝ) / (1 - rexp (-π))
  refine ⟨Cθ ^ 4, fun t ht => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hΘ2 : ‖Θ₂.resToImagAxis t‖ ≤ Cθ * rexp (-π * (t / 4)) := calc
    ‖Θ₂.resToImagAxis t‖ ≤
        (2 * rexp (-π * ((1 / 2 : ℝ) ^ 2) * t)) / (1 - rexp (-π * t)) :=
          norm_Θ₂_resToImagAxis_le t ht0
    _ = (2 * rexp (-π * (t / 4))) / (1 - rexp (-π * t)) := by
          rw [show -π * ((1 / 2 : ℝ) ^ 2) * t = -π * (t / 4) by ring]
    _ ≤ (2 * rexp (-π * (t / 4))) / (1 - rexp (-π : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity)
            (sub_pos.2 (Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])))
            (sub_le_sub_left (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, ht])) 1)
    _ = Cθ * rexp (-π * (t / 4)) := by
          simp [Cθ, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  calc
    ‖H₂.resToImagAxis t‖ = ‖Θ₂.resToImagAxis t‖ ^ 4 := by
      simp [H₂, Function.resToImagAxis, ht0, norm_pow]
    _ ≤ (Cθ * rexp (-π * (t / 4))) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hΘ2 4
    _ = (Cθ ^ 4) * rexp (-π * t) := by
      rw [mul_pow, ← Real.exp_nat_mul, show (4 : ℕ) * (-π * (t / 4)) = -π * t by push_cast; ring]

/-- On `[1, ∞)` there exist positive lower bounds for `‖H₃.resToImagAxis‖` and
`‖H₄.resToImagAxis‖`, and an upper bound for `‖H₄.resToImagAxis‖`. The lower
bounds come from compactness on `[1, T]` and proximity to `1` for large `t`. -/
private lemma exists_H3_H4_bounds_Ici_one :
    ∃ c3 c4 M4 : ℝ, 0 < c3 ∧ 0 < c4 ∧ 2 ≤ M4 ∧
      (∀ t : ℝ, 1 ≤ t → c3 ≤ ‖H₃.resToImagAxis t‖) ∧
      (∀ t : ℝ, 1 ≤ t → c4 ≤ ‖H₄.resToImagAxis t‖) ∧
      (∀ t : ℝ, 1 ≤ t → ‖H₄.resToImagAxis t‖ ≤ M4) := by
  have hEv (H : ℍ → ℂ) (hH : Tendsto (fun z : ℍ => H z) atImInfty (𝓝 (1 : ℂ))) :
      ∀ᶠ t in atTop, ‖H.resToImagAxis t - (1 : ℂ)‖ ≤ (1 / 2 : ℝ) :=
    (tendsto_sub_nhds_zero_iff.mpr (by simpa using
        (Function.tendsto_resToImagAxis_atImInfty (F := H) (l := (1 : ℂ)) hH))).norm.eventually
      (Iic_mem_nhds (by norm_num))
  obtain ⟨T0, hT0⟩ :=
    eventually_atTop.1 ((hEv H₃ H₃_tendsto_atImInfty).and (hEv H₄ H₄_tendsto_atImInfty))
  let T : ℝ := max T0 1
  have hH_ne (H : ℍ → ℂ) (hne : ∀ z : ℍ, H z ≠ 0) :
      ∀ t : ℝ, 1 ≤ t → H.resToImagAxis t ≠ (0 : ℂ) := fun t ht ↦ by
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
    simpa [Function.resToImagAxis, ht0] using hne ⟨Complex.I * t, by simp [ht0]⟩
  let φ : Icc 1 T → ℍ := fun t ↦ ⟨(Complex.I : ℂ) * (t : ℝ), by
    have : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by norm_num) t.2.1; simp [this]⟩
  have hcont_norm_resToImagAxis (H : ℍ → ℂ) (hH : Continuous H) :
      ContinuousOn (fun t : ℝ => ‖H.resToImagAxis t‖) (Icc 1 T) :=
    (continuousOn_iff_continuous_domRestrict).2 <| by
      have hφ : ((Icc 1 T).domRestrict fun t : ℝ ↦ ‖H.resToImagAxis t‖) =
          fun t : Icc 1 T ↦ ‖H (φ t)‖ := funext fun t ↦ by
        have ht0 : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by norm_num) t.2.1
        simp [Set.domRestrict, Function.resToImagAxis, ht0, φ]
      rw [hφ]
      exact (hH.comp (by fun_prop : Continuous φ)).norm
  have hcontH4 : ContinuousOn (fun t : ℝ => ‖H₄.resToImagAxis t‖) (Icc 1 T) :=
    hcont_norm_resToImagAxis H₄ mdifferentiable_H₄.continuous
  obtain ⟨m3, hm3, hm3le⟩ := isCompact_Icc.exists_forall_le'
    (f := fun t ↦ ‖H₃.resToImagAxis t‖)
    (hf := by simpa [] using
      hcont_norm_resToImagAxis H₃ mdifferentiable_H₃.continuous)
    (hf' := fun t ht => norm_pos_iff.2 (hH_ne H₃ H₃_ne_zero t ht.1))
  obtain ⟨m4, hm4, hm4le⟩ := isCompact_Icc.exists_forall_le'
    (f := fun t ↦ ‖H₄.resToImagAxis t‖)
    (hf := by simpa [] using hcontH4)
    (hf' := fun t ht => norm_pos_iff.2 (hH_ne H₄ H₄_ne_zero t ht.1))
  obtain ⟨M4Icc, hM4Icc⟩ := isCompact_Icc.bddAbove_image
    (f := fun t : ℝ => ‖H₄.resToImagAxis t‖) (hf := by simpa [] using hcontH4)
  have half_le_norm {x : ℂ} (h : ‖x - (1 : ℂ)‖ ≤ (1 / 2 : ℝ)) : (1 / 2 : ℝ) ≤ ‖x‖ := by
    have := (sub_le_iff_le_add).2 (norm_le_norm_add_norm_sub' (1 : ℂ) x)
    simp [norm_sub_rev] at this; linarith
  refine ⟨min m3 (1 / 2 : ℝ), min m4 (1 / 2 : ℝ), max M4Icc 2,
    lt_min hm3 (by norm_num), lt_min hm4 (by norm_num), le_max_right _ _, ?_, ?_, ?_⟩
  · intro t ht
    by_cases htT : t ≤ T
    · exact inf_le_of_left_le (hm3le t ⟨ht, htT⟩)
    · exact inf_le_of_right_le
        (half_le_norm (hT0 t ((le_max_left _ _).trans (le_of_not_ge htT))).1)
  · intro t ht
    by_cases htT : t ≤ T
    · exact inf_le_of_left_le (hm4le t ⟨ht, htT⟩)
    · exact inf_le_of_right_le
        (half_le_norm (hT0 t ((le_max_left _ _).trans (le_of_not_ge htT))).2)
  · intro t ht
    by_cases htT : t ≤ T
    · exact (hM4Icc (Set.mem_image_of_mem _ ⟨ht, htT⟩)).trans (le_max_left _ _)
    · have hx : ‖H₄.resToImagAxis t‖ ≤ ‖H₄.resToImagAxis t - (1 : ℂ)‖ + 1 := by
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc, norm_one] using
          norm_add_le (H₄.resToImagAxis t - (1 : ℂ)) (1 : ℂ)
      have h32 : ‖H₄.resToImagAxis t‖ ≤ (3 / 2 : ℝ) := by
        linarith [(hT0 t ((le_max_left _ _).trans (le_of_not_ge htT))).2]
      exact h32.trans ((by norm_num : (3 / 2 : ℝ) ≤ 2).trans (le_max_right _ _))

/-- Generic polynomial bound: `‖2a² + 5ab + 5b²‖ ≤ 2A² + 5AB + 5B²`. -/
private lemma norm_quadratic_bound {a b : ℂ} {A B : ℝ} (hA : ‖a‖ ≤ A) (hB : ‖b‖ ≤ B) :
    ‖(2 : ℂ) * a ^ 2 + (5 : ℂ) * a * b + (5 : ℂ) * b ^ 2‖ ≤ 2 * A ^ 2 + 5 * A * B + 5 * B ^ 2 := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hA
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have h1 : ‖(2 : ℂ) * a ^ 2‖ ≤ 2 * A ^ 2 := by
    simpa [norm_mul, norm_pow] using mul_le_mul_of_nonneg_left
      (by simpa [norm_pow] using pow_le_pow_left₀ (norm_nonneg _) hA 2) (norm_nonneg (2 : ℂ))
  have h2 : ‖(5 : ℂ) * a * b‖ ≤ 5 * A * B := by
    simpa [norm_mul, mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left
      (mul_le_mul hA hB (norm_nonneg _) hA0) (norm_nonneg (5 : ℂ))
  have h3 : ‖(5 : ℂ) * b ^ 2‖ ≤ 5 * B ^ 2 := by
    simpa [norm_mul, norm_pow] using mul_le_mul_of_nonneg_left
      (by simpa [norm_pow] using pow_le_pow_left₀ (norm_nonneg _) hB 2) (norm_nonneg (5 : ℂ))
  exact norm_add_le_of_le ((norm_add_le _ _).trans (by linarith [h1, h2])) h3

/-- Bound for the inverse `‖(a² * b²)⁻¹‖` from positive lower bounds on `‖a‖, ‖b‖`. -/
private lemma norm_inv_sq_mul_sq_le {a b : ℂ} {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (ha : c ≤ ‖a‖) (hb : d ≤ ‖b‖) (hane : a ≠ 0) (hbne : b ≠ 0) :
    ‖(a ^ 2 * b ^ 2)⁻¹‖ ≤ (c ^ 2 * d ^ 2)⁻¹ := by
  have hpos : 0 < ‖a ^ 2 * b ^ 2‖ :=
    norm_pos_iff.2 (mul_ne_zero (pow_ne_zero 2 hane) (pow_ne_zero 2 hbne))
  have hden : c ^ 2 * d ^ 2 ≤ ‖a ^ 2 * b ^ 2‖ := by
    simpa [norm_mul, norm_pow] using mul_le_mul (pow_le_pow_left₀ hc.le ha 2)
      (pow_le_pow_left₀ hd.le hb 2) (by positivity) (by positivity)
  simpa [norm_inv] using (inv_le_inv₀ hpos (by positivity)).2 hden

/-- Pointwise norm bound assembly for `ψS` on the imaginary axis. -/
private lemma norm_ψS_bound_pointwise {t CH2' P c3 c4 : ℝ} (hP0 : 0 ≤ P)
    (z : ℍ) (hz : ψS.resToImagAxis t = ψS z)
    (h2 : ‖H₂ z‖ ≤ CH2' * rexp (-π * t))
    (hQ : ‖2 * (H₂ z) ^ 2 + 5 * (H₂ z) * (H₄ z) + 5 * (H₄ z) ^ 2‖ ≤ P)
    (hD : ‖((H₃ z) ^ 2 * (H₄ z) ^ 2)⁻¹‖ ≤ (c3 ^ 2 * c4 ^ 2)⁻¹) :
    ‖ψS.resToImagAxis t‖ ≤ ((128 : ℝ) * P * (c3 ^ 2 * c4 ^ 2)⁻¹ * CH2') * rexp (-π * t) := by
  have hC0 : 0 ≤ CH2' * rexp (-π * t) := (norm_nonneg _).trans h2
  calc
    ‖ψS.resToImagAxis t‖ = ‖(-128 : ℂ) *
        (H₂ z * (2 * (H₂ z) ^ 2 + 5 * (H₂ z) * (H₄ z) + 5 * (H₄ z) ^ 2)) *
          ((H₃ z) ^ 2 * (H₄ z) ^ 2)⁻¹‖ := by
      rw [hz, show ψS z = (-128 : ℂ) *
            (H₂ z * (2 * (H₂ z) ^ 2 + 5 * (H₂ z) * (H₄ z) + 5 * (H₄ z) ^ 2)) /
            ((H₃ z) ^ 2 * (H₄ z) ^ 2) by simpa using ψS_apply_eq_factor z]
      simp [div_eq_mul_inv, mul_assoc]
    _ ≤ (128 : ℝ) * (‖H₂ z‖ * ‖2 * (H₂ z) ^ 2 + 5 * (H₂ z) * (H₄ z) + 5 * (H₄ z) ^ 2‖) *
          ‖((H₃ z) ^ 2 * (H₄ z) ^ 2)⁻¹‖ := by simp [mul_assoc]
    _ ≤ (128 : ℝ) * ((CH2' * rexp (-π * t)) * P) * (c3 ^ 2 * c4 ^ 2)⁻¹ := by
      have h := mul_le_mul (mul_le_mul h2 hQ (norm_nonneg _) hC0) hD
        (norm_nonneg _) (mul_nonneg hC0 hP0)
      grind only
    _ = ((128 : ℝ) * P * (c3 ^ 2 * c4 ^ 2)⁻¹ * CH2') * rexp (-π * t) := by ring

/-- There is $C$ with $\lvert \psi_S(it)\rvert \le C e^{-\pi t}$ for all real $t \ge 1$. -/
public theorem exists_bound_norm_ψS_resToImagAxis_exp_Ici_one :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → ‖ψS.resToImagAxis t‖ ≤ C * rexp (-π * t) := by
  obtain ⟨CH2, hH2⟩ := exists_bound_norm_H₂_resToImagAxis_exp_Ici_one
  let CH2' : ℝ := max CH2 0
  have hCH2' : 0 ≤ CH2' := le_max_right _ _
  have hH2' : ∀ t : ℝ, 1 ≤ t → ‖H₂.resToImagAxis t‖ ≤ CH2' * rexp (-π * t) := fun t ht =>
    le_mul_of_le_mul_of_nonneg_right (hH2 t ht) (le_max_left _ _) (by positivity)
  obtain ⟨c3, c4, M4, hc3, hc4, _hM4ge, hH3_lower, hH4_lower, hH4_upper⟩ :=
    exists_H3_H4_bounds_Ici_one
  let P : ℝ := 2 * (CH2' ^ 2) + 5 * CH2' * M4 + 5 * (M4 ^ 2)
  refine ⟨(128 : ℝ) * P * ((c3 ^ 2 * c4 ^ 2)⁻¹) * CH2', fun t ht => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  set z : ℍ := ⟨Complex.I * t, by simp [ht0]⟩ with hzdef
  have hHz (H : ℍ → ℂ) : H.resToImagAxis t = H z := by simp [Function.resToImagAxis, ht0, z]
  have hH2z : ‖H₂ z‖ ≤ CH2' * rexp (-π * t) := by
    simpa [hHz H₂] using hH2' t ht
  have hH2le : ‖H₂ z‖ ≤ CH2' := hH2z.trans <| by
    simpa using mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos, ht0.le])) hCH2'
  have hH4le : ‖H₄ z‖ ≤ M4 := by
    simpa [hHz H₄] using hH4_upper t ht
  have hpoly' := norm_quadratic_bound hH2le hH4le
  have hinv := norm_inv_sq_mul_sq_le hc3 hc4
    (by simpa [hHz H₃] using hH3_lower t ht)
    (by simpa [hHz H₄] using hH4_lower t ht)
    (H₃_ne_zero z) (H₄_ne_zero z)
  exact norm_ψS_bound_pointwise ((norm_nonneg _).trans hpoly') z (hHz ψS) hH2z hpoly' hinv

end MathlibExt.Geometry.SpherePacking.MagicFunction.b.PsiBounds.PsiExpBounds
