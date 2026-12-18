/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialActualPeriodTransport
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodTwoZeroModel
public import Mathlib.Data.ZMod.Basic

/-!
# Actual zero-divisor coefficient and period transport controls

Multiplication by two on the regular \(\mathbb Z/6\)-module is nonzero and
non-monic. It nevertheless supplies the actual endpoint intertwiner of a
finite-word tower, so the native finite kernel/limit naturality square holds.

The constant identity word has proved periods one and two. Their actual
finite-relation kernel isomorphism preserves the original pair inclusion,
with the homogeneous zero-limit hypothesis proved from the zero bond.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.PeriodicGeneral

namespace MathlibExtTest.FiniteWordCoefficientTransport

/-- **Actual zero-divisor coefficient module.**
The ring is \(R=\mathbb Z/6\). Use its actual regular module with the smallest carrier universe.

\[
A=\operatorname{ModuleCat.of}(R,R).
\]

Source: derived here. -/
abbrev sixModule : ModuleCat.{0} (ZMod 6) := ModuleCat.of (ZMod 6) (ZMod 6)

/-- **Actual noninvertible coefficient map.**
Let \(R=\mathbb Z/6\), let \(A=R\) be its regular module in the smallest carrier universe, and
let \(c:A\to A\) be multiplication by two.

\[
c(x)=2x,\qquad c:A\longrightarrow A.
\]

Source: derived here. -/
abbrev coefficient : sixModule ⟶ sixModule := (2 : ℕ) • 𝟙 sixModule

/-- **The coefficient map is nonzero.**
Let \(R=\mathbb Z/6\), let \(A=R\) be its regular module in the smallest carrier universe, and
let \(c:A\to A\) be multiplication by two.

\[
c\ne0,\qquad c(1)=2\ne0\text{ in }R.
\]

Source: derived here. -/
theorem coefficient_ne_zero : coefficient ≠ 0 := by
  intro h
  have hv := congrArg (fun f : sixModule ⟶ sixModule => f.hom (1 : ZMod 6)) h
  change (2 : ℕ) • (1 : ZMod 6) = 0 at hv
  rw [nsmul_eq_mul, mul_one] at hv
  exact (by decide : (2 : ZMod 6) ≠ 0) hv

/-- **The coefficient has a genuine nonzero kernel element.**
Let \(R=\mathbb Z/6\), let \(A=R\) be its regular module in the smallest carrier universe, and
let \(c:A\to A\) be multiplication by two.

\[
c(3)=0=c(0),\quad 3\ne0,\qquad\neg\operatorname{Mono}(c).
\]

Source: derived here. -/
theorem coefficient_not_mono : ¬ Mono coefficient := by
  intro hm
  have hinj := (ModuleCat.mono_iff_injective coefficient).mp hm
  have h : coefficient.hom (3 : ZMod 6) = coefficient.hom 0 := by
    change (2 : ℕ) • (3 : ZMod 6) = (2 : ℕ) • (0 : ZMod 6)
    decide
  have he : (3 : ZMod 6) = 0 := hinj h
  exact (by decide : (3 : ZMod 6) ≠ 0) he

/-- **Actual finite identity word.**
Let \(R=\mathbb Z/6\) and \(A=R\) be the actual regular module. The finite word has length one
and no extra endomorphism or vanishing premise.

\[
w:\mathrm{Fin}(1)\to\operatorname{End}_R(A),\qquad w_0=\mathrm{id}_A.
\]

Source: derived here. -/
def wordOne (_ : Fin 1) : sixModule ⟶ sixModule := 𝟙 sixModule

/-- **Native finite-model naturality with a non-monic coefficient.**
Let \(R=\mathbb Z/6\), let \(A=R\) be its regular module in the smallest carrier universe, and
let \(c:A\to A\) be multiplication by two. Use \(M=N=A\), \(t=0\), period one and
\(w_0=\mathrm{id}_A\). The actual homogeneous left limit is proved zero. The finite relation is
\(\rho(m,n)=m-n\); let \(H:\lim B\cong\ker\rho\) be its constructed native model.

\[
H\circ\lim P(c,c)=K(c,c)\circ H.
\]

Source: derived here. -/
theorem coefficient_native_model_square :
    limMap (finiteTowerMap (0 : sixModule ⟶ sixModule) 0 1 (by decide)
      wordOne wordOne coefficient coefficient (by simp) (by intro i; simp [wordOne])) ≫
      (finiteLimitNativeKernelIso sixModule sixModule 0 1 (by decide) wordOne
        (PeriodTwo.zeroLeftLimit_isZero sixModule)).hom =
    (finiteLimitNativeKernelIso sixModule sixModule 0 1 (by decide) wordOne
      (PeriodTwo.zeroLeftLimit_isZero sixModule)).hom ≫
        finiteKernelMap (0 : sixModule ⟶ sixModule) 0 1 (by decide)
          wordOne wordOne coefficient coefficient (by simp) (by intro i; simp [wordOne]) :=
  finiteLimitKernelIso_naturality 0 0 1 (by decide) wordOne wordOne
    coefficient coefficient (by simp) (by intro i; simp [wordOne])
    (PeriodTwo.zeroLeftLimit_isZero sixModule) (PeriodTwo.zeroLeftLimit_isZero sixModule)

/-- **Actual one-to-two period kernel transport.**
Let \(R=\mathbb Z/6\), \(A=R\), \(M=N=A\), \(t=0\), and the actual constant word
\(w_n=\mathrm{id}_A\). Its periods one and two are proved, and its actual homogeneous left limit
is zero. Here \(\rho_r(m,n)=m-n\) for both lengths.

\[
T_{1,2}:\ker\rho_1\cong\ker\rho_2.
\]

Source: derived here. -/
def oneToTwoPeriodIso :
    kernel (relation sixModule sixModule 0 (fun _ => 𝟙 sixModule) 1) ≅
      kernel (relation sixModule sixModule 0 (fun _ => 𝟙 sixModule) 2) :=
  periodKernelIso sixModule sixModule 0 (fun _ => 𝟙 sixModule) 1 2
    (by decide) (by decide) (by intro n; rfl) (by intro n; rfl)
      (PeriodTwo.zeroLeftLimit_isZero sixModule)

/-- **Period transport preserves the original native pair inclusion.**
Let \(R=\mathbb Z/6\), \(A=R\), \(t=0\), and \(w_n=\mathrm{id}_A\) on \(M=N=A\). Use its proved
periods one and two and zero actual left limit. Let \(T_{1,2}\) be the constructed kernel
isomorphism and \(\iota_r:\ker(m-n)\to A\times A\) the native inclusions.

\[
\iota_2\circ T_{1,2}.\mathrm{hom}=\iota_1.
\]

Source: derived here. -/
@[reassoc]
theorem oneToTwoPeriodIso_hom_ι :
    oneToTwoPeriodIso.hom ≫
      kernel.ι (relation sixModule sixModule 0 (fun _ => 𝟙 sixModule) 2) =
    kernel.ι (relation sixModule sixModule 0 (fun _ => 𝟙 sixModule) 1) :=
  periodKernelIso_hom_ι sixModule sixModule 0 (fun _ => 𝟙 sixModule) 1 2
    (by decide) (by decide) (by intro n; rfl) (by intro n; rfl)
      (PeriodTwo.zeroLeftLimit_isZero sixModule)

end MathlibExtTest.FiniteWordCoefficientTransport
