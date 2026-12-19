/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Filtration.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Order.WithBotTop
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.RingTheory.Length
meta import Lean.Elab.Tactic.Omega

/-!
# Lengths of finite module filtrations

An integer-indexed module filtration that is zero at stage `-1` and reaches the
underlying module at stage `n` decomposes its extended length into the lengths of
its consecutive-stage cokernels. Finiteness of all these actual graded objects
then gives the corresponding natural-number formula.

The coefficient ring and module carrier universes are independent. The ring need
not be commutative, and the extended-length identity imposes no finite-length
hypothesis on the stages or the underlying module.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

universe u v

namespace CategoryTheory.Filtration

variable {R : Type u} [Ring R] {H : ModuleCat.{v} R}

/-- The actual canonical map between consecutive integer filtration stages. -/
def moduleLengthStep (F : CategoryTheory.Filtration H EInt) (p : ℕ) :
    F.obj (@WithBotTop.coe ℤ ((p : ℤ) - 1)) ⟶ F.obj ((p : ℤ) : EInt) :=
  (F.toMonoOver.map
    (homOfLE (WithBotTop.coe_monotone (show (p : ℤ) - 1 ≤ p by omega)))).hom.left

/-- For a filtration of a module over a ring, the length at stage `p` is the sum of the
length at stage `p - 1` and the length of the cokernel of the actual stage inclusion.
The equality holds in extended natural numbers and requires no finiteness hypothesis. -/
theorem moduleLengthStep_length (F : CategoryTheory.Filtration H EInt)
    (p : ℕ) :
    Module.length R (F.obj ((p : ℤ) : EInt)) =
      Module.length R (F.obj (@WithBotTop.coe ℤ ((p : ℤ) - 1))) +
        Module.length R (cokernel (C := ModuleCat.{v} R) (moduleLengthStep F p)) := by
  have hm : Mono (moduleLengthStep F p) := by
    apply mono_of_mono_fac
      (MonoOver.w (F.toMonoOver.map
        (homOfLE (WithBotTop.coe_monotone (show (p : ℤ) - 1 ≤ p by omega)))))
  let C : ShortComplex (ModuleCat.{v} R) :=
    ShortComplex.cokernelSequence (moduleLengthStep F p)
  have : Mono C.f := hm
  have hC : C.ShortExact := { exact := ShortComplex.cokernelSequence_exact _ }
  exact Module.length_eq_add_of_exact C.f.hom C.g.hom hC.moduleCat_injective_f
    hC.moduleCat_surjective_g (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact C |>.mp
      hC.exact)

/-- Let a module filtration vanish at stage `-1` and have an invertible inclusion into
the underlying module at a natural stage `n`. Its underlying module length equals the
sum of the actual consecutive-stage cokernel lengths from stage `0` through stage `n`.
This identity also applies when one or more of these lengths are infinite. -/
theorem moduleLength_eq_sum_cokernels (F : CategoryTheory.Filtration H EInt) (n : ℕ)
    (hzero : IsZero (F.obj ((-1 : ℤ) : EInt)))
    (hexhaustive : IsIso (F.ι.app ((n : ℤ) : EInt))) :
    Module.length R H = ∑ p ∈ Finset.range (n + 1), Module.length R
      (cokernel (C := ModuleCat.{v} R) (moduleLengthStep F p)) := by
  have hStage (p : ℕ) : Module.length R (F.obj ((p : ℤ) : EInt)) =
      ∑ k ∈ Finset.range (p + 1), Module.length R
        (cokernel (C := ModuleCat.{v} R) (moduleLengthStep F k)) := by
    induction p with
    | zero =>
      have hz : Module.length R (F.obj ((-1 : ℤ) : EInt)) = 0 :=
        Module.length_eq_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp hzero)
      have hz' : Module.length R (F.obj (@WithBotTop.coe ℤ ((0 : ℤ) - 1))) = 0 := hz
      calc
        Module.length R (F.obj ((0 : ℤ) : EInt)) =
            Module.length R (F.obj (@WithBotTop.coe ℤ ((0 : ℤ) - 1))) +
              Module.length R (cokernel (C := ModuleCat.{v} R) (moduleLengthStep F 0)) :=
          moduleLengthStep_length F 0
        _ = Module.length R
            (cokernel (C := ModuleCat.{v} R) (moduleLengthStep F 0)) := by rw [hz', zero_add]
        _ = ∑ k ∈ Finset.range (0 + 1),
            Module.length R
              (cokernel (C := ModuleCat.{v} R) (moduleLengthStep F k)) := by simp
    | succ p ih =>
      have hp : @WithBotTop.coe ℤ (((p + 1 : ℕ) : ℤ) - 1) = ((p : ℤ) : EInt) := by
        congr 1
        omega
      have hprev := congrArg (fun i : EInt => Module.length R (F.obj i)) hp
      calc
        Module.length R (F.obj (((p + 1 : ℕ) : ℤ) : EInt)) =
            Module.length R (F.obj (@WithBotTop.coe ℤ (((p + 1 : ℕ) : ℤ) - 1))) +
              Module.length R
                (cokernel (C := ModuleCat.{v} R) (moduleLengthStep F (p + 1))) :=
          moduleLengthStep_length F (p + 1)
        _ = Module.length R (F.obj ((p : ℤ) : EInt)) +
            Module.length R
              (cokernel (C := ModuleCat.{v} R) (moduleLengthStep F (p + 1))) := by rw [hprev]
        _ = (∑ k ∈ Finset.range (p + 1), Module.length R
            (cokernel (C := ModuleCat.{v} R) (moduleLengthStep F k))) +
              Module.length R
                (cokernel (C := ModuleCat.{v} R) (moduleLengthStep F (p + 1))) := by rw [ih]
        _ = ∑ k ∈ Finset.range (p + 1 + 1), Module.length R
            (cokernel (C := ModuleCat.{v} R) (moduleLengthStep F k)) :=
          (Finset.sum_range_succ (fun k => Module.length R
            (cokernel (C := ModuleCat.{v} R) (moduleLengthStep F k))) (p + 1)).symm
  have : IsIso (F.ι.app ((n : ℤ) : EInt)) := hexhaustive
  have he : Module.length R (F.obj ((n : ℤ) : EInt)) = Module.length R H :=
    (asIso (F.ι.app ((n : ℤ) : EInt))).toLinearEquiv.length_eq
  exact he.symm.trans (hStage n)

/-- Under the zero and exhaustive endpoint hypotheses, a filtered module has finite
length if and only if every actual consecutive-stage cokernel through stage `n`
has finite length. -/
theorem moduleLength_ne_top_iff (F : CategoryTheory.Filtration H EInt) (n : ℕ)
    (hzero : IsZero (F.obj ((-1 : ℤ) : EInt)))
    (hexhaustive : IsIso (F.ι.app ((n : ℤ) : EInt))) :
    Module.length R H ≠ ⊤ ↔ ∀ p ∈ Finset.range (n + 1),
      Module.length R (cokernel (C := ModuleCat.{v} R) (moduleLengthStep F p)) ≠ ⊤ := by
  rw [moduleLength_eq_sum_cokernels F n hzero hexhaustive]
  exact ENat.sum_ne_top

/-- Finite lengths of the actual graded objects give the natural-number length
formula for a module filtration with zero stage `-1` and exhaustive stage `n`. -/
theorem moduleLength_toNat_eq_sum (F : CategoryTheory.Filtration H EInt) (n : ℕ)
    (hzero : IsZero (F.obj ((-1 : ℤ) : EInt)))
    (hexhaustive : IsIso (F.ι.app ((n : ℤ) : EInt)))
    (hfinite : ∀ p ∈ Finset.range (n + 1),
      Module.length R (cokernel (C := ModuleCat.{v} R) (moduleLengthStep F p)) ≠ ⊤) :
    (Module.length R H).toNat = ∑ p ∈ Finset.range (n + 1),
      (Module.length R (cokernel (C := ModuleCat.{v} R) (moduleLengthStep F p))).toNat := by
  rw [moduleLength_eq_sum_cokernels F n hzero hexhaustive]
  exact ENat.toNat_sum hfinite

end CategoryTheory.Filtration
