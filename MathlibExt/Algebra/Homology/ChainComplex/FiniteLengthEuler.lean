/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesImage
public import MathlibExt.RingTheory.Length.ExactEulerChain
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public meta import Lean.Elab.Tactic.Omega
public meta import Lean.Elab.Tactic.NormCast

/-!
# Finite-length Euler identities for module chain complexes

For finite-length terms in degrees zero through n, the alternating term length minus the
alternating homology length is (-1)^n times the length of the incoming boundary in degree n.
If the complex is zero from degree c onward, the boundary contribution vanishes and the two
sums through degree c-1 agree. The ring and module carrier universes are independent.

The proof uses the canonical cycles/image and boundaries/cycles/homology short exact rows,
native length additivity, and the existing finite-range telescoping law. No flatness,
projectivity, field structure or homology-length conclusion is assumed.
-/

public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace ChainComplex

/-- Over any ring, if the terms of a natural-index module chain complex through degree n
have finite length, its partial Euler difference is the signed incoming-boundary length.
The coefficient carriers may lie in a universe independent of the scalar ring. -/
theorem finiteLengthEuler_boundary {R : Type u} [Ring R]
    (K : ChainComplex (ModuleCat.{v} R) ℕ) (n : ℕ)
    (hterms : ∀ i : ℕ, i ≤ n → IsFiniteLength R (K.X i)) :
    (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (Module.length R (K.X i)).toNat) -
      (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i *
        (Module.length R (K.homology i)).toNat) =
      (-1 : ℤ) ^ n * (Module.length R (Abelian.image (C := ModuleCat.{v} R) (K.d (n + 1) n))).toNat
        := by
  let C := ModuleCat.{v} R
  let l : C → ℤ := fun X => (Module.length R X).toNat
  let a : ℕ → ℤ := fun i => l (K.X i) - l (K.homology i)
  let r : ℕ → ℤ := fun i => l (Abelian.image (C := ModuleCat.{v} R) (K.d (i + 1) i))
  have hlength (S : ShortComplex C) (hS : S.ShortExact) (hM : IsFiniteLength R S.X₂) :
      l S.X₂ = l S.X₁ + l S.X₃ := by
    have hf := (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
    have hg := (ModuleCat.epi_iff_surjective S.g).mp hS.epi_g
    have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
    have hl := Module.length_eq_add_of_exact S.f.hom S.g.hom hf hg he
    have h₁ : Module.length R S.X₁ ≠ ⊤ :=
      Module.length_ne_top_iff.mpr (hM.of_injective (f := S.f.hom) hf)
    have h₃ : Module.length R S.X₃ ≠ ⊤ :=
      Module.length_ne_top_iff.mpr (hM.of_surjective (f := S.g.hom) hg)
    have hnat : (Module.length R S.X₂).toNat =
        (Module.length R S.X₁).toNat + (Module.length R S.X₃).toNat :=
      (congrArg ENat.toNat hl).trans (ENat.toNat_add h₁ h₃)
    dsimp only [l]
    exact_mod_cast hnat
  have hcycles (i : ℕ) (hi : i ≤ n) : IsFiniteLength R (K.cycles i) :=
    (hterms i hi).of_injective (f := (K.iCycles i).hom)
      ((ModuleCat.mono_iff_injective (K.iCycles i)).mp inferInstance)
  have hincoming (i : ℕ) (hi : i ≤ n) :
      l (K.cycles i) = r i + l (K.homology i) := by
    have hs := K.boundariesCyclesHomologySequence_shortExact (i + 1) i
      ((ComplexShape.down ℕ).prev_eq' (by rfl))
    exact hlength (K.boundariesCyclesHomologySequence (i + 1) i) hs (hcycles i hi)
  have houtgoing (i : ℕ) (hi : i < n) :
      l (K.X (i + 1)) = l (K.cycles (i + 1)) + r i := by
    have hs := K.cyclesImageSequence_shortExact (i + 1) i (ChainComplex.next_nat_succ i)
    exact hlength (K.cyclesImageSequence (i + 1) i) hs
      (hterms (i + 1) (Nat.succ_le_of_lt hi))
  have h0 : a 0 = r 0 := by
    have hd : K.d 0 ((ComplexShape.down ℕ).next 0) = 0 :=
      K.shape _ _ (by simp [ComplexShape.down_Rel])
    let e := K.iCyclesIso 0 ((ComplexShape.down ℕ).next 0) rfl hd
    have hx : l (K.X 0) = l (K.cycles 0) :=
      congrArg (fun x : ENat => (x.toNat : ℤ)) e.toLinearEquiv.length_eq.symm
    have hc := hincoming 0 (Nat.zero_le n)
    dsimp only [a]
    omega
  have hstep : ∀ i < n, a (i + 1) = r i + r (i + 1) := by
    intro i hi
    have hx := houtgoing i hi
    have hc := hincoming (i + 1) (Nat.succ_le_of_lt hi)
    dsimp only [a]
    omega
  have ht := Module.alternating_sum_of_consecutive_ranges a r n h0 hstep
  have hsum :
      (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * l (K.X i)) -
        (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * l (K.homology i)) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * a i := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _hi
    exact (mul_sub _ _ _).symm
  exact hsum.trans ht

/-- For a module chain complex over any ring, a finite support cutoff c and finite-length
terms below c give equality of the alternating term and homology lengths. The cutoff may
be zero and need not be minimal. No homology finiteness or vanishing is supplied separately. -/
theorem finiteLengthEuler_eq_homology {R : Type u} [Ring R]
    (K : ChainComplex (ModuleCat.{v} R) ℕ) (c : ℕ)
    (hbound : ∀ i : ℕ, c ≤ i → IsZero (K.X i))
    (hterms : ∀ i : ℕ, i < c → IsFiniteLength R (K.X i)) :
    (∑ i ∈ Finset.range c, (-1 : ℤ) ^ i * (Module.length R (K.X i)).toNat) =
      ∑ i ∈ Finset.range c, (-1 : ℤ) ^ i * (Module.length R (K.homology i)).toNat := by
  cases c with
  | zero => simp
  | succ n =>
      have hs := finiteLengthEuler_boundary K n
        (fun i hi => hterms i (Nat.lt_succ_of_le hi))
      have hz : IsZero (K.X (n + 1)) := hbound (n + 1) (Nat.le_refl _)
      have : Subsingleton (K.X (n + 1)) := ModuleCat.isZero_iff_subsingleton.mp hz
      let f := Abelian.factorThruImage (K.d (n + 1) n)
      have hf : Function.Surjective f := (ModuleCat.epi_iff_surjective f).mp inferInstance
      have hB : Subsingleton (Abelian.image (C := ModuleCat.{v} R) (K.d (n + 1) n)) :=
        ⟨fun x y => by
          obtain ⟨a, rfl⟩ := hf x
          obtain ⟨b, rfl⟩ := hf y
          exact congrArg f (Subsingleton.elim a b)⟩
      have hl : Module.length R (Abelian.image (C := ModuleCat.{v} R) (K.d (n + 1) n)) = 0 :=
        Module.length_eq_zero_iff.mpr hB
      rw [hl] at hs
      simpa only [ENat.toNat_zero, Nat.cast_zero, mul_zero, sub_eq_zero] using hs

end ChainComplex
