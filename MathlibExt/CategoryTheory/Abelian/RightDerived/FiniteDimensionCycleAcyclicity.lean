/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.NativeExactRight

/-!
# Finite cohomological dimension and unbounded exact cycle systems

For an unbounded exact system $0\to Z^i\to K^i\to Z^{i+1}\to0$ with
$F$-acyclic middle objects, the actual native connecting segment makes
$R^mF(Z^{i+1})\to R^{m+1}F(Z^i)$ monic for $m>0$. Starting at the
global finite cohomological-dimension cutoff, descend to degree one. This proves
acyclicity of all cycle objects without a lower or upper bound on $i$.

Source: derived here from the actual right-derived exact segments.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- **A zero next derived cycle and an acyclic middle term force zero current derived cycle.**
Let $C,D$ be abelian with native injective resolutions in $C$,
$F:C\to D$ additive, and $S$ an actual short exact sequence. For $m\in\mathbb N$,
if $R^{m+1}F(S_2)=0$ and $R^{m+2}F(S_1)=0$, then
$R^{m+1}F(S_3)=0$. The actual connecting map is monic by its exact segment.

Source: derived here from the native right-derived exact sequence. -/
theorem rightDerived_cycle_isZero_of_next_isZero
    (S : ShortComplex C) (hS : S.ShortExact) (m : ℕ)
    (hMiddle : IsZero ((F.rightDerived (m + 1)).obj S.X₂))
    (hNext : IsZero ((F.rightDerived (m + 2)).obj S.X₁)) :
    IsZero ((F.rightDerived (m + 1)).obj S.X₃) := by
  obtain ⟨δ, w, hExact⟩ := F.nativeRightDerivedExactRight (m + 1) S hS
  have hZero : (F.rightDerived (m + 1)).map S.g = 0 := hMiddle.eq_zero_of_src _
  letI : Mono δ := (ShortComplex.exact_iff_mono
    (ShortComplex.mk _ _ w) hZero).1 hExact
  exact IsZero.of_mono δ hNext

/-- **Finite cohomological dimension descends across every unbounded exact cycle step.**
Let $C,D$ be abelian with native injective resolutions in $C$ and
$F:C\to D$ additive. Let $Z:\mathbb Z\to C$ and $S_i$ actual short exact
sequences with first object $Z_i$, third object $Z_{i+1}$, and $F$-acyclic
middle object. If $R^mF(X)=0$ for every object $X$ whenever $d<m$, then
$R^mF(Z_i)=0$ for all $i$ and all $m>0$.

Source: derived here by finite descending induction on the derived degree. -/
theorem rightDerived_cycles_isZero_of_finiteDimension
    (d : ℕ) (hDim : ∀ (X : C) (m : ℕ), d < m → IsZero ((F.rightDerived m).obj X))
    (Z : ℤ → C) (S : ℤ → ShortComplex C)
    (hS : ∀ i : ℤ, (S i).ShortExact)
    (hFirst : ∀ i : ℤ, (S i).X₁ = Z i)
    (hThird : ∀ i : ℤ, (S i).X₃ = Z (i + 1))
    (hMiddle : ∀ (i : ℤ) (m : ℕ), IsZero ((F.rightDerived (m + 1)).obj (S i).X₂)) :
    ∀ (i : ℤ) (m : ℕ), IsZero ((F.rightDerived (m + 1)).obj (Z i)) := by
  have hInd : ∀ k : ℕ, k ≤ d → ∀ i : ℤ,
      IsZero ((F.rightDerived (d + 1 - k)).obj (Z i)) := by
    intro k
    induction k with
    | zero =>
        intro hk i
        exact hDim (Z i) (d + 1) (by omega)
    | succ k ih =>
        intro hk i
        have hShift := F.rightDerived_cycle_isZero_of_next_isZero
          (S (i - 1)) (hS (i - 1)) (d - k - 1)
          (hMiddle (i - 1) (d - k - 1))
          (by
            rw [hFirst]
            have hDegree : d - k - 1 + 2 = d + 1 - k := by omega
            simpa only [hDegree] using ih (by omega) (i - 1))
        rw [hThird] at hShift
        have hDegree : d - k - 1 + 1 = d + 1 - (k + 1) := by omega
        have hIndex : (i - 1) + 1 = i := by omega
        simpa only [hDegree, hIndex] using hShift
  intro i m
  by_cases hm : d < m + 1
  · exact hDim (Z i) (m + 1) hm
  · have h := hInd (d - m) (by omega) i
    have hDegree : d + 1 - (d - m) = m + 1 := by omega
    simpa only [hDegree] using h

end CategoryTheory.Functor
