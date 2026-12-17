/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityRestartProjection
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeZeroDifferentialInfinity

/-!
# Projection formulas for the native zero-tail infinity comparison

The computed restart, zero-differential and arithmetic comparisons
retain the original map from infinity cycles to the chosen finite page.
Their projection formula characterizes a reader out of the genuine
infinity quotient by its action on those original cycle representatives.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  (E : SpectralSequence C c r₀) (pq : κ) (N : ℕ)
  (hIn : ∀ (k : ℕ) (i : κ), ((E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).page
    ((r₀ + (N : ℤ)) + (k : ℤ)) (by omega)).d i pq = 0)
  (hOut : ∀ (k : ℕ) (j : κ), ((E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).page
    ((r₀ + (N : ℤ)) + (k : ℤ)) (by omega)).d pq j = 0)

local notation "R" => E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)
local notation "e" => nativeInfinityRestrictStartIso E pq N ≪≫
  (nativeInfinityIsoOfZeroDifferentials R pq hIn hOut ≪≫ nativeRestartPageXIso E pq N 0)

/-- **Original infinity-cycle projection formula.** Let \(C\) be abelian, locally small and
well-powered, with wide pullbacks and coproducts at its hom universe. Let \(E\) be an actual
native spectral sequence of any shapes \(c_r\) on an index type \(\kappa\), starting at
\(r_0\in\mathbb Z\). Fix \(\xi\in\kappa\), \(N\in\mathbb N\), and \(R=E|_{r_0+N}\). Assume
\(d_R^{r_0+N+k}(i,\xi)=0\) and \(d_R^{r_0+N+k}(\xi,j)=0\) for every \(k\in\mathbb N\) and
\(i,j\in\kappa\).

Let \(\pi_\infty:Z_\infty^\xi(E)\to E_\infty^\xi\) be the genuine native infinity quotient
projection, \(z_N:Z_\infty^\xi(E)\to\mathrm{St}_N^\xi(E)\) the original map to the native
finite-stage object, and \(p_N:\mathrm{St}_N^\xi(E)\to E_{r_0+N}^\xi\) its finite-page
projection. Let \(e_N:E_\infty^\xi\cong E_{r_0+N}^\xi\) be the computed restart, zero-tail and
arithmetic comparison.

\(\pi_\infty\gg e_N=z_N\gg p_N.\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem nativeRestartZeroTailInfinityComparison_projection :
    nativeInfinityPageProjection E pq ≫ e.hom =
      nativeInfinityCyclesToStage E pq N ≫ nativeFinitePageProjection E pq N := by
  simp only [Iso.trans_hom]
  calc
    _ = (nativeInfinityPageProjection E pq ≫ (nativeInfinityRestrictStartIso E pq N).hom) ≫
        (nativeInfinityIsoOfZeroDifferentials R pq hIn hOut).hom ≫
        (nativeRestartPageXIso E pq N 0).hom := by simp only [Category.assoc]
    _ = (nativeRestartInfinityCyclesMap E pq N ≫ nativeInfinityPageProjection R pq) ≫
        (nativeInfinityIsoOfZeroDifferentials R pq hIn hOut).hom ≫
        (nativeRestartPageXIso E pq N 0).hom := by
      rw [nativeInfinityRestrictStartIso_projection]
    _ = nativeRestartInfinityCyclesMap E pq N ≫
        (nativeInfinityPageProjection R pq ≫
          (nativeInfinityIsoOfZeroDifferentials R pq hIn hOut).hom) ≫
        (nativeRestartPageXIso E pq N 0).hom := by simp only [Category.assoc]
    _ = nativeRestartInfinityCyclesMap E pq N ≫ (nativeInfinityCycles R pq).arrow ≫
        (nativeRestartPageXIso E pq N 0).hom := by
      rw [nativeInfinityIsoOfZeroDifferentials_projection]
    _ = _ := nativeRestartInfinityCyclesMap_finiteProjection E pq N

/-- **Inverse infinity-cycle projection normalization.** Let \(C\) be abelian, locally small and
well-powered, with wide pullbacks and coproducts at its hom universe. Let \(E\) be an actual
native spectral sequence of any shapes \(c_r\) on an index type \(\kappa\), starting at
\(r_0\in\mathbb Z\). Fix \(\xi\in\kappa\), \(N\in\mathbb N\), and \(R=E|_{r_0+N}\). Assume
\(d_R^{r_0+N+k}(i,\xi)=0\) and \(d_R^{r_0+N+k}(\xi,j)=0\) for every \(k\in\mathbb N\) and
\(i,j\in\kappa\).

Let \(\pi_\infty:Z_\infty^\xi(E)\to E_\infty^\xi\) be the genuine native infinity quotient
projection, \(z_N:Z_\infty^\xi(E)\to\mathrm{St}_N^\xi(E)\) the original map to the native
finite-stage object, and \(p_N:\mathrm{St}_N^\xi(E)\to E_{r_0+N}^\xi\) its finite-page
projection. Let \(e_N:E_\infty^\xi\cong E_{r_0+N}^\xi\) be the computed restart, zero-tail and
arithmetic comparison.

\(z_N\gg p_N\gg e_N^{-1}=\pi_\infty.\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem nativeRestartZeroTailInfinityComparison_inverse_projection :
    nativeInfinityCyclesToStage E pq N ≫ nativeFinitePageProjection E pq N ≫ e.inv =
      nativeInfinityPageProjection E pq := by
  have h := nativeRestartZeroTailInfinityComparison_projection E pq N hIn hOut
  have ht := congrArg (fun f => f ≫ e.inv) h
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using ht.symm

/-- **Reader uniqueness from original infinity cycles.** Let \(C\) be abelian, locally small and
well-powered, with wide pullbacks and coproducts at its hom universe. Let \(E\) be an actual
native spectral sequence of any shapes \(c_r\) on an index type \(\kappa\), starting at
\(r_0\in\mathbb Z\). Fix \(\xi\in\kappa\), \(N\in\mathbb N\), and \(R=E|_{r_0+N}\). Assume
\(d_R^{r_0+N+k}(i,\xi)=0\) and \(d_R^{r_0+N+k}(\xi,j)=0\) for every \(k\in\mathbb N\) and
\(i,j\in\kappa\).

Let \(\pi_\infty:Z_\infty^\xi(E)\to E_\infty^\xi\) be the genuine native infinity quotient
projection, \(z_N:Z_\infty^\xi(E)\to\mathrm{St}_N^\xi(E)\) the original map to the native
finite-stage object, and \(p_N:\mathrm{St}_N^\xi(E)\to E_{r_0+N}^\xi\) its finite-page
projection. Let \(e_N:E_\infty^\xi\cong E_{r_0+N}^\xi\) be the computed restart, zero-tail and
arithmetic comparison. For an object \(T\in C\), take \(f:E_{r_0+N}^\xi\to T\) and
\(m:E_\infty^\xi\to T\) with the actual cycle-action equality \(\pi_\infty\gg m=z_N\gg p_N\gg
f\).

\(m=e_N\gg f:E_\infty^\xi\to T.\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
theorem nativeRestartZeroTailInfinityComparison_reader_unique
    {T : C} (f : (E.page (r₀ + (N : ℤ)) (by omega)).X pq ⟶ T)
    (m : nativeInfinityPage E pq ⟶ T)
    (hm : nativeInfinityPageProjection E pq ≫ m =
      nativeInfinityCyclesToStage E pq N ≫ nativeFinitePageProjection E pq N ≫ f) :
    m = e.hom ≫ f := by
  apply (cancel_epi (nativeInfinityPageProjection E pq)).mp
  have h := congrArg (fun k => k ≫ f)
    (nativeRestartZeroTailInfinityComparison_projection E pq N hIn hOut)
  calc
    _ = nativeInfinityCyclesToStage E pq N ≫ nativeFinitePageProjection E pq N ≫ f := hm
    _ = (nativeInfinityPageProjection E pq ≫ e.hom) ≫ f := by
      simpa only [Category.assoc] using h.symm
    _ = _ := by simp only [Category.assoc]

end CategoryTheory.SpectralSequence
