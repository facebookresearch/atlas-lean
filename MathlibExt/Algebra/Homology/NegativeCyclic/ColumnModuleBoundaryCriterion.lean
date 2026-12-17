/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.ColumnConnecting
public import MathlibExt.Algebra.Homology.CyclicModuleHomology
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Actual module-boundary criterion for the original connecting class

For original graded mixed cochains of modules, a quotient cycle lifts
through the actual graded head section. Its differential retracts to
the original tail cycle. The native connecting map sends the quotient
class to this same cycle class.

That class is zero precisely when this original tail cycle is the
boundary of an actual element in the preceding completed term. No
vanishing of the connecting map or negative-cyclic homology is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

universe u

namespace CochainComplex.NegativeCyclic

variable {k : Type u} [CommRing k]
  (K : ℤ → CochainComplex (ModuleCat.{u} k) ℤ) (p : ℤ)
  (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1))
  (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
  (hs : ∀ w : ℤ,
    (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)

local notation "S" => negativeColumnSequence K p ε hc hs
local notation "spl" n => negativeColumnSequence_degreeSplitting K p ε hc hs n
local notation "hS" => negativeColumnSequence_shortExact K p ε hc hs

/-- **Actual element tail lift of an original quotient cycle.**

For the original completed column sequence of modules over a commutative
ring $k$, let $s_n$ be its graded head section and $r_{n+1}$ its graded
tail retraction. The original element lift is
$\beta_x=r_{n+1}d^ns_nx\in N_{p+1}^{n+1}$ for $x\in(K_p[2])^n$.

Source: derived here. -/
def negativeColumnModuleTail (n : ℤ) (x : S.X₃.X n) : S.X₁.X (n + 1) :=
  (spl (n + 1)).r (S.X₂.d n (n + 1) ((spl n).s x))

/-- **Original column inclusion of the actual element tail lift.**

For the original module column sequence and a quotient cycle $x$,
the actual tail lift satisfies $u_p^{n+1}\beta_x=d^ns_nx$.
The equality uses the original product splitting and quotient cycle equation.

Source: derived here. -/
theorem negativeColumnModuleTail_inclusion (n : ℤ) (x : S.X₃.X n)
    (hx : S.X₃.d n (n + 1) x = 0) :
    S.f.f (n + 1) (negativeColumnModuleTail K p ε hc hs n x) =
      S.X₂.d n (n + 1) ((spl n).s x) := by
  have hhead : S.g.f n ((spl n).s x) = x := by
    have h := congrArg (fun f => f x) (spl n).s_g
    exact h
  have hzero : S.g.f (n + 1) (S.X₂.d n (n + 1) ((spl n).s x)) = 0 := by
    rw [← HomologicalComplex.Hom.comm_apply, hhead, hx]
  have h := congrArg (fun f => f (S.X₂.d n (n + 1) ((spl n).s x))) (spl (n + 1)).id
  change S.f.f (n + 1) ((spl (n + 1)).r
      (S.X₂.d n (n + 1) ((spl n).s x))) +
    (spl (n + 1)).s (S.g.f (n + 1) (S.X₂.d n (n + 1) ((spl n).s x))) = _ at h
  simpa only [negativeColumnModuleTail, hzero, map_zero, add_zero] using h

/-- **Actual cycle equation of the original element tail lift.**

For a quotient cycle $x$ in the original completed column sequence of
modules, the actual tail lift satisfies $d^{n+1}\beta_x=0$.
This follows from original column monicity and the original equation $d^2=0$.

Source: derived here. -/
theorem negativeColumnModuleTail_cycle (n : ℤ) (x : S.X₃.X n)
    (hx : S.X₃.d n (n + 1) x = 0) :
    S.X₁.d (n + 1) (n + 2) (negativeColumnModuleTail K p ε hc hs n x) = 0 := by
  letI := hS.mono_f
  apply (ModuleCat.mono_iff_injective (S.f.f (n + 2))).1 inferInstance
  rw [map_zero, ← HomologicalComplex.Hom.comm_apply,
    negativeColumnModuleTail_inclusion K p ε hc hs n x hx]
  have h := congrArg (fun f => f ((spl n).s x)) (S.X₂.d_comp_d n (n + 1) (n + 2))
  exact h

/-- **Original quotient cycle of a module element.**

For the original completed column sequence over $k$ and a quotient cycle
$x\in(K_p[2])^n$, the canonical cycle is $z_x\in Z^n(K_p[2])$
with original cochain image $x$.

Source: derived here. -/
def negativeColumnModuleQuotientCycle (n : ℤ) (x : S.X₃.X n)
    (hx : S.X₃.d n (n + 1) x = 0) : S.X₃.cycles n :=
  S.X₃.moduleCatCyclesMk x (n + 1)
    ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk n (n + 1) rfl)) hx

/-- **Original tail cycle of a module quotient cycle.**

For the original completed column sequence over $k$ and a quotient cycle
$x$, the actual tail cycle is $z_B(x)\in Z^{n+1}(N_{p+1})$
with original cochain image $\beta_x=r_{n+1}d^ns_nx$.

Source: derived here. -/
def negativeColumnModuleTailCycle (n : ℤ) (x : S.X₃.X n)
    (hx : S.X₃.d n (n + 1) x = 0) : S.X₁.cycles (n + 1) :=
  S.X₁.moduleCatCyclesMk (negativeColumnModuleTail K p ε hc hs n x) (n + 2)
    ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk (n + 1) (n + 2) (by omega)))
    (negativeColumnModuleTail_cycle K p ε hc hs n x hx)

/-- **Actual native connecting class of the original module quotient cycle.**

For the original completed column sequence over $k$ and a quotient cycle
$x$, the actual connecting map satisfies $\delta[z_x]=[z_B(x)]$,
with the original head section, differential and tail retraction.

Source: derived here. -/
theorem negativeColumnModuleConnecting_tailClass (n : ℤ) (x : S.X₃.X n)
    (hx : S.X₃.d n (n + 1) x = 0) :
    negativeColumnConnecting K p ε hc hs n (n + 1) rfl
        (S.X₃.homologyπ n (negativeColumnModuleQuotientCycle K p ε hc hs n x hx)) =
      S.X₁.homologyπ (n + 1) (negativeColumnModuleTailCycle K p ε hc hs n x hx) := by
  exact hS.moduleCat_δ_homologyπ n (n + 1) rfl
    (negativeColumnModuleQuotientCycle K p ε hc hs n x hx) ((spl n).s x)
    (by
      rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
      exact congrArg (fun f => f x) (spl n).s_g)
    (negativeColumnModuleTailCycle K p ε hc hs n x hx)
    (by
      rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
      exact negativeColumnModuleTail_inclusion K p ε hc hs n x hx)

/-- **Actual zero connecting-class criterion by original module boundaries.**

For the original completed column sequence over $k$ and a quotient cycle
$x$, the actual connecting class is zero precisely when its original tail
cycle is the boundary of an element $y\in N_{p+1}^{n}$:
$\delta[z_x]=0\iff\exists y,\ \widetilde d^{n,n+1}y=z_B(x)$.

Source: derived here. -/
theorem negativeColumnModuleConnecting_zero_iff_boundary (n : ℤ) (x : S.X₃.X n)
    (hx : S.X₃.d n (n + 1) x = 0) :
    negativeColumnConnecting K p ε hc hs n (n + 1) rfl
        (S.X₃.homologyπ n (negativeColumnModuleQuotientCycle K p ε hc hs n x hx)) = 0 ↔
      ∃ y : S.X₁.X n,
        S.X₁.toCycles n (n + 1) y = negativeColumnModuleTailCycle K p ε hc hs n x hx := by
  rw [negativeColumnModuleConnecting_tailClass]
  exact S.X₁.moduleCat_homologyπ_eq_zero_iff
    ((ComplexShape.up ℤ).prev_eq' (ComplexShape.up_mk n (n + 1) rfl))
    (negativeColumnModuleTailCycle K p ε hc hs n x hx)

end CochainComplex.NegativeCyclic
