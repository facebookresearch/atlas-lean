/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.ColumnSplitExact
public import Mathlib.Algebra.Homology.HomologySequence

/-!
# The original completed-column connecting map

Let $C$ be Abelian with countable products. Original closed square-zero
mixed cochains give $N_p^i=\prod_{a\ge0}K_{p+a}^{i-2a}$. Their actual
column sequence is $S_p=(N_{p+1}\to N_p[2]\to K_p[2])$.

The connecting morphism is the native homology-sequence map for this
earned short exact sequence. An original cycle is lifted into column
zero, differentiated in the original completed complex, and retracted
into its tail. The resulting original cycle represents the connecting
class in every integer degree.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

universe u v

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  (K : ℤ → CochainComplex C ℤ) (p : ℤ)
  (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1))
  (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
  (hs : ∀ w : ℤ,
    (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)

local notation "S" => negativeColumnSequence K p ε hc hs
local notation "s" n => negativeColumnSequence_degreeSplitting K p ε hc hs n
local notation "hS" => negativeColumnSequence_shortExact K p ε hc hs

/-- **Actual completed-column connecting morphism.**

Let $C$ be Abelian with countable products and let closed square-zero
mixed cochains define $S_p=(N_{p+1}\to N_p[2]\to K_p[2])$.
For $n+1=m$, the actual native map is
$\delta_p^{n,m}:H^n(K_p[2])\to H^m(N_{p+1})$.

Source: derived here. -/
def negativeColumnConnecting (n m : ℤ) (hnm : n + 1 = m) :
    S.X₃.homology n ⟶ S.X₁.homology m :=
  hS.δ n m hnm

/-- **Column-map composition after the original connecting morphism.**

For the original short exact column sequence $S_p$ over an Abelian
category with countable products, and $n+1=m$,
$H^m(u_p)\delta_p^{n,m}=0$.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativeColumnConnecting_comp (n m : ℤ) (hnm : n + 1 = m) :
    negativeColumnConnecting K p ε hc hs n m hnm ≫
      HomologicalComplex.homologyMap S.f m = 0 :=
  hS.δ_comp n m hnm

/-- **Original projection followed by the column connecting morphism.**

For the original short exact sequence $S_p$ over an Abelian category
with countable products, and $n+1=m$,
$\delta_p^{n,m}H^n(\pi_p[2])=0$.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativeColumnProjection_comp_connecting (n m : ℤ) (hnm : n + 1 = m) :
    HomologicalComplex.homologyMap S.g n ≫
      negativeColumnConnecting K p ε hc hs n m hnm = 0 :=
  hS.comp_δ n m hnm

/-- **Exactness at the original connecting target.**

For $C$ Abelian with countable products and the original sequence
$S_p$, the row $H^n(K_p[2])\to H^m(N_{p+1})\to H^m(N_p[2])$
is exact when $n+1=m$.

Source: derived here. -/
theorem negativeColumn_homology_exact₁ (n m : ℤ) (hnm : n + 1 = m) :
    (ShortComplex.mk (negativeColumnConnecting K p ε hc hs n m hnm)
      (HomologicalComplex.homologyMap S.f m)
      (negativeColumnConnecting_comp K p ε hc hs n m hnm)).Exact :=
  hS.homology_exact₁ n m hnm

/-- **Exactness of the original homology row.**

For $C$ Abelian with countable products and the original sequence
$S_p$, the row $H^n(N_{p+1})\to H^n(N_p[2])\to H^n(K_p[2])$
is exact for every $n\in\mathbb Z$.

Source: derived here. -/
theorem negativeColumn_homology_exact₂ (n : ℤ) :
    (S.map (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n)).Exact :=
  hS.homology_exact₂ n

/-- **Exactness before the original connecting morphism.**

For $C$ Abelian with countable products and the original sequence
$S_p$, the row $H^n(N_p[2])\to H^n(K_p[2])\to H^m(N_{p+1})$
is exact when $n+1=m$.

Source: derived here. -/
theorem negativeColumn_homology_exact₃ (n m : ℤ) (hnm : n + 1 = m) :
    (ShortComplex.mk (HomologicalComplex.homologyMap S.g n)
      (negativeColumnConnecting K p ε hc hs n m hnm)
      (negativeColumnProjection_comp_connecting K p ε hc hs n m hnm)).Exact :=
  hS.homology_exact₃ n m hnm

/-- **Original graded head lift of a quotient cochain.**

For the original sequence $S_p$ over an Abelian category with countable
products and $x:A\to(K_p[2])^n$, the lift is
$\widehat x=s_nx:A\to(N_p[2])^n$, using the original column-zero
section $s_n$ of the degreewise product splitting.

Source: derived here. -/
def negativeColumnHeadLift (n : ℤ) {A : C} (x : A ⟶ S.X₃.X n) : A ⟶ S.X₂.X n :=
  x ≫ (s n).s

/-- **Original quotient readout of the head lift.**

For the original sequence $S_p$ and any $x:A\to(K_p[2])^n$,
the actual graded head lift satisfies $\pi_p[2]^n\widehat x=x$.
The assertion uses the original product section, not a cochain section.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativeColumnHeadLift_projection (n : ℤ) {A : C} (x : A ⟶ S.X₃.X n) :
    negativeColumnHeadLift K p ε hc hs n x ≫ S.g.f n = x := by
  dsimp only [negativeColumnHeadLift]
  rw [Category.assoc, (s n).s_g, Category.comp_id]

/-- **Original differentiated tail lift.**

For the original sequence $S_p$ and $x:A\to(K_p[2])^n$, let
$\widehat x$ be its original head lift and $r_{n+1}$ the original
tail retraction. The actual tail cochain is
$\beta(x)=r_{n+1}d^n\widehat x:A\to N_{p+1}^{n+1}$.

Source: derived here. -/
def negativeColumnBoundaryLift (n : ℤ) {A : C} (x : A ⟶ S.X₃.X n) :
    A ⟶ S.X₁.X (n + 1) :=
  negativeColumnHeadLift K p ε hc hs n x ≫ S.X₂.d n (n + 1) ≫ (s (n + 1)).r

/-- **Original tail inclusion of a differentiated quotient cycle.**

For the original sequence $S_p$, assume the cochain
$x:A\to(K_p[2])^n$ satisfies $d^nx=0$.
Then its actual tail lift satisfies $u_p^{n+1}\beta(x)=d^n\widehat x$,
as follows from the original head-and-tail splitting identity.

Source: derived here. -/
theorem negativeColumnBoundaryLift_inclusion (n : ℤ) {A : C} (x : A ⟶ S.X₃.X n)
    (hx : x ≫ S.X₃.d n (n + 1) = 0) :
    negativeColumnBoundaryLift K p ε hc hs n x ≫ S.f.f (n + 1) =
      negativeColumnHeadLift K p ε hc hs n x ≫ S.X₂.d n (n + 1) := by
  have hzero : negativeColumnHeadLift K p ε hc hs n x ≫
      S.X₂.d n (n + 1) ≫ S.g.f (n + 1) = 0 := by
    rw [← S.g.comm n (n + 1), ← Category.assoc,
      negativeColumnHeadLift_projection, hx]
  have hzero_s : negativeColumnHeadLift K p ε hc hs n x ≫
      S.X₂.d n (n + 1) ≫ S.g.f (n + 1) ≫ (s (n + 1)).s = 0 := by
    simpa only [Category.assoc, CategoryTheory.Limits.zero_comp] using
      congrArg (fun f => f ≫ (s (n + 1)).s) hzero
  have h := congrArg
    (fun f => negativeColumnHeadLift K p ε hc hs n x ≫ S.X₂.d n (n + 1) ≫ f)
    (s (n + 1)).id
  simpa only [negativeColumnBoundaryLift, Preadditive.comp_add, Category.assoc,
    hzero_s, CategoryTheory.Limits.zero_comp, add_zero, Category.comp_id] using h

/-- **Original cycle equation of the tail lift.**

For the original sequence $S_p$, if $x:A\to(K_p[2])^n$ is a cycle,
the actual lift satisfies $d^{n+1}\beta(x)=0$ in $N_{p+1}$.
This follows from the original column monomorphism and $d^2=0$.

Source: derived here. -/
theorem negativeColumnBoundaryLift_cycle (n : ℤ) {A : C} (x : A ⟶ S.X₃.X n)
    (hx : x ≫ S.X₃.d n (n + 1) = 0) :
    negativeColumnBoundaryLift K p ε hc hs n x ≫ S.X₁.d (n + 1) (n + 2) = 0 := by
  letI := hS.mono_f
  apply (cancel_mono (S.f.f (n + 2))).1
  rw [Category.assoc, ← S.f.comm (n + 1) (n + 2), ← Category.assoc,
    negativeColumnBoundaryLift_inclusion K p ε hc hs n x hx, Category.assoc,
    HomologicalComplex.d_comp_d, CategoryTheory.Limits.comp_zero,
    CategoryTheory.Limits.zero_comp]

/-- **Actual original-cycle formula for the connecting morphism.**

For $C$ Abelian with countable products and the original sequence $S_p$,
let $x:A\to(K_p[2])^n$ be a cycle, and let $\beta(x)$ be its original
head-lift differential followed by the original tail retraction.
The native connecting map satisfies $\delta_p^{n,n+1}[x]=[\beta(x)]$.

Source: derived here. -/
theorem negativeColumnConnecting_eq_lift (n : ℤ) {A : C} (x : A ⟶ S.X₃.X n)
    (hx : x ≫ S.X₃.d n (n + 1) = 0) :
    S.X₃.liftCycles x (n + 1)
        ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk n (n + 1) rfl)) hx ≫
      S.X₃.homologyπ n ≫
        negativeColumnConnecting K p ε hc hs n (n + 1) rfl =
      S.X₁.liftCycles (negativeColumnBoundaryLift K p ε hc hs n x) (n + 2)
        ((ComplexShape.up ℤ).next_eq'
          (ComplexShape.up_mk (n + 1) (n + 2) (by omega)))
        (negativeColumnBoundaryLift_cycle K p ε hc hs n x hx) ≫ S.X₁.homologyπ (n + 1) :=
  hS.δ_eq n (n + 1) rfl x hx
    (negativeColumnHeadLift K p ε hc hs n x)
    (negativeColumnHeadLift_projection K p ε hc hs n x)
    (negativeColumnBoundaryLift K p ε hc hs n x)
    (negativeColumnBoundaryLift_inclusion K p ε hc hs n x hx) (n + 2)
    ((ComplexShape.up ℤ).next_eq'
          (ComplexShape.up_mk (n + 1) (n + 2) (by omega)))

end CochainComplex.NegativeCyclic
