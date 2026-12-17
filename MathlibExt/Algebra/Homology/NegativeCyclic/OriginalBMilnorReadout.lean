/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.OriginalBPrefixMilnor
meta import Lean.Elab.Tactic.Omega

/-!
# Original B readout through every Milnor prefix projection

The native original-point Milnor right map of the shifted completed
negative-cyclic tower retains every original prefix projection. Applied
to the actual B cochain map, each coordinate is therefore exactly the
cohomology map of the same original finite B-prefix component.

This records the ordinary original cohomology map into the inverse-limit
term without identifying a limit of images or imposing vanishing of the
native Roos-derived term.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex

universe u v

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  [HasExactLimitsOfShape (Discrete ℕ) C]
  (K : ℤ → CochainComplex C ℤ)
  (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1)) (p : ℤ)
  (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
  (hs : ∀ w : ℤ,
    (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)

local notation "Q" => (negativeColumnSequence K p ε hc hs).X₃
local notation "B" => originalConnectingMorphism K p ε hc hs
local notation "T" => originalBTargetPrefixTower K ε p hc hs
local notation "c" => originalBTargetPrefixCone K ε p hc hs
local notation "lc" => originalBTargetPrefixConeIsLimit K ε p hc hs
local notation "s" => originalBPrefixShiftSection K ε p hc hs
local notation "sh" => originalBPrefixShiftSection_comp K ε p hc hs

local instance originalBReadoutHomologyLimit (U : ℕᵒᵖ ⥤ C) : HasLimit U :=
  hasLimit_of_sequential_product_and_kernel U

local instance originalBReadoutCochainLimit : HasLimit T :=
  HomologicalComplex.sequentialCochainHasLimit T

/-- **Actual original B map into the target Milnor inverse-limit term.**

For original mixed cochains over an Abelian category with exact countable
products, let $B:K_p[2]\to N_{p+1}[1]$ be the actual original cochain map
and $g_n$ its target Milnor right map. The actual inverse-limit map is
$G_B^n=g_nH^n(B)$ from $H^n(K_p[2])$ to $\lim_NH^n(P_N[1])$.

Source: derived here. -/
def originalBToMilnorLimit (n : ℤ) : Q.homology n ⟶
    limit (HomologicalComplex.sequentialCochainHomologyTower T n) :=
  HomologicalComplex.homologyMap B n ≫
    (HomologicalComplex.sequentialCochainMilnorOriginal T s sh c lc n).g

/-- **Actual finite-prefix readout of the original B/Milnor map.**

For the original map $G_B^n$ and original finite B component
$B_N=p_N[1]B$, every inverse-limit coordinate satisfies
$\operatorname{ev}_NG_B^n=H^n(B_N)$.
No homology-limit comparison isomorphism is supplied.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem originalBToMilnorLimit_π (n : ℤ) (N : ℕ) :
    originalBToMilnorLimit K ε p hc hs n ≫
      limit.π (HomologicalComplex.sequentialCochainHomologyTower T n) (op N) =
    HomologicalComplex.homologyMap (originalBPrefixComponent K ε p hc hs N) n := by
  rw [originalBToMilnorLimit, Category.assoc,
    HomologicalComplex.sequentialCochainMilnorOriginal_g_π,
    ← HomologicalComplex.homologyMap_comp]
  rfl

/-- **Actual B cohomology cone on the shifted original finite prefixes.**

For the original B-prefix components $B_N$, their cohomology maps
$H^n(B_N):H^n(K_p[2])\to H^n(P_N[1])$ form the original cone whose
unique inverse-limit lift is $G_B^n$.

Source: derived here. -/
def originalBHomologyPrefixCone (n : ℤ) :
    Cone (HomologicalComplex.sequentialCochainHomologyTower T n) :=
  (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).mapCone
    (originalBPrefixCone K ε p hc hs)

/-- **Original B/Milnor right map is the actual lift of its cohomology cone.**

For the same original B cochain and prefix maps,
$G_B^n=\lim\operatorname{lift}(H^n(B_N))$ follows from its exact
finite-prefix readouts, without a new limiting-point model.

Source: derived here. -/
theorem originalBToMilnorLimit_eq_lift (n : ℤ) :
    originalBToMilnorLimit K ε p hc hs n =
      limit.lift (HomologicalComplex.sequentialCochainHomologyTower T n)
        (originalBHomologyPrefixCone K ε p hc hs n) := by
  apply limit.hom_ext
  intro N
  rw [originalBToMilnorLimit_π, limit.lift_π]
  rfl

/-- **Original zero B class has zero finite-prefix inverse-limit image.**

For the actual original B/Milnor map and any $x:X\to H^n(K_p[2])$,
if the original completed B class $H^n(B)x$ is zero, then $G_B^nx=0$.
This is a conditional statement about that same class, not a vanishing premise.

Source: derived here. -/
theorem originalBToMilnorLimit_zero_of_Bzero (n : ℤ) {X : C} (x : X ⟶ Q.homology n)
    (hx : x ≫ HomologicalComplex.homologyMap B n = 0) :
    x ≫ originalBToMilnorLimit K ε p hc hs n = 0 := by
  rw [originalBToMilnorLimit, ← Category.assoc, hx, CategoryTheory.Limits.zero_comp]

/-- **Original B/Milnor zero image is equivalent to all original prefix readouts zero.**

For the original B/Milnor map and $x:X\to H^n(K_p[2])$,
$G_B^nx=0$ exactly when $H^n(B_N)x=0$ for every actual prefix $N$.
This uses only joint monicity of the native limit projections.

Source: derived here. -/
theorem originalBToMilnorLimit_zero_iff_prefix (n : ℤ) {X : C} (x : X ⟶ Q.homology n) :
    x ≫ originalBToMilnorLimit K ε p hc hs n = 0 ↔
      ∀ N : ℕ, x ≫ HomologicalComplex.homologyMap
        (originalBPrefixComponent K ε p hc hs N) n = 0 := by
  constructor
  · intro hx N
    have h := congrArg (fun f => f ≫
      limit.π (HomologicalComplex.sequentialCochainHomologyTower T n) (op N)) hx
    simpa only [Category.assoc, originalBToMilnorLimit_π, CategoryTheory.Limits.zero_comp]
      using h
  · intro hx
    apply limit.hom_ext
    rintro ⟨N⟩
    rw [Category.assoc, originalBToMilnorLimit_π, hx, CategoryTheory.Limits.zero_comp]

end CochainComplex.NegativeCyclic
