/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.PrefixRoosOriginal
public import MathlibExt.Algebra.Homology.NegativeCyclic.OriginalConnectingHomology
public import Mathlib.CategoryTheory.Adjunction.Limits
meta import Lean.Elab.Tactic.Omega

/-!
# The original B map into the literal negative-cyclic prefix tower

The actual B cochain of the original column sequence has source $K_p[2]$
and target $N_{p+1}[1]$. Its composites with every shifted original
prefix projection form a cone into the same shifted finite-prefix tower.

The target cone is limiting because the original completed product cone
is limiting and the native shift is an equivalence. The original B map
is therefore the actual map into that limiting point, without a supplied
limit comparison or preserved-image premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex

universe u v

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  (K : ℤ → CochainComplex C ℤ)
  (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1)) (p : ℤ)
  (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
  (hs : ∀ w : ℤ,
    (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)

local notation "Q" => (negativeColumnSequence K p ε hc hs).X₃
local notation "A" => weightedProductComplex K ε hc hs (p + 1)
local notation "T" => negativePrefixFunctor K ε (p + 1) hc hs
local notation "c" => negativePrefixCone K ε (p + 1) hc hs
local notation "lc" => negativePrefixConeIsLimit K ε (p + 1) hc hs
local notation "S₁" => CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)
local notation "B" => originalConnectingMorphism K p ε hc hs

/-- **Actual original shifted prefix tower for the B target.**

For original closed square-zero mixed cochains over an Abelian category
with countable products, let $P_N$ be the original prefixes of $N_{p+1}$.
The B-target tower is exactly $N\mapsto P_N[1]$, with shifted original restrictions.

Source: derived here. -/
def originalBTargetPrefixTower : ℕᵒᵖ ⥤ CochainComplex C ℤ :=
  T ⋙ S₁

/-- **Actual shifted original limiting prefix cone.**

For the original completed cone $(N_{p+1},p_N)$, native shift gives the
cone $(N_{p+1}[1],p_N[1])$ over the original B-target prefix tower.
Its point and legs are the same original complex and shifted prefix maps.

Source: derived here. -/
def originalBTargetPrefixCone : Cone (originalBTargetPrefixTower K ε p hc hs) :=
  S₁.mapCone c

/-- **Earned limiting property of the shifted original B-target cone.**

For the actual original prefix cone, the native shift equivalence
preserves its limit. Thus $(N_{p+1}[1],p_N[1])$ is limiting, without a
target-limit Iso or preservation outcome supplied as a hypothesis.

Source: derived here. -/
def originalBTargetPrefixConeIsLimit : IsLimit (originalBTargetPrefixCone K ε p hc hs) :=
  isLimitOfPreserves S₁ lc

/-- **Actual finite-prefix component of the original B cochain.**

For the actual original $B:K_p[2]\to N_{p+1}[1]$ and prefix
$p_N:N_{p+1}\to P_N$, the component is exactly
$B_N=p_N[1]B:K_p[2]\to P_N[1]$.

Source: derived here. -/
def originalBPrefixComponent (n : ℕ) : Q ⟶
    (originalBTargetPrefixTower K ε p hc hs).obj (op n) :=
  B ≫ S₁.map (c.π.app (op n))

/-- **Original B prefix components form an actual cone.**

For the original B cochain and shifted original prefix tower, the maps
$B_N=p_N[1]B$ form a cone with source point $K_p[2]$.
Every bonding equation is inherited from the actual original prefix cone.

Source: derived here. -/
def originalBPrefixCone : Cone (originalBTargetPrefixTower K ε p hc hs) :=
  Cone.mk Q
    { app := fun n => originalBPrefixComponent K ε p hc hs n.unop
      naturality := by
        intro i j f
        change 𝟙 Q ≫ (B ≫ S₁.map (c.π.app j)) =
          (B ≫ S₁.map (c.π.app i)) ≫ S₁.map (T.map f)
        simp only [Category.id_comp, Category.assoc, ← Functor.map_comp]
        rw [c.w f] }

/-- **Original prefix readout of the B cone.**

For the actual B cone with point $K_p[2]$, its leg at $N$ is exactly
$B_N=p_N[1]B$, with the original B cochain and original prefix projection.

Source: derived here. -/
@[simp]
theorem originalBPrefixCone_π (n : ℕ) :
    (originalBPrefixCone K ε p hc hs).π.app (op n) =
      originalBPrefixComponent K ε p hc hs n :=
  rfl

/-- **Actual original B map into the earned prefix limit point.**

For the original shifted limiting prefix cone, its unique lift of the
B-prefix cone is exactly $B:K_p[2]\to N_{p+1}[1]$.
The equality is determined by all original finite-prefix readouts.

Source: derived here. -/
theorem originalBPrefixCone_lift_eq :
    (originalBTargetPrefixConeIsLimit K ε p hc hs).lift
        (originalBPrefixCone K ε p hc hs) = B := by
  apply (originalBTargetPrefixConeIsLimit K ε p hc hs).hom_ext
  intro n
  rw [IsLimit.fac]
  rfl

/-- **Original successor-bonding equation for B-prefix components.**

For the actual B prefix maps $B_N$ and original restriction
$\rho_N:P_{N+1}\to P_N$, the equation is $\rho_N[1]B_{N+1}=B_N$.
No degree bound or acyclicity premise is needed.

Source: derived here. -/
@[reassoc]
theorem originalBPrefixComponent_bonding (n : ℕ) :
    originalBPrefixComponent K ε p hc hs (n + 1) ≫
      (originalBTargetPrefixTower K ε p hc hs).map (homOfLE (Nat.le_succ n)).op =
    originalBPrefixComponent K ε p hc hs n := by
  simpa only [originalBPrefixCone_π, Category.id_comp] using
    ((originalBPrefixCone K ε p hc hs).w (homOfLE (Nat.le_succ n)).op).symm

end CochainComplex.NegativeCyclic
