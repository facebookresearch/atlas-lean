/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.OriginalBPrefixCone
public import MathlibExt.Algebra.Homology.SequentialCochainMilnorModelNaturality
meta import Lean.Elab.Tactic.Omega

/-!
# Native Milnor naturality for the original B prefix cone

The actual B-prefix maps form a natural transformation from the constant
tower with point $K_p[2]$ to the original shifted negative-cyclic prefix
tower. Both original cone points are limiting: the constant point by
ordered-index compatibility, and the completed point by the earned
prefix cone and native shift preservation.

Native original-point Milnor naturality therefore gives the same B map
on middle cohomology and the original finite-prefix B maps on the inverse
limit term. The Roos-derived left term is retained.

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
local notation "d" => originalBTargetPrefixCone K ε p hc hs
local notation "ld" => originalBTargetPrefixConeIsLimit K ε p hc hs
local notation "S₁" => CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)

/-- **Actual constant source tower of the original B map.**

For the original B cochain $B:Q\to N_{p+1}[1]$ over an Abelian category
with exact countable products, its source tower is constant at the actual
quotient complex $Q=K_p[2]$, with identity bonding maps.

Source: derived here. -/
def originalBConstantTower : ℕᵒᵖ ⥤ CochainComplex C ℤ :=
  (Functor.const ℕᵒᵖ).obj Q

/-- **Actual constant source limiting cone.**

For the actual quotient $Q=K_p[2]$, the original constant source cone has
point $Q$ and every leg equal to $1_Q$. No comparison with a chosen limit
is a hypothesis.

Source: derived here. -/
def originalBConstantCone : Cone (originalBConstantTower K ε p hc hs) :=
  Cone.mk Q (𝟙 _)

/-- **Earned limiting property of the constant source cone.**

For the ordered index category $\mathbb N^{\mathrm{op}}$, every cone over
the constant quotient tower has equal legs. Its leg at zero is the unique
map to the original constant cone, so that cone is limiting.

Source: derived here. -/
def originalBConstantConeIsLimit : IsLimit (originalBConstantCone K ε p hc hs) where
  lift c := c.π.app (op 0)
  fac c n := by
    have h := c.w (homOfLE (Nat.zero_le n.unop)).op
    simpa only [originalBConstantCone, originalBConstantTower, Functor.const_obj_map,
      Category.comp_id, Category.id_comp] using h.symm
  uniq c m hm := by
    simpa only [originalBConstantCone, Category.comp_id] using hm (op 0)

/-- **Original B natural transformation from the constant source to prefixes.**

For the original shifted negative-cyclic prefix tower $T_N=P_N[1]$,
the actual natural transformation has component $B_N=p_N[1]B$ from the
constant source quotient $Q$ at every $N\ge0$.

Source: derived here. -/
def originalBPrefixTowerMap : originalBConstantTower K ε p hc hs ⟶ T :=
  (originalBPrefixCone K ε p hc hs).π

local instance originalBMilnorTowerHasLimit (U : ℕᵒᵖ ⥤ CochainComplex C ℤ) : HasLimit U :=
  HomologicalComplex.sequentialCochainHasLimit U

local instance originalBMilnorHomologyHasLimit (U : ℕᵒᵖ ⥤ C) : HasLimit U :=
  hasLimit_of_sequential_product_and_kernel U

/-- **Actual shifted graded sections of the original B-target prefix tower.**

For the original graded prefix sections $s_N^i:P_N^i\to P_{N+1}^i$,
the shifted B-target tower has sections $s_N^{i+1}$ in degree $i$.
They are the same original finite-prefix maps in the native shift.

Source: derived here. -/
def originalBPrefixShiftSection (N : ℕ) (i : ℤ) :
    (T.obj (op N)).X i ⟶ (T.obj (op (N + 1))).X i :=
  negativePrefixDegreeSection K ε (p + 1) hc hs N (i + 1)

/-- **Actual shifted-section identity for the B-target bonding maps.**

For the actual B-target prefix tower, the original shifted sections satisfy
$\rho_N[1]^is_N^{i+1}=1$ in every integer cochain degree. Surjectivity of
the difference is therefore earned from the original finite split maps.

Source: derived here. -/
theorem originalBPrefixShiftSection_comp (N : ℕ) (i : ℤ) :
    originalBPrefixShiftSection K ε p hc hs N i ≫
      (T.map (homOfLE (Nat.le_succ N)).op).f i = 𝟙 _ :=
  negativePrefixDegreeSection_comp K ε (p + 1) hc hs N (i + 1)

/-- **Actual middle map of native Milnor naturality equals the original B map.**

For the original constant quotient cone and shifted completed prefix cone,
the native map of their original limiting points induced by $B_N$ is
exactly $B:Q\to N_{p+1}[1]$, by its original prefix readouts.

Source: derived here. -/
theorem originalBMilnorOriginalLimitMap_eq :
    HomologicalComplex.sequentialCochainOriginalLimitMap
        (originalBPrefixTowerMap K ε p hc hs)
        (originalBConstantCone K ε p hc hs) d ld = B := by
  change ld.lift (originalBPrefixCone K ε p hc hs) = B
  exact originalBPrefixCone_lift_eq K ε p hc hs

/-- **Actual native Milnor square for original B and finite-prefix cohomology.**

For the original B map, let $g_Q:H^n(Q)\to\lim H^n(Q)$ be the constant
source Milnor right map and $g_A:H^n(N_{p+1}[1])\to\lim H^n(P_N[1])$ the
original target right map. Then $g_AH^n(B)=\lim H^n(B_N)g_Q$.
The native Roos left terms and all original maps are retained.

Source: derived here. -/
theorem originalBMilnor_right_naturality (n : ℤ) :
    HomologicalComplex.homologyMap B n ≫
      (HomologicalComplex.sequentialCochainMilnorOriginal T
        (originalBPrefixShiftSection K ε p hc hs)
        (originalBPrefixShiftSection_comp K ε p hc hs) d ld n).g =
      (HomologicalComplex.sequentialCochainMilnorOriginal
        (originalBConstantTower K ε p hc hs) (fun _ _ => 𝟙 _) (by intros; simp)
        (originalBConstantCone K ε p hc hs) (originalBConstantConeIsLimit K ε p hc hs) n).g ≫
      limMap (Functor.whiskerRight (originalBPrefixTowerMap K ε p hc hs)
        (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n)) := by
  simpa only [originalBMilnorOriginalLimitMap_eq] using
    HomologicalComplex.sequentialCochainMilnorOriginal_right_naturality
      (originalBPrefixTowerMap K ε p hc hs)
      (originalBConstantCone K ε p hc hs) (originalBConstantConeIsLimit K ε p hc hs) d ld
      (fun _ _ => 𝟙 _) (by intros; simp) (originalBPrefixShiftSection K ε p hc hs)
      (originalBPrefixShiftSection_comp K ε p hc hs) n

/-- **Actual left Roos-derived B naturality in the original Milnor sequence.**

For the actual B-prefix transformation from the constant quotient tower
to $(P_N[1])$, let $\ell_Q,\ell_A$ be the original Milnor left maps.
The native square is $H^n(B)\ell_Q=\ell_A\lim^1H^{n-1}(B_N)$.
All original limiting points and the Roos-derived terms are retained.

Source: derived here. -/
theorem originalBMilnor_left_naturality (n : ℤ) :
    sequentialLimOneMap
        (Functor.whiskerRight (originalBPrefixTowerMap K ε p hc hs)
          (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) (n - 1))) ≫
        (HomologicalComplex.sequentialCochainMilnorOriginal T
          (originalBPrefixShiftSection K ε p hc hs)
          (originalBPrefixShiftSection_comp K ε p hc hs) d ld n).f =
      (HomologicalComplex.sequentialCochainMilnorOriginal
        (originalBConstantTower K ε p hc hs) (fun _ _ => 𝟙 _) (by intros; simp)
        (originalBConstantCone K ε p hc hs) (originalBConstantConeIsLimit K ε p hc hs) n).f ≫
        HomologicalComplex.homologyMap B n := by
  simpa only [originalBMilnorOriginalLimitMap_eq] using
    HomologicalComplex.sequentialCochainMilnorOriginal_left_naturality
      (originalBPrefixTowerMap K ε p hc hs)
      (originalBConstantCone K ε p hc hs) (originalBConstantConeIsLimit K ε p hc hs) d ld
      (fun _ _ => 𝟙 _) (by intros; simp) (originalBPrefixShiftSection K ε p hc hs)
      (originalBPrefixShiftSection_comp K ε p hc hs) n

/-- **Actual original B morphism of the two Milnor short complexes.**

For the constant quotient tower and the actual shifted negative-cyclic
prefix tower, original B induces a native Milnor morphism with components
$\lim^1H^{n-1}(B_N)$, $H^n(B)$ and $\lim H^n(B_N)$.
Its middle map is the actual B cochain map, not a model-comparison input.

Source: derived here. -/
def originalBMilnorMap (n : ℤ) :
    HomologicalComplex.sequentialCochainMilnorOriginal
      (originalBConstantTower K ε p hc hs) (fun _ _ => 𝟙 _) (by intros; simp)
      (originalBConstantCone K ε p hc hs) (originalBConstantConeIsLimit K ε p hc hs) n ⟶
    HomologicalComplex.sequentialCochainMilnorOriginal T
      (originalBPrefixShiftSection K ε p hc hs)
      (originalBPrefixShiftSection_comp K ε p hc hs) d ld n :=
  HomologicalComplex.sequentialCochainMilnorOriginalMap
    (originalBPrefixTowerMap K ε p hc hs)
    (originalBConstantCone K ε p hc hs) (originalBConstantConeIsLimit K ε p hc hs) d ld
    (fun _ _ => 𝟙 _) (by intros; simp) (originalBPrefixShiftSection K ε p hc hs)
    (originalBPrefixShiftSection_comp K ε p hc hs) n

/-- **Original B cohomology is the actual middle Milnor component.**

For the original B-prefix Milnor morphism, its middle component is exactly
$H^n(B):H^n(K_p[2])\to H^n(N_{p+1}[1])$.
The equality uses the earned original limiting-cone lift and no chosen model Iso.

Source: derived here. -/
@[simp]
theorem originalBMilnorMap_τ₂ (n : ℤ) :
    (originalBMilnorMap K ε p hc hs n).τ₂ = HomologicalComplex.homologyMap B n := by
  change HomologicalComplex.homologyMap
    (HomologicalComplex.sequentialCochainOriginalLimitMap
      (originalBPrefixTowerMap K ε p hc hs)
      (originalBConstantCone K ε p hc hs) d ld) n = _
  rw [originalBMilnorOriginalLimitMap_eq]

end CochainComplex.NegativeCyclic
