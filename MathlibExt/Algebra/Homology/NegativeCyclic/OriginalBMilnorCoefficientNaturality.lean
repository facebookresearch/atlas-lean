/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.OriginalBMilnorOrdinaryDegrees
public import MathlibExt.Algebra.Homology.NegativeCyclic.OriginalConnectingCochainNaturality
public import MathlibExt.Algebra.Homology.NegativeCyclic.PrefixNaturality
meta import Lean.Elab.Tactic.Omega

/-!
# Original B and Milnor naturality under arbitrary mixed coefficient maps

Let $C$ be Abelian with countable products, let $J$ be a category, and let natural closed
square-zero mixed cochains on $K_w:J\to\operatorname{Coch}(C)$ define $N_p(j)$. For $f:i\to j$,
write $F_f:N_{p+1}(i)\to N_{p+1}(j)$ for the original product map and
$\alpha_f:P_N(i)\to P_N(j)$ for its original prefix-tower map. Put $S_1=(-)[1]$,
$Q_j=K_p(j)[2]$, $\beta_f=K_p(f)[2]$, and $B_j:Q_j\to N_{p+1}(j)[1]$ for original B.

The original B square gives the same finite-prefix square
$\alpha_f[1]B_{i,N}=B_{j,N}\beta_f$. Under exact countable products, the native original-point
Milnor naturalities retain $F_f[1]$ on completed cochains and the actual maps on both Roos and
inverse-limit terms. The resulting B-to-limit square uses those original maps for arbitrary
coefficient morphisms; invertibility is not a hypothesis.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex

universe u v uJ vJ

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  {J : Type uJ} [Category.{vJ} J]
  (K : ℤ → J ⥤ CochainComplex C ℤ)
  (ε : ∀ (w : ℤ) (j : J), Cochain ((K w).obj j) ((K (w + 1)).obj j) (-1))
  (hc : ∀ (w : ℤ) (j : J), δ (-1) 0 (ε w j) = 0)
  (hs : ∀ (w : ℤ) (j : J),
    (ε w j).comp (ε (w + 1) j) (show (-1 : ℤ) + -1 = -2 by omega) = 0)
  (hf : ∀ (w : ℤ) (i j : J) (f : i ⟶ j) (a b : ℤ) (h : a + (-1 : ℤ) = b),
    (ε w i).v a b h ≫ ((K (w + 1)).map f).f b =
      ((K w).map f).f a ≫ (ε w j).v a b h) (p : ℤ)

local notation "Kj" j => fun w : ℤ => (K w).obj j
local notation "εj" j => fun w : ℤ => ε w j
local notation "hcj" j => fun w : ℤ => hc w j
local notation "hsj" j => fun w : ℤ => hs w j
local notation "F" => weightedProductFunctor K ε hc hs hf (p + 1)
local notation "c" j => negativePrefixCone (Kj j) (εj j) (p + 1) (hcj j) (hsj j)
local notation "T" j => originalBTargetPrefixTower (Kj j) (εj j) p (hcj j) (hsj j)
local notation "d" j => originalBTargetPrefixCone (Kj j) (εj j) p (hcj j) (hsj j)
local notation "ld" j => originalBTargetPrefixConeIsLimit (Kj j) (εj j) p (hcj j) (hsj j)
local notation "s" j => originalBPrefixShiftSection (Kj j) (εj j) p (hcj j) (hsj j)
local notation "sh" j => originalBPrefixShiftSection_comp (Kj j) (εj j) p (hcj j) (hsj j)
local notation "B" j => originalConnectingMorphism (Kj j) p (εj j) (hcj j) (hsj j)
local notation "b" j N => originalBPrefixComponent (Kj j) (εj j) p (hcj j) (hsj j) N
local notation "S₁" => CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)
local notation "S₂" => CochainComplex.shiftFunctor C (2 : ℤ)
local notation "a" f => negativePrefixTowerMap K ε hc hs hf (p + 1) f

/-- **Actual original B square for a mixed coefficient morphism.**

For $f:i\to j$ in the natural mixed diagram, the original square is
$F_f[1]B_i=B_j\beta_f$, where $\beta_f=K_p(f)[2]$. Both maps are the original product and
quotient coefficient maps, and $f$ may be noninvertible.

Source: derived here. -/
theorem originalBPrefixCoefficient_naturality {i j : J} (f : i ⟶ j) :
    B i ≫ S₁.map (F.map f) = S₂.map ((K p).map f) ≫ B j := by
  simpa only [negativeColumnSequenceMap_τ₁, negativeColumnSequenceMap_τ₃] using
    originalConnectingMorphism_naturality (Kj i) (Kj j) p (εj i) (εj j)
      (fun w => (K w).map f) (hcj i) (hsj i) (hcj j) (hsj j)
      (fun w a b h => hf w i j f a b h)

/-- **Actual coefficient transformation of the original shifted B-prefix towers.**

For the original prefix map $\alpha_f$ and native shift $S_1=(-)[1]$, the B-target tower map
is exactly $\alpha_f[1]:(P_N(i)[1])_N\to(P_N(j)[1])_N$. Its components retain the original
finite-prefix maps.

Source: derived here. -/
def originalBPrefixCoefficientMap {i j : J} (f : i ⟶ j) : T i ⟶ T j :=
  Functor.whiskerRight (a f) S₁

/-- **Original coefficient component of a shifted B-prefix map.**

For the original B-target tower coefficient map, its $N$-component is
$\alpha_f(N)[1]:P_N(i)[1]\to P_N(j)[1]$. This is native shift of the same original prefix map.

Source: derived here. -/
@[simp]
theorem originalBPrefixCoefficientMap_app {i j : J} (f : i ⟶ j) (N : ℕ) :
    (originalBPrefixCoefficientMap K ε hc hs hf p f).app (op N) =
      S₁.map ((a f).app (op N)) :=
  rfl

/-- **Actual finite-prefix B square for arbitrary original coefficients.**

For $f:i\to j$ and each original prefix $N$, the actual B components satisfy
$\alpha_f(N)[1]B_{i,N}=B_{j,N}\beta_f$. The square follows from the original completed B
square and the original prefix projection square, without a comparison premise.

Source: derived here. -/
@[reassoc]
theorem originalBPrefixComponent_coefficient {i j : J} (f : i ⟶ j) (N : ℕ) :
    b i N ≫ (originalBPrefixCoefficientMap K ε hc hs hf p f).app (op N) =
      S₂.map ((K p).map f) ≫ b j N := by
  dsimp only [originalBPrefixComponent]
  rw [originalBPrefixCoefficientMap_app]
  calc
    (B i ≫ S₁.map ((c i).π.app (op N))) ≫ S₁.map ((a f).app (op N)) =
        B i ≫ S₁.map (F.map f) ≫ S₁.map ((c j).π.app (op N)) := by
      rw [Category.assoc, ← S₁.map_comp,
        ← negativePrefixTowerMap_cone K ε hc hs hf (p + 1) f N, S₁.map_comp]
    _ = S₂.map ((K p).map f) ≫ (B j ≫ S₁.map ((c j).π.app (op N))) := by
      simpa only [Category.assoc] using congrArg
        (fun g => g ≫ S₁.map ((c j).π.app (op N)))
        (originalBPrefixCoefficient_naturality K ε hc hs hf p f)

/-- **Actual original B cohomology square under mixed coefficient maps.**

For the original maps $B_i$, $B_j$, $F_f[1]$ and $\beta_f$,
$H^n(F_f[1])H^n(B_i)=H^n(B_j)H^n(\beta_f)$ in every integer degree. This is homology of
the actual original cochain square.

Source: derived here. -/
@[reassoc]
theorem originalBPrefixCoefficient_homology {i j : J} (f : i ⟶ j) (n : ℤ) :
    HomologicalComplex.homologyMap (B i) n ≫ HomologicalComplex.homologyMap (S₁.map (F.map f)) n =
      HomologicalComplex.homologyMap (S₂.map ((K p).map f)) n ≫
        HomologicalComplex.homologyMap (B j) n := by
  have h := congrArg (fun g => HomologicalComplex.homologyMap g n)
    (originalBPrefixCoefficient_naturality K ε hc hs hf p f)
  simpa only [HomologicalComplex.homologyMap_comp] using h

section Milnor

variable [HasExactLimitsOfShape (Discrete ℕ) C]

local instance originalBPrefixCoefficientCochainLimits (U : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    HasLimit U := HomologicalComplex.sequentialCochainHasLimit U

local instance originalBPrefixCoefficientHomologyLimits (U : ℕᵒᵖ ⥤ C) : HasLimit U :=
  hasLimit_of_sequential_product_and_kernel U

local notation "α" f => originalBPrefixCoefficientMap K ε hc hs hf p f
local notation "M" j n =>
  HomologicalComplex.sequentialCochainMilnorOriginal (T j) (s j) (sh j) (d j) (ld j) n

/-- **Actual original shifted coefficient map on limiting B-target points.**

For $f:i\to j$, the native original-point map induced by $\alpha_f[1]$ between the two
shifted limiting prefix cones equals $F_f[1]$. Its equality is determined by the actual
original finite-prefix projections.

Source: derived here. -/
theorem originalBTargetMilnorLimitMap_eq {i j : J} (f : i ⟶ j) :
    HomologicalComplex.sequentialCochainOriginalLimitMap (α f) (d i) (d j) (ld j) =
      S₁.map (F.map f) := by
  change (ld j).lift (Cone.mk (d i).pt ((d i).π ≫ α f)) = S₁.map (F.map f)
  apply (ld j).hom_ext
  intro N
  rw [IsLimit.fac]
  change S₁.map ((c i).π.app N) ≫ S₁.map ((a f).app N) =
    S₁.map (F.map f) ≫ S₁.map ((c j).π.app N)
  rw [← S₁.map_comp, ← S₁.map_comp]
  exact congrArg (fun g => S₁.map g)
    (negativePrefixTowerMap_cone K ε hc hs hf (p + 1) f N.unop).symm

/-- **Actual right native Milnor square for the original coefficient map.**

For exact countable products, the original shifted coefficient map satisfies
$g_jH^n(F_f[1])=\varprojlim_NH^n(\alpha_f(N)[1])g_i$. The completed and finite maps are the
same original coefficient maps; the inverse-limit term is not replaced by completed homology.

Source: derived here. -/
@[reassoc]
theorem originalBTargetMilnor_right_coefficient {i j : J} (f : i ⟶ j) (n : ℤ) :
    HomologicalComplex.homologyMap (S₁.map (F.map f)) n ≫ (M j n).g =
      (M i n).g ≫ limMap (Functor.whiskerRight (α f)
        (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n)) := by
  simpa only [originalBTargetMilnorLimitMap_eq] using
    HomologicalComplex.sequentialCochainMilnorOriginal_right_naturality
      (α f) (d i) (ld i) (d j) (ld j) (s i) (sh i) (s j) (sh j) n

/-- **Actual left native Roos square for the original coefficient map.**

For the same original shifted coefficient transformation and native Milnor left maps,
$\ell_j\varprojlim{}^1H^{n-1}(\alpha_f[1])=H^n(F_f[1])\ell_i$. The left object is the native
Roos term, retained without a vanishing or exactness assumption on an additional functor.

Source: derived here. -/
@[reassoc]
theorem originalBTargetMilnor_left_coefficient {i j : J} (f : i ⟶ j) (n : ℤ) :
    sequentialLimOneMap (Functor.whiskerRight (α f)
        (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) (n - 1))) ≫ (M j n).f =
      (M i n).f ≫ HomologicalComplex.homologyMap (S₁.map (F.map f)) n := by
  simpa only [originalBTargetMilnorLimitMap_eq] using
    HomologicalComplex.sequentialCochainMilnorOriginal_left_naturality
      (α f) (d i) (ld i) (d j) (ld j) (s i) (sh i) (s j) (sh j) n

/-- **Actual original B-to-prefix-limit square for noninvertible coefficient maps.**

For $G_j^n=g_jH^n(B_j)$ and an arbitrary mixed coefficient map $f:i\to j$,
$\varprojlim_NH^n(\alpha_f(N)[1])G_i^n=G_j^nH^n(\beta_f)$. The equation follows through
the actual completed B and native Milnor maps, preserving every original finite readout.

Source: derived here. -/
@[reassoc]
theorem originalBToMilnorLimit_coefficient {i j : J} (f : i ⟶ j) (n : ℤ) :
    originalBToMilnorLimit (Kj i) (εj i) p (hcj i) (hsj i) n ≫
        limMap (Functor.whiskerRight (α f)
          (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n)) =
      HomologicalComplex.homologyMap (S₂.map ((K p).map f)) n ≫
        originalBToMilnorLimit (Kj j) (εj j) p (hcj j) (hsj j) n := by
  dsimp only [originalBToMilnorLimit]
  calc
    (HomologicalComplex.homologyMap (B i) n ≫ (M i n).g) ≫
        limMap (Functor.whiskerRight (α f)
          (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n)) =
      HomologicalComplex.homologyMap (B i) n ≫
        (HomologicalComplex.homologyMap (S₁.map (F.map f)) n ≫ (M j n).g) := by
          rw [Category.assoc, ← originalBTargetMilnor_right_coefficient K ε hc hs hf p f n]
    _ = (HomologicalComplex.homologyMap (S₂.map ((K p).map f)) n ≫
        HomologicalComplex.homologyMap (B j) n) ≫ (M j n).g := by
      simpa only [Category.assoc] using congrArg (fun g => g ≫ (M j n).g)
        (originalBPrefixCoefficient_homology K ε hc hs hf p f n)
    _ = _ := Category.assoc _ _ _

end Milnor

end CochainComplex.NegativeCyclic
