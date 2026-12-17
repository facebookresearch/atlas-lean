/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.OriginalLimitMapCoefficientComparison
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteKernelNativeLimitEpi
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialEventuallyEpicImageStabilization
public import MathlibExt.CategoryTheory.Abelian.RightDerived.InjectiveCokernelCriterion
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Actual sequential limit epimorphisms and first-limit vanishing under exact module readers

Let $C$ be abelian and $G:C\to\operatorname{ModuleCat}(R)$ additive,
exact, sequential-limit-preserving, and epimorphism-preserving and reflecting.
For an actual short exact diagram, a proved stabilized-image schedule of its
kernel after $G$ gives an epic limit map in modules. The native limit comparison
square reflects that epimorphism back to the same original diagram in $C$.

For an original diagram $X$, eventually invertible bonds after $G$ earn the
max-stage image schedule. Applying the preceding result to the actual native
injective embedding of $X$ makes its original cokernel-limit map epic. The
shared native injective-cokernel criterion then annihilates the ordinary first
derived limit of that same $X$ in $C$.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uR

namespace CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasLimitsOfShape (OrderDual ℕ) C]
  {R : Type uR} [Ring R]
  (G : C ⥤ ModuleCat R) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesLimitsOfShape (OrderDual ℕ) G]
  [G.PreservesEpimorphisms] [G.ReflectsEpimorphisms]

/-- **Actual kernel image stabilization under an exact reader gives an original limit epi.**
For the same $C,R,G$, let $S$ be an actual short exact diagram on
$\mathbb N^{\mathrm{op}}$. Assume an actual schedule $N(r)\ge r$ makes
$\operatorname{range}(G(S^1_{s,r}))=
 \operatorname{range}(G(S^1_{N(r),r}))$ for every $s\ge N(r)$.
Then $\operatorname{Epi}(\operatorname{limMap}(S.g))$ for the original
map in $C$. The schedule is used on the actual mapped kernel diagram;
the native preservation isomorphisms and epimorphism reflection recover $C$.

Source: derived here. -/
lemma nativeSequentialLimitMap_epi_of_exactReader_finiteKernelImages
    (S : ShortComplex (OrderDual ℕ ⥤ C)) (hS : S.ShortExact)
    (N : ℕ → ℕ) (hN : ∀ r, r ≤ N r)
    (hkernel : ∀ r s : ℕ, ∀ hs : N r ≤ s,
      LinearMap.range ((S.X₁ ⋙ G).map (homOfLE (le_trans (hN r) hs) :
        (s : OrderDual ℕ) ⟶ (r : OrderDual ℕ))).hom =
      LinearMap.range ((S.X₁ ⋙ G).map (homOfLE (hN r) :
        (N r : OrderDual ℕ) ⟶ (r : OrderDual ℕ))).hom) :
    Epi (limMap S.g) := by
  let T := (Functor.whiskeringRight (OrderDual ℕ) C (ModuleCat R)).obj G
  let SM := S.map T
  letI : PreservesFiniteLimits T :=
    ⟨fun J _ _ => inferInstance⟩
  letI : PreservesFiniteColimits T :=
    ⟨fun J _ _ => inferInstance⟩
  have hSM : SM.ShortExact := hS.map_of_exact T
  have hE : Epi (limMap (Functor.whiskerRight S.g G)) := by
    change Epi (limMap SM.g)
    apply nativeSequentialLimitMap_epi_of_finiteKernelImageStabilization SM hSM N hN
    exact hkernel
  exact (originalLimitMap_epi_iff_postcompose G S.g).2 hE

variable [HasInjectiveResolutions (OrderDual ℕ ⥤ C)]
  [EnoughInjectives (OrderDual ℕ ⥤ C)]
  [HasDerivedCategory (OrderDual ℕ ⥤ C)] [HasDerivedCategory C]

local instance ordinarySequentialLimit_additive :
    (lim (J := OrderDual ℕ) (C := C)).Additive := nativeLimitFunctor_additive

/-- **Eventually invertible actual bonds under an exact reader give zero original R1 limit.**
For the same exact reader $G$ and original diagram $X$, suppose every actual
mapped bond $G(X_s)\to G(X_t)$ is invertible when $B\le t\le s$.
With the native injective-resolution, enough-injectives and derived-category
structures on the original diagram category and $C$, the original ordinary
limit functor satisfies $\operatorname{IsZero}(R^1\!\lim X)$.
The actual injective embedding and its original cokernel are used; no limit epi,
image schedule or first-limit vanishing premise is supplied.

Source: derived here. -/
lemma nativeSequentialDerivedLimOne_isZero_of_exactReader_eventually_isIso_bonds
    (X : OrderDual ℕ ⥤ C) (B : ℕ)
    (hiso : ∀ t s : ℕ, ∀ ht : B ≤ t, ∀ hts : t ≤ s,
      IsIso ((X ⋙ G).map (homOfLE hts :
        (s : OrderDual ℕ) ⟶ (t : OrderDual ℕ)))) :
    IsZero (((lim (J := OrderDual ℕ) (C := C)).rightDerived 1).obj X) := by
  let I := Injective.under X
  let i : X ⟶ I := Injective.ι X
  let S := ShortComplex.cokernelSequence i
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact i
      mono_f := inferInstance
      epi_g := inferInstance }
  have hE : Epi (limMap (cokernel.π i)) := by
    change Epi (limMap S.g)
    apply nativeSequentialLimitMap_epi_of_exactReader_finiteKernelImages G S hS
      (fun r => max r B) (fun r => le_max_left r B)
    intro r s hs
    change LinearMap.range ((X ⋙ G).map (homOfLE (le_trans (le_max_left r B) hs) :
      (s : OrderDual ℕ) ⟶ (r : OrderDual ℕ))).hom = _
    apply nativeSequential_finiteImageSchedule_of_eventually_epi_bonds (X ⋙ G) B
    intro t z ht htz
    letI : IsIso ((X ⋙ G).map (homOfLE htz :
        (z : OrderDual ℕ) ⟶ (t : OrderDual ℕ))) := hiso t z ht htz
    infer_instance
  exact ((lim (J := OrderDual ℕ) (C := C)).nativeRightDerivedOne_isZero_iff_epi_map_cokernel
    i).2 hE

end CategoryTheory.Limits
