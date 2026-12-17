/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMLInjectiveCokernelCriterion
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Module.Submodule.Range

/-!
# Eventually epic actual module-diagram bonds earn an image stabilization schedule

Let $X:\mathbb N^{\mathrm{op}}\to\operatorname{ModuleCat}(R)$ be the
actual module diagram. Assume that, beyond an explicit stage $B$, every actual
bond $X_s\to X_t$ with $B\le t\le s$ is epic. At each stage $r$, set
$N(r)=\max(r,B)$. Every later map into $X_r$ factors through $X_{N(r)}$ with
an epic first factor, so its actual linear-map image equals the image from
$X_{N(r)}$. Thus the original diagram earns the precise finite-image schedule
used by the native injective-cokernel derived-limit criterion.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.Limits

variable {R : Type u} [Ring R]

/-- **Eventual epimorphy gives the actual max-stage image schedule.**
For the original $X,B$ above, assume every bond $X_s\to X_t$ is epic for
$B\le t\le s$. For each $r$ let $N(r)=\max(r,B)$. Then for every
$s\ge N(r)$, the actual image in $X_r$ satisfies
$\operatorname{range}(X_{s,r})=\operatorname{range}(X_{N(r),r})$.
The proof uses the actual factorization $X_{s,r}=X_{N(r),r}\circ X_{s,N(r)}$
and surjectivity of the latter first factor.

Source: derived here. -/
lemma nativeSequential_finiteImageSchedule_of_eventually_epi_bonds
    (X : OrderDual ℕ ⥤ ModuleCat R) (B : ℕ)
    (hepi : ∀ t s : ℕ, ∀ ht : B ≤ t, ∀ hts : t ≤ s,
      Epi (X.map (homOfLE hts : (s : OrderDual ℕ) ⟶ (t : OrderDual ℕ))))
    (r s : ℕ) (hs : max r B ≤ s) :
    LinearMap.range (X.map (homOfLE (le_trans (le_max_left r B) hs) :
      (s : OrderDual ℕ) ⟶ (r : OrderDual ℕ))).hom =
    LinearMap.range (X.map (homOfLE (le_max_left r B) :
      (max r B : OrderDual ℕ) ⟶ (r : OrderDual ℕ))).hom := by
  let first : (s : OrderDual ℕ) ⟶ (max r B : OrderDual ℕ) := homOfLE hs
  let last : (max r B : OrderDual ℕ) ⟶ (r : OrderDual ℕ) :=
    homOfLE (le_max_left r B)
  letI : Epi (X.map first) := hepi (max r B) s (le_max_right r B) hs
  have h : X.map first ≫ X.map last =
      X.map (homOfLE (le_trans (le_max_left r B) hs) :
        (s : OrderDual ℕ) ⟶ (r : OrderDual ℕ)) := by
    rw [← X.map_comp]
    exact congrArg X.map (Subsingleton.elim _ _)
  rw [← h]
  change LinearMap.range ((X.map last).hom.comp (X.map first).hom) = _
  exact LinearMap.range_comp_of_range_eq_top (X.map last).hom
    (ModuleCat.range_eq_top_of_epi (X.map first))

variable [HasInjectiveResolutions (OrderDual ℕ ⥤ ModuleCat R)]
  [EnoughInjectives (OrderDual ℕ ⥤ ModuleCat R)]
  [HasDerivedCategory (OrderDual ℕ ⥤ ModuleCat R)] [HasDerivedCategory (ModuleCat R)]

/-- **Eventually epic actual bonds annihilate the ordinary first derived limit.**
For the same ring $R$, original module diagram $X$ and actual stage $B$, assume
$X_s\to X_t$ is epic whenever $B\le t\le s$. With the native injective
resolution, enough-injectives and derived-category structures on the diagram
category and target, the ordinary native limit satisfies
$\operatorname{IsZero}(R^1\!\lim X)$. The max-stage schedule is proved
from these actual bond maps and fed into the shared injective-cokernel criterion.

Source: derived here. -/
lemma nativeSequentialDerivedLimOne_isZero_of_eventually_epi_bonds
    (X : OrderDual ℕ ⥤ ModuleCat R) (B : ℕ)
    (hepi : ∀ t s : ℕ, ∀ ht : B ≤ t, ∀ hts : t ≤ s,
      Epi (X.map (homOfLE hts : (s : OrderDual ℕ) ⟶ (t : OrderDual ℕ)))) :
    IsZero (((lim (J := OrderDual ℕ) (C := ModuleCat R)).rightDerived 1).obj X) := by
  apply nativeSequentialDerivedLimOne_isZero_of_finiteImageStabilization
    X (fun r => max r B) (fun r => le_max_left r B)
  intro r s hs
  exact nativeSequential_finiteImageSchedule_of_eventually_epi_bonds X B hepi r s hs

end CategoryTheory.Limits
