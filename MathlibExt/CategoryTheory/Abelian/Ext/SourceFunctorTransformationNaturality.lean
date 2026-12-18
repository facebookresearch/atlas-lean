/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactFunctorTransformationInterchange
public import MathlibExt.CategoryTheory.Preadditive.FunctorEnd

/-!
# Coefficient-source functor naturality of the original native Ext change

For an arbitrary index category `I`, source functors `U : I ⥤ C`, `V : I ⥤ D`
and an actual transformation `η : V ⟶ U ⋙ F`, each component is an original
source map for native Ext change. The changes are contravariantly natural
in the original index morphisms. A natural coefficient-source square gives
the corresponding actual pointwise ring-intertwining squares.

No additivity of `U` or `V`, inverse transformation or new coefficient/Ext
functor is introduced. Only the target functor `F` has native exactness hypotheses.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.TransformationInterchange

universe uI vI uC vC wC uD vD wD uA uB

variable {I : Type uI} [Category.{vI} I]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (U : I ⥤ C) (V : I ⥤ D) (η : V ⟶ U ⋙ F)

/-- **The original source-functor square intertwines all native Ext degrees.**
For `f : i ⟶ j`, `α : Ext (U j) Z n` and `g : F Z ⟶ T`, the actual
`η`-change at `i` after `U(f)` equals native precomposition by `V(f)`
after the `η`-change at `j`.

\(\Phi_i\bigl(U(f)^*\alpha\bigr)= V(f)^*\Phi_j(\alpha)\).

Source: derived here.
-/
theorem native_source_functor_naturality {i j : I} (f : i ⟶ j)
    {Z : C} {T : D} {n : ℕ} (α : Ext.{wC} (U.obj j) Z n) (g : F.obj Z ⟶ T) :
    ((mk₀ (η.app i)).comp
      (((mk₀ (U.map f)).comp α (zero_add n)).mapExactFunctor F) (zero_add n)).comp
      (mk₀ g) (add_zero n) =
    (mk₀ (V.map f)).comp
      (((mk₀ (η.app j)).comp (α.mapExactFunctor F) (zero_add n)).comp
        (mk₀ g) (add_zero n)) (zero_add n) := by
  rw [mapExactFunctor_comp, mapExactFunctor_mk₀]
  rw [← comp_assoc_of_third_deg_zero, mk₀_comp_mk₀_assoc, mk₀_comp_mk₀_assoc]
  exact congrArg (fun u : V.obj i ⟶ F.obj (U.obj j) =>
    ((mk₀ u).comp (α.mapExactFunctor F) (zero_add n)).comp (mk₀ g) (add_zero n))
    (η.naturality f).symm

/-- **Original target morphisms remain natural through the source-functor change.**
For `η`, an actual target map `g : F Z ⟶ T`, `h : T ⟶ T'` and any native
Ext class, successive target postcomposition is the original composite `g ≫ h`.

\(h_*\Phi_i^g(\alpha)= \Phi_i^{h\circ g}(\alpha)\).

Source: derived here.
-/
theorem native_source_functor_target_composition {i : I} {Z : C} {T T' : D}
    {n : ℕ} (α : Ext.{wC} (U.obj i) Z n) (g : F.obj Z ⟶ T) (h : T ⟶ T') :
    (((mk₀ (η.app i)).comp (α.mapExactFunctor F) (zero_add n)).comp
        (mk₀ g) (add_zero n)).comp (mk₀ h) (add_zero n) =
      ((mk₀ (η.app i)).comp (α.mapExactFunctor F) (zero_add n)).comp
        (mk₀ (g ≫ h)) (add_zero n) := by
  rw [comp_assoc_of_third_deg_zero, mk₀_comp_mk₀]

variable {A : Type uA} [Ring A] {B : Type uB} [Ring B]
  (θ : A →+* End U) (σ : B →+* End V) (χ : A →+* B)
  (hη : ∀ a : A, (σ (χ a)).asHom ≫ η =
    η ≫ CategoryTheory.Functor.whiskerRight (θ a).asHom F)

/-- **The actual natural coefficient-source square has its original evaluated square.**
For natural source coefficients `θ`, `σ`, scalar map `χ` and `i : I`,
the evaluated coefficients satisfy `σ(χa)_i ≫ η_i = η_i ≫ F(θ(a)_i)`.

\(\eta_i\circ\sigma(\chi a)_i= F(\theta(a)_i)\circ\eta_i\).

Source: derived here.
-/
include hη in
theorem coefficient_source_square_evaluation (i : I) (a : A) :
    (((((evaluation I D).obj i).mapEndRingHom V).comp σ) (χ a)).asHom ≫ η.app i =
      η.app i ≫ F.map
        (((((evaluation I C).obj i).mapEndRingHom U).comp θ) a).asHom := by
  have h := congrArg (fun t : V ⟶ U ⋙ F => t.app i) (hη a)
  exact h

/-- **The original evaluated source coefficients are natural in index morphisms.**
For `a : A` and `f : i ⟶ j`, the two evaluated source End values of `θ(a)`
form the original `U(f)` square, without a new coefficient representation.

\(\theta(a)_j\circ U(f)= U(f)\circ\theta(a)_i\).

Source: derived here.
-/
theorem source_coefficient_index_square {i j : I} (f : i ⟶ j) (a : A) :
    U.map f ≫ (((((evaluation I C).obj j).mapEndRingHom U).comp θ) a).asHom =
      (((((evaluation I C).obj i).mapEndRingHom U).comp θ) a).asHom ≫ U.map f :=
  (θ a).asHom.naturality f

/-- **The original target source coefficients satisfy the same native index square.**
For `b : B` and `f : i ⟶ j`, the evaluated End values of `σ(b)`
remain natural on the actual source functor `V`.

\(\sigma(b)_j\circ V(f)= V(f)\circ\sigma(b)_i\).

Source: derived here.
-/
theorem target_coefficient_index_square {i j : I} (f : i ⟶ j) (b : B) :
    V.map f ≫ (((((evaluation I D).obj j).mapEndRingHom V).comp σ) b).asHom =
      (((((evaluation I D).obj i).mapEndRingHom V).comp σ) b).asHom ≫ V.map f :=
  (σ b).asHom.naturality f

/-- **An original index morphism and coefficient action give their actual composite source factor.**
For `f : i ⟶ j`, `a : A`, the natural End representations `θ,σ`, scalar
map `χ` and actual square for `η`, the factor `σ(χa)_i ≫ V(f) ≫ η_j`
equals `η_i ≫ F(U(f) ≫ θ(a)_j)`. This retains both original squares.

\(\eta_j\circ V(f)\circ\sigma(\chi a)_i= F(\theta(a)_j\circ U(f))\circ\eta_i\).

Source: derived here.
-/
include hη in
theorem coefficient_source_index_factor {i j : I} (f : i ⟶ j) (a : A) :
    (σ (χ a)).asHom.app i ≫ V.map f ≫ η.app j =
      η.app i ≫ F.map (U.map f ≫ (θ a).asHom.app j) := by
  have hj : (σ (χ a)).asHom.app j ≫ η.app j =
      η.app j ≫ F.map ((θ a).asHom.app j) :=
    congrArg (fun t : V ⟶ U ⋙ F => t.app j) (hη a)
  calc
    _ = V.map f ≫ (σ (χ a)).asHom.app j ≫ η.app j := by
      rw [← Category.assoc, ← (σ (χ a)).asHom.naturality f, Category.assoc]
    _ = V.map f ≫ η.app j ≫ F.map ((θ a).asHom.app j) := by rw [hj]
    _ = (V.map f ≫ η.app j) ≫ F.map ((θ a).asHom.app j) :=
      (Category.assoc _ _ _).symm
    _ = (η.app i ≫ F.map (U.map f)) ≫ F.map ((θ a).asHom.app j) := by
      rw [η.naturality f]
    _ = _ := by rw [Category.assoc, F.map_comp]

/-- **An arbitrary further coefficient-ring restriction keeps the actual natural source square.**
For a ring `R`, `κ : R → A` and the actual square `hη`, the original
restricted coefficients `θ ∘ κ`, `χ ∘ κ` satisfy that same native square.

\(\eta\circ\sigma(\chi(\kappa s))= F(\theta(\kappa s))\circ\eta\).

Source: derived here.
-/
include hη in
theorem coefficient_source_square_restriction {R : Type*} [Ring R]
    (κ : R →+* A) (r : R) :
    (σ ((χ.comp κ) r)).asHom ≫ η =
      η ≫ CategoryTheory.Functor.whiskerRight ((θ.comp κ) r).asHom F :=
  hη (κ r)

end CategoryTheory.Abelian.Ext.TransformationInterchange
