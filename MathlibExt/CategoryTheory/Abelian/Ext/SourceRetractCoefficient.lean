/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceRetractYoneda
public import MathlibExt.CategoryTheory.Preadditive.FunctorEnd

/-!
# Arbitrary target coefficients on the native source kernel

For an actual retract `r : Retract X Y`, the source kernel in each native Ext degree
is a functor of the original target object. Every target morphism acts by native
degree-zero postcomposition. An arbitrary ring map \(B\to End(Z)\), with the
coefficient-ring universe independent of all category and Ext universes, therefore
acts on the actual kernel through the existing additive-functor End construction.
The original split chart intertwines this action with the smaller native Ext action.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CategoryTheory.Abelian.Ext

universe u v w uB uA

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y Z T U : C} (r : Retract X Y) (n : ℕ)

/-- **Every original target morphism maps the actual source kernel.**
For `g : Z ⟶ T`, the kernel map is \(k\mapsto k\smile[g]\).

Source: derived here.
-/
def sourceKernelCoefficient (g : Z ⟶ T) : sourceKernel r n Z →+ sourceKernel r n T :=
  sourceKernelRightComp r n (mk₀ g) (add_zero n)

/-- **The target reader is native degree-zero postcomposition.**
For `g : Z ⟶ T` and `k : ker R_n(Z)`, its value is \(k.val\smile[g]\).

Source: derived here.
-/
@[simp]
theorem sourceKernelCoefficient_val (g : Z ⟶ T) (k : sourceKernel r n Z) :
    (sourceKernelCoefficient r n g k).val = k.val.comp (mk₀ g) (add_zero n) := rfl

/-- **The original identity target map gives the identity kernel map.**
For `r`, `Z` and `n`, \(K(1_Z)=1_{\ker R_n(Z)}\).

Source: derived here.
-/
@[simp]
theorem sourceKernelCoefficient_id :
    sourceKernelCoefficient r n (𝟙 Z) = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro k
  exact sourceKernelRightComp_id r n k

/-- **Composed target maps give composed actual kernel maps.**
For `g : Z ⟶ T` and `h : T ⟶ U`, \(K(h\circ g)=K(h)\circ K(g)\).

Source: derived here.
-/
theorem sourceKernelCoefficient_comp (g : Z ⟶ T) (h : T ⟶ U) :
    sourceKernelCoefficient r n (g ≫ h) =
      (sourceKernelCoefficient r n h).comp (sourceKernelCoefficient r n g) := by
  apply AddMonoidHom.ext
  intro k
  apply Subtype.ext
  change k.val.comp (mk₀ (g ≫ h)) (add_zero n) =
    (k.val.comp (mk₀ g) (add_zero n)).comp (mk₀ h) (add_zero n)
  rw [← mk₀_comp_mk₀]
  exact (comp_assoc_of_third_deg_zero k.val (mk₀ g) (mk₀ h) (add_zero n)).symm

/-- **The actual source kernel is an additive target functor.**
For `r` and `n`, its object at `Z` is the native additive group \(\ker R_n(Z)\).

Source: derived here.
-/
def sourceKernelFunctor : C ⥤ AddCommGrpCat.{w} where
  obj Z := AddCommGrpCat.of (sourceKernel r n Z)
  map g := AddCommGrpCat.ofHom (sourceKernelCoefficient r n g)
  map_id Z := by
    apply AddCommGrpCat.hom_ext
    exact sourceKernelCoefficient_id r n
  map_comp g h := by
    apply AddCommGrpCat.hom_ext
    exact sourceKernelCoefficient_comp r n g h

/-- **The original kernel target functor preserves addition.**
For `g,h : Z ⟶ T`, its map at \(g+h\) is the sum of the two actual kernel maps.

Source: derived here.
-/
instance sourceKernelFunctor_additive : (sourceKernelFunctor r n).Additive where
  map_add := fun {Z T} {g h} => by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro k
    apply Subtype.ext
    change k.val.comp (mk₀ (g + h)) (add_zero n) =
      k.val.comp (mk₀ g) (add_zero n) + k.val.comp (mk₀ h) (add_zero n)
    rw [mk₀_add, comp_add]

/-- **An independently chosen target coefficient ring acts on the actual kernel.**
For a ring `B` and \(\rho:B\to End(Z)\), use the existing functorial End map of
the actual additive kernel functor, followed by \(\rho\).

Source: derived here.
-/
def sourceKernelCoefficientRingHom {B : Type uB} [Ring B] (Z : C)
    (ρ : B →+* End Z) : B →+* End ((sourceKernelFunctor r n).obj Z) :=
  ((sourceKernelFunctor r n).mapEndRingHom Z).comp ρ

/-- **The coefficient-ring reader is the original kernel morphism.**
For \(b\in B\), the action of \(\rho(b)\) is native postcomposition on \(\ker R_n(Z)\).

Source: derived here.
-/
@[simp]
theorem sourceKernelCoefficientRingHom_asHom {B : Type uB} [Ring B] (Z : C)
    (ρ : B →+* End Z) (b : B) :
    (sourceKernelCoefficientRingHom r n Z ρ b).asHom =
      AddCommGrpCat.ofHom (sourceKernelCoefficient r n (ρ b).asHom) := rfl

/-- **Coefficient-ring reindexing preserves the original kernel action.**
For rings `A`, `B`, \(\chi:A\to B\) and \(\rho:B\to End(Z)\),
the action attached to \(\rho\chi\) is the action of \(\rho\) precomposed with \(\chi\).

Source: derived here.
-/
theorem sourceKernelCoefficientRingHom_reindex {A : Type uA} [Ring A]
    {B : Type uB} [Ring B] (Z : C) (ρ : B →+* End Z) (χ : A →+* B) :
    sourceKernelCoefficientRingHom r n Z (ρ.comp χ) =
      (sourceKernelCoefficientRingHom r n Z ρ).comp χ := rfl

/-- **An original intertwining target map intertwines kernel coefficient actions.**
For \(\rho:B\to End(Z)\), \(\sigma:B\to End(T)\) and `g : Z ⟶ T` with
\(g\circ\rho(b)=\sigma(b)\circ g\), the same square holds on the actual kernels.

Source: derived here.
-/
theorem sourceKernelCoefficientRingHom_naturality {B : Type uB} [Ring B]
    (ρ : B →+* End Z) (σ : B →+* End T) (g : Z ⟶ T)
    (h : ∀ b : B, (ρ b).asHom ≫ g = g ≫ (σ b).asHom) (b : B) :
    (sourceKernelCoefficientRingHom r n Z ρ b).asHom ≫ (sourceKernelFunctor r n).map g =
      (sourceKernelFunctor r n).map g ≫
        (sourceKernelCoefficientRingHom r n T σ b).asHom := by
  change (sourceKernelFunctor r n).map (ρ b).asHom ≫ (sourceKernelFunctor r n).map g =
    (sourceKernelFunctor r n).map g ≫ (sourceKernelFunctor r n).map (σ b).asHom
  rw [← Functor.map_comp, ← Functor.map_comp, h b]

/-- **The original split chart is natural in every target morphism.**
For `α : Ext Y Z n` and `g : Z ⟶ T`,
\(\Theta(\alpha\smile[g])=(R\alpha\smile[g],K(g)(K\alpha))\).

Source: derived here.
-/
theorem sourceSplitEquiv_coefficient (α : Ext.{w} Y Z n) (g : Z ⟶ T) :
    sourceSplitEquiv r n T (((extFunctorObj Y n).map g).hom α) =
      (((extFunctorObj X n).map g).hom (sourceRestriction r n Z α),
        sourceKernelCoefficient r n g (sourceKernelPart r n Z α)) :=
  sourceSplitEquiv_comp r α (mk₀ g) (add_zero n)

/-- **The split chart intertwines an arbitrary target coefficient-ring action.**
For \(\rho:B\to End(Z)\), `b : B` and `α : Ext Y Z n`, the two coordinates
are the smaller native action of \(\rho(b)\) and the actual kernel action.

Source: derived here.
-/
theorem sourceSplitEquiv_coefficientRing {B : Type uB} [Ring B]
    (ρ : B →+* End Z) (b : B) (α : Ext.{w} Y Z n) :
    sourceSplitEquiv r n Z (((extFunctorObj Y n).map (ρ b).asHom).hom α) =
      (((extFunctorObj X n).map (ρ b).asHom).hom (sourceRestriction r n Z α),
        (sourceKernelCoefficientRingHom r n Z ρ b).asHom.hom
          (sourceKernelPart r n Z α)) :=
  sourceSplitEquiv_coefficient r n α (ρ b).asHom

end CategoryTheory.Abelian.Ext
