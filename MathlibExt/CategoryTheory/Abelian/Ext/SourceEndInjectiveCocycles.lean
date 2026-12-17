/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceEndModule
public import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# **Source-linear cocycle projections on actual injective resolutions**

Let $C$ be abelian with Ext in its hom-set universe, $I$ an actual injective
resolution of $Y$, and $X\in C$. The native functor `preadditiveCoyonedaObj X`
gives the groups $\operatorname{Hom}(X,I^n)$ their modules over
$(\operatorname{End}X)^{\mathrm{op}}$. Its actual differential is linear, so its
kernel gives the same module on the original cocycle subgroup $Z_X^n(I)$.

The original cocycle-to-Ext projection is linear for the intrinsic source
module. Native Ext cocycle surjectivity makes this actual projection
epimorphic; in positive degrees its kernel is exactly the native group of
boundaries from the preceding degree. An actual augmented map $\phi:I\to J$
gives source-linear cocycle maps and retains the original Ext target map.
Neither compatible representatives nor any projection outcome is supplied.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Abelian.Ext.SourceEnd

open CategoryTheory.DerivedCoyoneda

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{v} C]
variable (X : C) {Y : C} (I : InjectiveResolution Y) (n : ℕ)

/-- **Actual source module on injective cocycles.**
Let $C$ be abelian with Ext in its hom-set universe, $I$ an actual injective resolution of $Y$,
$X\in C$ and $n\in\mathbb N$. Put $R_X=(\operatorname{End}X)^{\mathrm{op}}$ and
$Z_X^n(I)=\{c:X\to I^n\mid c\,;d_I^n=0\}$.

 In the abelian category
$C$ above, the original subgroup $Z_X^n(I)$ is the kernel of the actual linear
differential of native module-valued Coyoneda. It inherits the source module
without changing its underlying cocycles.

Source: derived here. -/
def cycleModule : Module (End X)ᵐᵒᵖ (cocyclesObj X I n) := by
  change Module (End X)ᵐᵒᵖ
    (LinearMap.ker (((preadditiveCoyonedaObj X).map (I.cocomplex.d n (n + 1))).hom))
  infer_instance

/-- **Actual module-valued cocycle object.**
Let $C$ be abelian with Ext in its hom-set universe, $I$ an actual injective resolution of $Y$,
$X\in C$ and $n\in\mathbb N$. Put $R_X=(\operatorname{End}X)^{\mathrm{op}}$ and
$Z_X^n(I)=\{c:X\to I^n\mid c\,;d_I^n=0\}$.

 Bundle the original
$Z_X^n(I)$ with the native kernel module over $(\operatorname{End}X)^{\mathrm{op}}$.

Source: derived here. -/
def cycleObject : ModuleCat.{v} (End X)ᵐᵒᵖ := by
  letI := cycleModule X I n
  exact ModuleCat.of (End X)ᵐᵒᵖ (cocyclesObj X I n)

/-- **Original source-linear cocycle projection.**
Let $C$ be abelian with Ext in its hom-set universe, $I$ an actual injective resolution of $Y$,
$X\in C$ and $n\in\mathbb N$. Put $R_X=(\operatorname{End}X)^{\mathrm{op}}$ and
$Z_X^n(I)=\{c:X\to I^n\mid c\,;d_I^n=0\}$.

 For the actual resolution
$I$, the original native map $c\mapsto\operatorname{ExtMk}_I(c)$ is linear
from the actual cocycle module to the intrinsic Ext source module.

Source: derived here. -/
def cycleProjection : cycleObject X I n ⟶ object X n Y := by
  letI := cycleModule X I n
  letI := module X Y n
  exact ModuleCat.ofHom
    { toFun := fun c => I.extMk c.val (n + 1) rfl c.property
      map_add' := fun c c' => (cocycleToExt X I n).hom.map_add c c'
      map_smul' := fun r c => by
        have hc : c.val ≫ I.cocomplex.d n (n + 1) = 0 := c.property
        change I.extMk (r.unop.asHom ≫ c.val) (n + 1) rfl _ =
          act X Y n r (I.extMk c.val (n + 1) rfl hc)
        exact (I.mk₀_comp_extMk c.val (n + 1) rfl hc r.unop.asHom).symm }

/-- **Actual projection value.**
Let $C$ be abelian with Ext in its hom-set universe, $I$ an actual injective resolution of $Y$,
$X\in C$ and $n\in\mathbb N$. Put $R_X=(\operatorname{End}X)^{\mathrm{op}}$ and
$Z_X^n(I)=\{c:X\to I^n\mid c\,;d_I^n=0\}$.

 The source-linear projection of a cocycle
$c\in Z_X^n(I)$ remains its native Ext class on the original resolution.

Source: derived here. -/
@[simp]
theorem cycleProjection_apply (c : cocyclesObj X I n) :
    cycleProjection X I n c = I.extMk c.val (n + 1) rfl c.property := rfl

/-- **Earned cocycle lift of every native Ext class.**
Let $C$ be abelian with Ext in its hom-set universe, $I$ an actual injective resolution of $Y$,
$X\in C$ and $n\in\mathbb N$. Put $R_X=(\operatorname{End}X)^{\mathrm{op}}$ and
$Z_X^n(I)=\{c:X\to I^n\mid c\,;d_I^n=0\}$.

 For the actual $I$
and every $\alpha\in\operatorname{Ext}^n(X,Y)$, native Ext cocycle surjectivity
provides an actual $c\in Z_X^n(I)$ with the original projection equal to $\alpha$.

Source: derived here. -/
theorem cycleProjection_surjective : Function.Surjective (cycleProjection X I n) := by
  intro α
  obtain ⟨f, hf, hα⟩ := I.extMk_surjective α (n + 1) rfl
  exact ⟨⟨f, hf⟩, hα⟩

/-- **Actual source-linear projection is epimorphic.**
Let $C$ be abelian with Ext in its hom-set universe, $I$ an actual injective resolution of $Y$,
$X\in C$ and $n\in\mathbb N$. Put $R_X=(\operatorname{End}X)^{\mathrm{op}}$ and
$Z_X^n(I)=\{c:X\to I^n\mid c\,;d_I^n=0\}$.

 The original
cocycle projection is an epimorphism of modules, earned from native Ext lifts.

Source: derived here. -/
instance : Epi (cycleProjection X I n) :=
  (ModuleCat.epi_iff_surjective _).mpr (cycleProjection_surjective X I n)

/-- **Actual positive-degree projection kernel.**
Let $C$ be abelian with Ext in its hom-set universe, $I$ an actual injective resolution of $Y$,
$X\in C$ and $n\in\mathbb N$. Put $R_X=(\operatorname{End}X)^{\mathrm{op}}$ and
$Z_X^n(I)=\{c:X\to I^n\mid c\,;d_I^n=0\}$.

 If $p+1=n$, a cocycle
$c$ maps to zero exactly when it is the original boundary
$t\,;d_I^{p,n}$ of an actual map $t:X\to I^p$.

Source: derived here. -/
theorem cycleProjection_eq_zero_iff (p : ℕ) (hp : p + 1 = n) (c : cocyclesObj X I n) :
    cycleProjection X I n c = 0 ↔
      ∃ (t : X ⟶ I.cocomplex.X p), t ≫ I.cocomplex.d p n = c.val :=
  I.extMk_eq_zero_iff c.val (n + 1) rfl c.property p hp

variable {I} {Y' : C} {J : InjectiveResolution Y'} {f : Y ⟶ Y'}

/-- **Actual source-linear cocycle map of an augmentation.**
Let $C$ be abelian with Ext in its hom-set universe, $I$ an actual injective resolution of $Y$,
$X\in C$ and $n\in\mathbb N$. Put $R_X=(\operatorname{End}X)^{\mathrm{op}}$ and
$Z_X^n(I)=\{c:X\to I^n\mid c\,;d_I^n=0\}$.

 For an actual
augmented $\phi:I\to J$ over $f:Y\to Y'$, postcomposition by $\phi^n$ gives
the original cocycle map, linear for the fixed source ring.

Source: derived here. -/
def cycleMap (φ : InjectiveResolution.Hom I J f) : cycleObject X I n ⟶ cycleObject X J n := by
  letI := cycleModule X I n
  letI := cycleModule X J n
  exact ModuleCat.ofHom
    { toFun := fun c => ⟨c.val ≫ φ.hom.f n, by
        have hc : c.val ≫ I.cocomplex.d n (n + 1) = 0 := c.property
        change (c.val ≫ φ.hom.f n) ≫ J.cocomplex.d n (n + 1) = 0
        rw [Category.assoc, φ.hom.comm, ← Category.assoc, hc, CategoryTheory.Limits.zero_comp]⟩
      map_add' := fun c c' => by
        apply Subtype.ext
        exact CategoryTheory.Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun r c => by
        apply Subtype.ext
        exact Category.assoc _ _ _ }

/-- **Original augmented cocycle value.**
Let $C$ be abelian with Ext in its hom-set universe, $I$ an actual injective resolution of $Y$,
$X\in C$ and $n\in\mathbb N$. Put $R_X=(\operatorname{End}X)^{\mathrm{op}}$ and
$Z_X^n(I)=\{c:X\to I^n\mid c\,;d_I^n=0\}$.

 For the actual $\phi$ and $c$,
the source-linear cocycle map has underlying morphism $c\,;\phi^n$.

Source: derived here. -/
@[simp]
theorem cycleMap_val (φ : InjectiveResolution.Hom I J f) (c : cocyclesObj X I n) :
    (cycleMap X n φ c).val = c.val ≫ φ.hom.f n := rfl

/-- **Original Ext target square.**
Let $C$ be abelian with Ext in its hom-set universe, $I$ an actual injective resolution of $Y$,
$X\in C$ and $n\in\mathbb N$. Put $R_X=(\operatorname{End}X)^{\mathrm{op}}$ and
$Z_X^n(I)=\{c:X\to I^n\mid c\,;d_I^n=0\}$.

 For the actual augmented map $\phi$,
the two original source-linear projections retain the native Ext map of
$f:Y\to Y'$ without a supplied compatibility premise.

Source: derived here. -/
@[reassoc]
theorem cycleProjection_naturality (φ : InjectiveResolution.Hom I J f) :
    cycleMap X n φ ≫ cycleProjection X J n = cycleProjection X I n ≫ (functor X n).map f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  have hc : c.val ≫ I.cocomplex.d n (n + 1) = 0 := c.property
  change J.extMk (c.val ≫ φ.hom.f n) (n + 1) rfl _ =
    (I.extMk c.val (n + 1) rfl hc).comp (Ext.mk₀ f) (add_zero n)
  exact (I.extMk_comp_mk₀ c.val (n + 1) rfl hc φ).symm

end CategoryTheory.Abelian.Ext.SourceEnd
