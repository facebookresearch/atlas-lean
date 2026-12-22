/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPersistentLayer
public import Mathlib.Algebra.Homology.ExactSequence

/-!
# The six-term exact sequence of inverse towers

Let `C` be an abelian category with countable products satisfying
`CountableAB4Star`, and let `I ⟶ B ⟶ D` be an actual short exact row of
inverse towers. Write `f : I ⟶ B`, `g : B ⟶ D`, and
\(P_T=\prod_{n\in\mathbb N}T_n\). The original Roos difference is
\(\Delta_T(a)_n=a_n-t_n(a_{n+1})\), and the existing sequential object is
\(\lim^1T=\operatorname{coker}\Delta_T\).

The existing native Roos snake datum and its connecting map `connecting`
give the exact sequence
\[
0\longrightarrow\lim I\xrightarrow{\lim f}\lim B
\xrightarrow{\lim g}\lim D\xrightarrow{\partial}\lim^1I
\xrightarrow{\lim^1f}\lim^1B\xrightarrow{\lim^1g}\lim^1D
\longrightarrow0.
\]
Here \(\partial\) is the original `connecting` map, and all other arrows
are the original `limMap` and `sequentialLimOneMap` maps. Native limit/kernel
charts identify these six objects with the existing snake sequence.

For a map \(\Phi:S\to T\) of short exact rows, the three limit maps and
three sequential lim¹ maps form a map \(E(\Phi):E(S)\to E(T)\) of these
sequences. Native snake naturality proves its connecting square. These
sequence maps preserve identities and composition. Object and morphism
universes of `C` are independent.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.ComposableArrows

universe u v

namespace CategoryTheory.Limits.SequentialPersistentLayer

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C]

local instance : HasLimitsOfShape ℕᵒᵖ C where
  has_limit T := hasLimit_of_sequential_product_and_kernel T

private theorem limitKernelMap_naturality {T U : ℕᵒᵖ ⥤ C} (η : T ⟶ U) :
    (sequentialLimitKernelIso T).hom ≫
        kernel.map (sequentialDifference T) (sequentialDifference U)
          (sequentialProductMap η) (sequentialProductMap η)
          (sequentialDifference_naturality η).symm =
      limMap η ≫ (sequentialLimitKernelIso U).hom := by
  apply (cancel_mono (kernel.ι (sequentialDifference U))).1
  simp only [Category.assoc, kernel.map, kernel.lift_ι,
    sequentialLimitKernelIso_hom_ι, sequentialLimitKernelIso_hom_ι_assoc,
    sequentialLimitToProduct_naturality]

/-- For an actual short exact row \(S=(I\xrightarrow f B\xrightarrow g D)\)
of inverse towers in an abelian category with exact countable products,
`sixTermSequence` is the diagram
\[
\lim I\xrightarrow{\lim f}\lim B\xrightarrow{\lim g}\lim D
\xrightarrow{\partial}\lim^1I\xrightarrow{\lim^1f}\lim^1B
\xrightarrow{\lim^1g}\lim^1D.
\]
The arrow \(\partial\) is the existing native Roos `connecting` map. -/
def sixTermSequence (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    ComposableArrows C 5 :=
  ComposableArrows.mk₅ (limMap S.f) (limMap S.g) (connecting S hS)
    (sequentialLimOneMap S.f) (sequentialLimOneMap S.g)

private def snakeSixTermIso (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    (roosSnake S hS).composableArrows ≅ sixTermSequence S hS :=
  ComposableArrows.isoMk₅ (sequentialLimitKernelIso S.X₁).symm
    (sequentialLimitKernelIso S.X₂).symm (sequentialLimitKernelIso S.X₃).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by
      simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
        Category.comp_id] using congrArg
        (fun a => (sequentialLimitKernelIso S.X₁).inv ≫ a ≫
          (sequentialLimitKernelIso S.X₂).inv) (limitKernelMap_naturality S.f))
    (by
      simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
        Category.comp_id] using congrArg
        (fun a => (sequentialLimitKernelIso S.X₂).inv ≫ a ≫
          (sequentialLimitKernelIso S.X₃).inv) (limitKernelMap_naturality S.g))
    (by simp only [connecting, Category.assoc, Iso.inv_hom_id_assoc, Category.comp_id])
    (by simp [sixTermSequence, roosSnake, limOneRow])
    (by simp [sixTermSequence, roosSnake, limOneRow])

/-- For an actual short exact inverse-tower row `S` in an abelian category
with exact countable products, the six original maps in `sixTermSequence S hS`
are exact at every intermediate object. The canonical charts
\(\lim T\cong\ker\Delta_T\) transport the native Roos snake exactness,
where \(\Delta_T\) is the original identity-minus-shift difference. -/
theorem sixTermSequence_exact (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    (sixTermSequence S hS).Exact :=
  ComposableArrows.exact_of_iso (snakeSixTermIso S hS) (roosSnake S hS).snake_lemma

/-- Let \(S=(I\xrightarrow f B\xrightarrow g D)\) be an actual short exact
row of inverse towers in an abelian category with exact countable products.
The original first map \(\lim f:\lim I\to\lim B\) is monic, by the
first endpoint of the same native Roos snake datum. -/
theorem sixTermSequence_first_mono (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    Mono (limMap S.f) := by
  letI : Mono (productRow S).f := (productRow_shortExact S hS).mono_f
  letI : Mono (kernelRow S).f := (roosSnake S hS).mono_L₀_f
  letI : Mono (limMap S.f ≫ (sequentialLimitKernelIso S.X₂).hom) := by
    rw [← limitKernelMap_naturality S.f]
    infer_instance
  exact mono_of_mono (limMap S.f) (sequentialLimitKernelIso S.X₂).hom

/-- Let \(S=(I\xrightarrow f B\xrightarrow g D)\) be an actual short exact
row of inverse towers in an abelian category with exact countable products.
The original final map \(\lim^1g:\lim^1B\to\lim^1D\) is epic, by the
last endpoint of the same native Roos snake datum. -/
theorem sixTermSequence_last_epi (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    Epi (sequentialLimOneMap S.g) := by
  letI : Epi (productRow S).g := (productRow_shortExact S hS).epi_g
  exact (roosSnake S hS).epi_L₃_g

/-- For a map \(\Phi:S\to T\) of short complexes of inverse towers in an
abelian category with exact countable products, write
\(P_X=\prod_n X_n\). The component maps \(P(\Phi_i)\), for
\(i=1,2,3\), give the map between the existing product rows. The two
original squares of \(\Phi\) give its row commutation equations. -/
def productRowMap {S T : ShortComplex (ℕᵒᵖ ⥤ C)} (φ : S ⟶ T) :
    productRow S ⟶ productRow T :=
  ShortComplex.homMk (sequentialProductMap φ.τ₁) (sequentialProductMap φ.τ₂)
    (sequentialProductMap φ.τ₃)
    (by rw [sequentialProductMap_comp, sequentialProductMap_comp, φ.comm₁₂])
    (by rw [sequentialProductMap_comp, sequentialProductMap_comp, φ.comm₂₃])

/-- For a map \(\Phi:S\to T\) of short complexes of inverse towers in an
abelian category with exact countable products, the original product maps
commute with the Roos differences \(\Delta_{S_i}\) and \(\Delta_{T_i}\).
Native `kernel.map` therefore gives the three maps
\(\ker\Delta_{S_i}\to\ker\Delta_{T_i}\), preserving their original
product inclusions and forming a map of the existing kernel rows. -/
def kernelRowMap {S T : ShortComplex (ℕᵒᵖ ⥤ C)} (φ : S ⟶ T) :
    kernelRow S ⟶ kernelRow T :=
  ShortComplex.homMk
    (kernel.map (sequentialDifference S.X₁) (sequentialDifference T.X₁)
      (sequentialProductMap φ.τ₁) (sequentialProductMap φ.τ₁)
      (sequentialDifference_naturality φ.τ₁).symm)
    (kernel.map (sequentialDifference S.X₂) (sequentialDifference T.X₂)
      (sequentialProductMap φ.τ₂) (sequentialProductMap φ.τ₂)
      (sequentialDifference_naturality φ.τ₂).symm)
    (kernel.map (sequentialDifference S.X₃) (sequentialDifference T.X₃)
      (sequentialProductMap φ.τ₃) (sequentialProductMap φ.τ₃)
      (sequentialDifference_naturality φ.τ₃).symm)
    (by
      apply (cancel_mono (kernel.ι (sequentialDifference T.X₂))).1
      simp only [kernelRow, Category.assoc, kernel.map, kernel.lift_ι,
        kernel.lift_ι_assoc, sequentialProductMap_comp, φ.comm₁₂])
    (by
      apply (cancel_mono (kernel.ι (sequentialDifference T.X₃))).1
      simp only [kernelRow, Category.assoc, kernel.map, kernel.lift_ι,
        kernel.lift_ι_assoc, sequentialProductMap_comp, φ.comm₂₃])

/-- For a map \(\Phi:S\to T\) of short complexes of inverse towers in an
abelian category with exact countable products, the original sequential
cokernel maps \(\lim^1\Phi_i:\lim^1S_i\to\lim^1T_i\), for
\(i=1,2,3\), form a map of the existing lim¹ rows. The original two
squares of \(\Phi\) supply the row commutation equations. -/
def limOneRowMap {S T : ShortComplex (ℕᵒᵖ ⥤ C)} (φ : S ⟶ T) :
    limOneRow S ⟶ limOneRow T :=
  ShortComplex.homMk (sequentialLimOneMap φ.τ₁) (sequentialLimOneMap φ.τ₂)
    (sequentialLimOneMap φ.τ₃)
    (by rw [← sequentialLimOneMap_comp, ← sequentialLimOneMap_comp, φ.comm₁₂])
    (by rw [← sequentialLimOneMap_comp, ← sequentialLimOneMap_comp, φ.comm₂₃])

/-- For an actual map \(\Phi:S\to T\) between short exact inverse-tower
rows in an abelian category with exact countable products, the original
product, difference-kernel and sequential-cokernel maps form a morphism
between the existing native Roos snake data. Their product projection and
quotient equations give its three vertical commutation squares. -/
def roosSnakeMap {S T : ShortComplex (ℕᵒᵖ ⥤ C)} (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) : roosSnake S hS ⟶ roosSnake T hT where
  f₀ := kernelRowMap φ
  f₁ := productRowMap φ
  f₂ := productRowMap φ
  f₃ := limOneRowMap φ
  comm₀₁ := by
    apply ShortComplex.hom_ext <;>
      simp only [kernelRowMap, productRowMap, kernelRowInclusion, ShortComplex.comp_τ₁,
        ShortComplex.comp_τ₂, ShortComplex.comp_τ₃, kernel.map, kernel.lift_ι]
  comm₁₂ := by
    apply ShortComplex.hom_ext
    · exact sequentialDifference_naturality φ.τ₁
    · exact sequentialDifference_naturality φ.τ₂
    · exact sequentialDifference_naturality φ.τ₃
  comm₂₃ := by
    apply ShortComplex.hom_ext
    · exact (sequentialLimOneπ_comp_map φ.τ₁).symm
    · exact (sequentialLimOneπ_comp_map φ.τ₂).symm
    · exact (sequentialLimOneπ_comp_map φ.τ₃).symm

/-- For a map \(\Phi:S\to T\) of actual short exact inverse-tower rows
in an abelian category with exact countable products, the existing native
connecting maps \(\partial_S:\lim S_3\to\lim^1S_1\) and
\(\partial_T:\lim T_3\to\lim^1T_1\) satisfy
\[
\partial_S\gg\lim^1\Phi_1=\lim\Phi_3\gg\partial_T.
\]
This is native snake naturality in the original limit/kernel charts. -/
@[reassoc]
theorem connecting_naturality {S T : ShortComplex (ℕᵒᵖ ⥤ C)} (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) :
    connecting S hS ≫ sequentialLimOneMap φ.τ₁ =
      limMap φ.τ₃ ≫ connecting T hT := by
  have h := ShortComplex.SnakeInput.naturality_δ (roosSnakeMap φ hS hT)
  have hK := limitKernelMap_naturality φ.τ₃
  change (roosSnake S hS).δ ≫ sequentialLimOneMap φ.τ₁ =
    (kernelRowMap φ).τ₃ ≫ (roosSnake T hT).δ at h
  calc
    _ = (sequentialLimitKernelIso S.X₃).hom ≫
        (roosSnake S hS).δ ≫ sequentialLimOneMap φ.τ₁ := by
      simp only [connecting, Category.assoc]
    _ = ((sequentialLimitKernelIso S.X₃).hom ≫ (kernelRowMap φ).τ₃) ≫
        (roosSnake T hT).δ := by rw [h, ← Category.assoc]
    _ = (limMap φ.τ₃ ≫ (sequentialLimitKernelIso T.X₃).hom) ≫
        (roosSnake T hT).δ := by rw [hK]
    _ = _ := by simp only [connecting, Category.assoc]

/-- For a map \(\Phi:S\to T\) of actual short exact inverse-tower rows
in an abelian category with exact countable products, `sixTermSequenceMap`
is the map \(E(\Phi):E(S)\to E(T)\) whose components are
\[
(\lim\Phi_1,\lim\Phi_2,\lim\Phi_3,
  \lim^1\Phi_1,\lim^1\Phi_2,\lim^1\Phi_3).
\]
The connecting square is `connecting_naturality`; the other four squares
are the original functorial limit and sequential lim¹ squares. -/
def sixTermSequenceMap {S T : ShortComplex (ℕᵒᵖ ⥤ C)} (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) :
    sixTermSequence S hS ⟶ sixTermSequence T hT :=
  ComposableArrows.homMk₅ (limMap φ.τ₁) (limMap φ.τ₂) (limMap φ.τ₃)
    (sequentialLimOneMap φ.τ₁) (sequentialLimOneMap φ.τ₂) (sequentialLimOneMap φ.τ₃)
    (by
      change limMap S.f ≫ limMap φ.τ₂ = limMap φ.τ₁ ≫ limMap T.f
      rw [← Functor.map_comp, ← Functor.map_comp, φ.comm₁₂])
    (by
      change limMap S.g ≫ limMap φ.τ₃ = limMap φ.τ₂ ≫ limMap T.g
      rw [← Functor.map_comp, ← Functor.map_comp, φ.comm₂₃])
    (connecting_naturality φ hS hT)
    (by
      change sequentialLimOneMap S.f ≫ sequentialLimOneMap φ.τ₂ =
        sequentialLimOneMap φ.τ₁ ≫ sequentialLimOneMap T.f
      rw [← sequentialLimOneMap_comp, ← sequentialLimOneMap_comp, φ.comm₁₂])
    (by
      change sequentialLimOneMap S.g ≫ sequentialLimOneMap φ.τ₃ =
        sequentialLimOneMap φ.τ₂ ≫ sequentialLimOneMap T.g
      rw [← sequentialLimOneMap_comp, ← sequentialLimOneMap_comp, φ.comm₂₃])

/-- For an actual short exact inverse-tower row `S` in an abelian category
with exact countable products, the sequence map of its identity row map
is the identity of the original six-term diagram:
\(E(\mathrm{id}_S)=\mathrm{id}_{E(S)}\). -/
@[simp]
theorem sixTermSequenceMap_id (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    sixTermSequenceMap (𝟙 S) hS hS = 𝟙 (sixTermSequence S hS) := by
  apply ComposableArrows.hom_ext₅ <;>
    simp [sixTermSequenceMap, Functor.map_id, sequentialLimOneMap_id]

/-- Let \(\Phi:S\to T\) and \(\Psi:T\to U\) be maps of actual short
exact inverse-tower rows in an abelian category with exact countable
products. The maps of the original six-term diagrams satisfy
\[
E(\Psi\circ\Phi)=E(\Psi)\circ E(\Phi).
\]
This follows componentwise from the original limit and sequential lim¹
composition laws. -/
theorem sixTermSequenceMap_comp {S T U : ShortComplex (ℕᵒᵖ ⥤ C)}
    (φ : S ⟶ T) (ψ : T ⟶ U) (hS : S.ShortExact) (hT : T.ShortExact) (hU : U.ShortExact) :
    sixTermSequenceMap (φ ≫ ψ) hS hU =
      sixTermSequenceMap φ hS hT ≫ sixTermSequenceMap ψ hT hU := by
  apply ComposableArrows.hom_ext₅ <;>
    simp [sixTermSequenceMap, Functor.map_comp, sequentialLimOneMap_comp]

end CategoryTheory.Limits.SequentialPersistentLayer
