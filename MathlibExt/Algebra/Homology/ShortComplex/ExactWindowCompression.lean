/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CyclicCompression
public import Mathlib.Algebra.Homology.ExactSequence

/-!
# Compression of graded exact windows

For a four-arrow complex `A₀ ⟶ A₁ ⟶ E ⟶ A₂ ⟶ A₃`, the canonical
compression is `cokernel(A₀ ⟶ A₁) ⟶ E ⟶ kernel(A₂ ⟶ A₃)`.
Exactness of the original three consecutive pairs makes it short exact.
The two outer maps and all five objects may be different, as occurs in
graded exact couples and interval triangles.

The construction is natural for native maps of composable arrows and for
arbitrary indexed diagrams of these windows. The cyclic specialization is
the original cyclic compression.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe u v uJ vJ

namespace CategoryTheory.ShortComplex.ExactWindowCompression

variable {C : Type u} [Category.{v} C] [Abelian C]
  (S : ComposableArrows C 4) (hS : S.IsComplex)

/-- Compress the native five-object window using the original first cokernel,
last kernel and two middle maps. -/
def compressed : ShortComplex C where
  X₁ := cokernel (S.map' 0 1)
  X₂ := S.obj' 2
  X₃ := kernel (S.map' 3 4)
  f := cokernel.desc (S.map' 0 1) (S.map' 1 2) (hS.zero 0)
  g := kernel.lift (S.map' 3 4) (S.map' 2 3) (hS.zero 2)
  zero := by
    apply (cancel_epi (cokernel.π (S.map' 0 1))).1
    apply (cancel_mono (kernel.ι (S.map' 3 4))).1
    simp only [Category.assoc, kernel.lift_ι, comp_zero, zero_comp]
    rw [← Category.assoc, cokernel.π_desc]
    exact hS.zero 1

/-- The compressed first map recovers the original second arrow after
precomposition by the first-arrow cokernel projection. -/
@[reassoc]
theorem π_comp_f : cokernel.π (S.map' 0 1) ≫ (compressed S hS).f = S.map' 1 2 :=
  cokernel.π_desc _ _ _

/-- The compressed second map recovers the original third arrow after
postcomposition by the last-arrow kernel inclusion. -/
@[reassoc]
theorem g_comp_ι : (compressed S hS).g ≫ kernel.ι (S.map' 3 4) = S.map' 2 3 :=
  kernel.lift_ι _ _ _

/-- Original exactness at all three interior objects gives short exactness
of the compressed window. -/
theorem shortExact (hE : S.Exact) : (compressed S hS).ShortExact := by
  letI : Mono (compressed S hS).f := (hE.exact 0).mono_cokernelDesc
  letI : Epi (compressed S hS).g := (hE.exact 2).epi_kernelLift
  have hz : cokernel.desc (S.map' 0 1) (S.map' 1 2) (hS.zero 0) ≫ S.map' 2 3 = 0 := by
    apply (cancel_epi (cokernel.π (S.map' 0 1))).1
    rw [← Category.assoc, cokernel.π_desc, comp_zero]
    exact hS.zero 1
  let L : ShortComplex C := ShortComplex.mk
    (cokernel.desc (S.map' 0 1) (S.map' 1 2) (hS.zero 0)) (S.map' 2 3) hz
  let a : hE.sc 1 ⟶ L :=
    { τ₁ := cokernel.π (S.map' 0 1)
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by
        change cokernel.π _ ≫ cokernel.desc _ _ _ = S.map' 1 2 ≫ 𝟙 _
        rw [cokernel.π_desc, Category.comp_id]
      comm₂₃ := by
        change 𝟙 _ ≫ S.map' 2 3 = S.map' 2 3 ≫ 𝟙 _
        simp only [Category.id_comp, Category.comp_id] }
  let b : compressed S hS ⟶ L :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := kernel.ι (S.map' 3 4)
      comm₁₂ := by
        change 𝟙 _ ≫ cokernel.desc _ _ _ = cokernel.desc _ _ _ ≫ 𝟙 _
        simp only [Category.id_comp, Category.comp_id]
      comm₂₃ := by
        change 𝟙 _ ≫ S.map' 2 3 = kernel.lift _ _ _ ≫ kernel.ι _
        rw [Category.id_comp, kernel.lift_ι] }
  have hL : L.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono a).mp (hE.exact 1)
  exact
    { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono b).mpr hL
      mono_f := inferInstance
      epi_g := inferInstance }

variable {S} {T : ComposableArrows C 4}

/-- A native window map induces the original middle component and the
kernel/cokernel maps with their four independent endpoint components. -/
def map (φ : S ⟶ T) (hS : S.IsComplex) (hT : T.IsComplex) :
    compressed S hS ⟶ compressed T hT where
  τ₁ := cokernel.map (S.map' 0 1) (T.map' 0 1) (app' φ 0) (app' φ 1)
    (naturality' φ 0 1)
  τ₂ := app' φ 2
  τ₃ := kernel.map (S.map' 3 4) (T.map' 3 4) (app' φ 3) (app' φ 4)
    (naturality' φ 3 4)
  comm₁₂ := by
    apply (cancel_epi (cokernel.π (S.map' 0 1))).1
    change cokernel.π _ ≫ (cokernel.map _ _ _ _ _ ≫ cokernel.desc _ _ _) =
      cokernel.π _ ≫ (cokernel.desc _ _ _ ≫ app' φ 2)
    calc
      _ = (app' φ 1 ≫ cokernel.π (T.map' 0 1)) ≫
          cokernel.desc (T.map' 0 1) (T.map' 1 2) (hT.zero 0) := by
        rw [← Category.assoc, cokernel.map, cokernel.π_desc]
      _ = app' φ 1 ≫ T.map' 1 2 := by rw [Category.assoc, cokernel.π_desc]
      _ = S.map' 1 2 ≫ app' φ 2 := (naturality' φ 1 2).symm
      _ = _ := by rw [← Category.assoc, cokernel.π_desc]
  comm₂₃ := by
    apply (cancel_mono (kernel.ι (T.map' 3 4))).1
    change (app' φ 2 ≫ kernel.lift _ _ _) ≫ kernel.ι _ =
      (kernel.lift _ _ _ ≫ kernel.map _ _ _ _ _) ≫ kernel.ι _
    calc
      _ = app' φ 2 ≫ T.map' 2 3 := by rw [Category.assoc, kernel.lift_ι]
      _ = S.map' 2 3 ≫ app' φ 3 := (naturality' φ 2 3).symm
      _ = _ := by
        rw [Category.assoc, kernel.map, kernel.lift_ι, ← Category.assoc, kernel.lift_ι]

/-- The left comparison retains the original first-arrow cokernel square. -/
@[reassoc]
theorem π_comp_map_τ₁ (φ : S ⟶ T) (hS : S.IsComplex) (hT : T.IsComplex) :
    cokernel.π (S.map' 0 1) ≫ (map φ hS hT).τ₁ = app' φ 1 ≫ cokernel.π (T.map' 0 1) :=
  cokernel.π_desc _ _ _

/-- The right comparison retains the original last-arrow kernel square. -/
@[reassoc]
theorem map_τ₃_comp_ι (φ : S ⟶ T) (hS : S.IsComplex) (hT : T.IsComplex) :
    (map φ hS hT).τ₃ ≫ kernel.ι (T.map' 3 4) = kernel.ι (S.map' 3 4) ≫ app' φ 3 :=
  kernel.lift_ι _ _ _

/-- Compression preserves identity maps of the original windows. -/
@[simp]
theorem map_id (hS : S.IsComplex) : map (𝟙 S) hS hS = 𝟙 (compressed S hS) := by
  apply ShortComplex.hom_ext
  · simpa only [map, app', NatTrans.id_app, ShortComplex.id_τ₁] using
      cokernel.map_id (S.map' 0 1) (𝟙 (S.obj' 0))
        (by simp only [Category.comp_id, Category.id_comp])
  · rfl
  · simpa only [map, app', NatTrans.id_app, ShortComplex.id_τ₃] using
      kernel.map_id (S.map' 3 4) (𝟙 (S.obj' 4))
        (by simp only [Category.comp_id, Category.id_comp])

/-- Compression preserves composition of native window maps. -/
@[reassoc]
theorem map_comp {U : ComposableArrows C 4} (φ : S ⟶ T) (ψ : T ⟶ U)
    (hS : S.IsComplex) (hT : T.IsComplex) (hU : U.IsComplex) :
    map φ hS hT ≫ map ψ hT hU = map (φ ≫ ψ) hS hU := by
  apply ShortComplex.hom_ext
  · apply (cancel_epi (cokernel.π (S.map' 0 1))).1
    rw [ShortComplex.comp_τ₁, π_comp_map_τ₁_assoc, π_comp_map_τ₁, π_comp_map_τ₁]
    simp only [app', NatTrans.comp_app, Category.assoc]
  · rfl
  · apply (cancel_mono (kernel.ι (U.map' 3 4))).1
    simp only [ShortComplex.comp_τ₃, Category.assoc, map_τ₃_comp_ι,
      map_τ₃_comp_ι_assoc, app', NatTrans.comp_app]

/-- Isomorphisms on the induced first cokernel and last kernel comparisons
force an isomorphism on the original middle graded component. -/
theorem isIso_middle_of_isIso_outer (φ : S ⟶ T) (hS : S.IsComplex) (hT : T.IsComplex)
    (hES : S.Exact) (hET : T.Exact)
    [IsIso (cokernel.map (S.map' 0 1) (T.map' 0 1)
      (app' φ 0) (app' φ 1) (naturality' φ 0 1))]
    [IsIso (kernel.map (S.map' 3 4) (T.map' 3 4)
      (app' φ 3) (app' φ 4) (naturality' φ 3 4))] : IsIso (app' φ 2) :=
  ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ (map φ hS hT)
    (shortExact S hS hES) (shortExact T hT hET)

/-- The four original surrounding component conditions give the middle
isomorphism through the native cokernel and kernel comparisons. -/
theorem isIso_middle_of_component_conditions (φ : S ⟶ T)
    (hS : S.IsComplex) (hT : T.IsComplex) (hES : S.Exact) (hET : T.Exact)
    [Epi (app' φ 0)] [IsIso (app' φ 1)] [IsIso (app' φ 3)] [Mono (app' φ 4)] :
    IsIso (app' φ 2) := by
  letI : IsIso (cokernel.map (S.map' 0 1) (T.map' 0 1)
      (app' φ 0) (app' φ 1) (naturality' φ 0 1)) := inferInstance
  letI : IsIso (kernel.map (S.map' 3 4) (T.map' 3 4)
      (app' φ 3) (app' φ 4) (naturality' φ 3 4)) := inferInstance
  exact isIso_middle_of_isIso_outer φ hS hT hES hET

/-- Compression is a functor on any indexed family of native complex windows. -/
def diagram {J : Type uJ} [Category.{vJ} J]
    (W : J ⥤ ComposableArrows C 4) (hW : ∀ j, (W.obj j).IsComplex) : J ⥤ ShortComplex C where
  obj j := compressed (W.obj j) (hW j)
  map f := map (W.map f) (hW _) (hW _)
  map_id j := by
    rw [W.map_id]
    exact map_id (hW j)
  map_comp f g := by
    rw [W.map_comp]
    exact (map_comp (W.map f) (W.map g) (hW _) (hW _) (hW _)).symm

/-- A transformation of indexed native windows gives their actual compressed
transformation, retaining all original graded endpoint maps. -/
def diagramMap {J : Type uJ} [Category.{vJ} J]
    {W V : J ⥤ ComposableArrows C 4} (α : W ⟶ V)
    (hW : ∀ j, (W.obj j).IsComplex) (hV : ∀ j, (V.obj j).IsComplex) :
    diagram W hW ⟶ diagram V hV where
  app j := map (α.app j) (hW j) (hV j)
  naturality f := by
    change map (W.map f) _ _ ≫ map (α.app _) _ _ =
      map (α.app _) _ _ ≫ map (V.map f) _ _
    rw [map_comp, map_comp, α.naturality]

/-- Compressed transformations retain identity maps of the original
indexed windows. -/
@[simp]
theorem diagramMap_id {J : Type uJ} [Category.{vJ} J]
    (W : J ⥤ ComposableArrows C 4) (hW : ∀ j, (W.obj j).IsComplex) :
    diagramMap (𝟙 W) hW hW = 𝟙 (diagram W hW) := by
  apply NatTrans.ext
  funext j
  exact map_id (hW j)

/-- Compressed transformations retain composition of the original
indexed window maps. -/
@[reassoc]
theorem diagramMap_comp {J : Type uJ} [Category.{vJ} J]
    {W V U : J ⥤ ComposableArrows C 4} (α : W ⟶ V) (β : V ⟶ U)
    (hW : ∀ j, (W.obj j).IsComplex) (hV : ∀ j, (V.obj j).IsComplex)
    (hU : ∀ j, (U.obj j).IsComplex) :
    diagramMap α hW hV ≫ diagramMap β hV hU = diagramMap (α ≫ β) hW hU := by
  apply NatTrans.ext
  funext j
  exact map_comp (α.app j) (β.app j) (hW j) (hV j) (hU j)

/-- Each original exact indexed window yields a short exact compressed row. -/
theorem diagram_shortExact {J : Type uJ} [Category.{vJ} J]
    (W : J ⥤ ComposableArrows C 4) (hW : ∀ j, (W.obj j).IsComplex)
    (hE : ∀ j, (W.obj j).Exact) (j : J) : ((diagram W hW).obj j).ShortExact :=
  shortExact (W.obj j) (hW j) (hE j)

/-- Extract and compress any original four-arrow window in a finite exact
sequence. Its graded position is the supplied starting index. -/
def atWindow {n : ℕ} (S : ComposableArrows C n) (hS : S.Exact)
    (a : ℕ) (ha : a + 4 ≤ n) : ShortComplex C :=
  compressed ((natAddLEFunctor ha).obj S)
    (natAddLEFunctor_obj_exact ha hS).toIsComplex

/-- Each extracted graded window is short exact by the native restriction
of the original sequence's exactness. -/
theorem atWindow_shortExact {n : ℕ} (S : ComposableArrows C n) (hS : S.Exact)
    (a : ℕ) (ha : a + 4 ≤ n) : (atWindow S hS a ha).ShortExact :=
  shortExact _ _ (natAddLEFunctor_obj_exact ha hS)

/-- A native map of finite exact sequences induces the actual compressed
map at any common graded window position. -/
def atWindowMap {n : ℕ} {S T : ComposableArrows C n} (φ : S ⟶ T)
    (hS : S.Exact) (hT : T.Exact) (a : ℕ) (ha : a + 4 ≤ n) :
    atWindow S hS a ha ⟶ atWindow T hT a ha :=
  map ((natAddLEFunctor ha).map φ)
    (natAddLEFunctor_obj_exact ha hS).toIsComplex
    (natAddLEFunctor_obj_exact ha hT).toIsComplex

/-- The cyclic data form a native four-arrow complex from their original
three zero compositions. -/
def cyclicIsComplex {D E : C} (i : D ⟶ D) (j : D ⟶ E) (k : E ⟶ D)
    (hij : i ≫ j = 0) (hjk : j ≫ k = 0) (hki : k ≫ i = 0) :
    (mk₄ i j k i).IsComplex where
  zero r hr := by
    have h : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases h with rfl | rfl | rfl
    · change i ≫ j = 0
      exact hij
    · change j ≫ k = 0
      exact hjk
    · change k ≫ i = 0
      exact hki

/-- When both outer arrows are the same endomorphism, the graded-window
compression is the original cyclic compression, with unchanged maps. -/
theorem compressed_cyclic_eq {D E : C} (i : D ⟶ D) (j : D ⟶ E) (k : E ⟶ D)
    (hij : i ≫ j = 0) (hjk : j ≫ k = 0) (hki : k ≫ i = 0) :
    compressed (mk₄ i j k i) (cyclicIsComplex i j k hij hjk hki) =
      CyclicCompression.compressed i j k hij hjk hki := rfl

end CategoryTheory.ShortComplex.ExactWindowCompression
