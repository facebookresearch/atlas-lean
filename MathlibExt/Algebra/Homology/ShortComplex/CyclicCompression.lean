/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Kernel and cokernel compression of a cyclic exact triple

For `i : D ⟶ D`, `j : D ⟶ E` and `k : E ⟶ D`, the three consecutive
exact pairs give a canonical short exact sequence
`cokernel i ⟶ E ⟶ kernel i`. Its maps are the cokernel descent of `j`
and the kernel lift of `k`.

Maps of the cyclic data induce maps of these short exact sequences through
the original kernel and cokernel maps. The induced outer comparisons detect
invertibility of the middle comparison by the short five lemma.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ShortComplex.CyclicCompression

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D E : C} (i : D ⟶ D) (j : D ⟶ E) (k : E ⟶ D)
  (hij : i ≫ j = 0) (hjk : j ≫ k = 0) (hki : k ≫ i = 0)

/-- The cyclic maps descend and lift to a native short complex with outer
objects the cokernel and kernel of the original endomorphism. -/
def compressed : ShortComplex C where
  X₁ := cokernel i
  X₂ := E
  X₃ := kernel i
  f := cokernel.desc i j hij
  g := kernel.lift i k hki
  zero := by
    apply (cancel_epi (cokernel.π i)).1
    apply (cancel_mono (kernel.ι i)).1
    simp only [Category.assoc, kernel.lift_ι, comp_zero, zero_comp]
    rw [← Category.assoc, cokernel.π_desc]
    exact hjk

/-- Precomposition by the original cokernel projection recovers `j`. -/
@[reassoc]
theorem π_comp_f : cokernel.π i ≫ (compressed i j k hij hjk hki).f = j :=
  cokernel.π_desc i j hij

/-- Postcomposition by the original kernel inclusion recovers `k`. -/
@[reassoc]
theorem g_comp_ι : (compressed i j k hij hjk hki).g ≫ kernel.ι i = k :=
  kernel.lift_ι i k hki

/-- Exactness of the three original consecutive pairs makes the canonical
compressed short complex short exact. -/
theorem shortExact
    (h₁ : (ShortComplex.mk i j hij).Exact)
    (h₂ : (ShortComplex.mk j k hjk).Exact)
    (h₃ : (ShortComplex.mk k i hki).Exact) :
    (compressed i j k hij hjk hki).ShortExact := by
  letI : Mono (compressed i j k hij hjk hki).f := h₁.mono_cokernelDesc
  letI : Epi (compressed i j k hij hjk hki).g := h₃.epi_kernelLift
  have hz : cokernel.desc i j hij ≫ k = 0 := by
    apply (cancel_epi (cokernel.π i)).1
    rw [← Category.assoc, cokernel.π_desc, comp_zero]
    exact hjk
  let L : ShortComplex C := ShortComplex.mk (cokernel.desc i j hij) k hz
  let a : ShortComplex.mk j k hjk ⟶ L :=
    { τ₁ := cokernel.π i
      τ₂ := 𝟙 E
      τ₃ := 𝟙 D
      comm₁₂ := by
        change cokernel.π i ≫ cokernel.desc i j hij = j ≫ 𝟙 E
        rw [cokernel.π_desc, Category.comp_id]
      comm₂₃ := by
        change 𝟙 E ≫ k = k ≫ 𝟙 D
        simp only [Category.id_comp, Category.comp_id] }
  let b : compressed i j k hij hjk hki ⟶ L :=
    { τ₁ := 𝟙 (cokernel i)
      τ₂ := 𝟙 E
      τ₃ := kernel.ι i
      comm₁₂ := by
        change 𝟙 _ ≫ cokernel.desc i j hij = cokernel.desc i j hij ≫ 𝟙 E
        simp only [Category.id_comp, Category.comp_id]
      comm₂₃ := by
        change 𝟙 E ≫ k = kernel.lift i k hki ≫ kernel.ι i
        rw [Category.id_comp, kernel.lift_ι] }
  have hL : L.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono a).mp h₂
  exact
    { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono b).mpr hL
      mono_f := inferInstance
      epi_g := inferInstance }

variable {D' E' : C} (i' : D' ⟶ D') (j' : D' ⟶ E') (k' : E' ⟶ D')
  (hij' : i' ≫ j' = 0) (hjk' : j' ≫ k' = 0) (hki' : k' ≫ i' = 0)
  (α : D ⟶ D') (β : E ⟶ E')
  (hi : i ≫ α = α ≫ i') (hj : j ≫ β = α ≫ j') (hk : k ≫ α = β ≫ k')

/-- A commuting map of the cyclic data induces the original middle map and
the canonical maps on the two outer kernel and cokernel objects. -/
def map : compressed i j k hij hjk hki ⟶ compressed i' j' k' hij' hjk' hki' where
  τ₁ := cokernel.map i i' α α hi
  τ₂ := β
  τ₃ := kernel.map i i' α α hi
  comm₁₂ := by
    change cokernel.map i i' α α hi ≫ cokernel.desc i' j' hij' =
      cokernel.desc i j hij ≫ β
    apply (cancel_epi (cokernel.π i)).1
    calc
      _ = (α ≫ cokernel.π i') ≫ cokernel.desc i' j' hij' := by
        rw [← Category.assoc, cokernel.map, cokernel.π_desc]
      _ = α ≫ j' := by rw [Category.assoc, cokernel.π_desc]
      _ = j ≫ β := hj.symm
      _ = _ := by rw [← Category.assoc, cokernel.π_desc]
  comm₂₃ := by
    change β ≫ kernel.lift i' k' hki' =
      kernel.lift i k hki ≫ kernel.map i i' α α hi
    apply (cancel_mono (kernel.ι i')).1
    calc
      _ = β ≫ k' := by rw [Category.assoc, kernel.lift_ι]
      _ = k ≫ α := hk.symm
      _ = _ := by
        rw [Category.assoc, kernel.map, kernel.lift_ι, ← Category.assoc, kernel.lift_ι]

/-- The left comparison retains the original cokernel-projection square. -/
@[reassoc]
theorem π_comp_map_τ₁ :
    cokernel.π i ≫ (map i j k hij hjk hki i' j' k' hij' hjk' hki' α β hi hj hk).τ₁ =
      α ≫ cokernel.π i' :=
  cokernel.π_desc _ _ _

/-- The right comparison retains the original kernel-inclusion square. -/
@[reassoc]
theorem map_τ₃_comp_ι :
    (map i j k hij hjk hki i' j' k' hij' hjk' hki' α β hi hj hk).τ₃ ≫ kernel.ι i' =
      kernel.ι i ≫ α :=
  kernel.lift_ι _ _ _

/-- The induced compressed comparison preserves the identity cyclic map. -/
@[simp]
theorem map_id : map i j k hij hjk hki i j k hij hjk hki (𝟙 D) (𝟙 E)
    (by simp only [Category.comp_id, Category.id_comp])
    (by simp only [Category.comp_id, Category.id_comp])
    (by simp only [Category.comp_id, Category.id_comp]) = 𝟙 (compressed i j k hij hjk hki) := by
  apply ShortComplex.hom_ext
  · simpa only [map, ShortComplex.id_τ₁] using
      cokernel.map_id i (𝟙 D) (by simp only [Category.comp_id, Category.id_comp])
  · rfl
  · simpa only [map, ShortComplex.id_τ₃] using
      kernel.map_id i (𝟙 D) (by simp only [Category.comp_id, Category.id_comp])

variable {D'' E'' : C} (i'' : D'' ⟶ D'') (j'' : D'' ⟶ E'') (k'' : E'' ⟶ D'')
  (hij'' : i'' ≫ j'' = 0) (hjk'' : j'' ≫ k'' = 0) (hki'' : k'' ≫ i'' = 0)
  (α' : D' ⟶ D'') (β' : E' ⟶ E'')
  (hi' : i' ≫ α' = α' ≫ i'') (hj' : j' ≫ β' = α' ≫ j'') (hk' : k' ≫ α' = β' ≫ k'')

/-- Composing the original cyclic maps composes their canonical compressed
maps; the composite commuting equations are consequences of the original ones. -/
@[reassoc]
theorem map_comp :
    map i j k hij hjk hki i' j' k' hij' hjk' hki' α β hi hj hk ≫
      map i' j' k' hij' hjk' hki' i'' j'' k'' hij'' hjk'' hki'' α' β' hi' hj' hk' =
    map i j k hij hjk hki i'' j'' k'' hij'' hjk'' hki'' (α ≫ α') (β ≫ β')
      (by
        calc
          i ≫ (α ≫ α') = α ≫ (i' ≫ α') := by rw [← Category.assoc, hi, Category.assoc]
          _ = α ≫ (α' ≫ i'') := by rw [hi']
          _ = (α ≫ α') ≫ i'' := (Category.assoc _ _ _).symm)
      (by
        calc
          j ≫ (β ≫ β') = α ≫ (j' ≫ β') := by rw [← Category.assoc, hj, Category.assoc]
          _ = α ≫ (α' ≫ j'') := by rw [hj']
          _ = (α ≫ α') ≫ j'' := (Category.assoc _ _ _).symm)
      (by
        calc
          k ≫ (α ≫ α') = β ≫ (k' ≫ α') := by rw [← Category.assoc, hk, Category.assoc]
          _ = β ≫ (β' ≫ k'') := by rw [hk']
          _ = (β ≫ β') ≫ k'' := (Category.assoc _ _ _).symm) := by
  apply ShortComplex.hom_ext
  · apply (cancel_epi (cokernel.π i)).1
    rw [ShortComplex.comp_τ₁, π_comp_map_τ₁_assoc, π_comp_map_τ₁,
      π_comp_map_τ₁, Category.assoc]
  · rfl
  · apply (cancel_mono (kernel.ι i'')).1
    simp only [ShortComplex.comp_τ₃, Category.assoc,
      map_τ₃_comp_ι, map_τ₃_comp_ι_assoc]

/-- For exact cyclic triples, invertibility of the induced cokernel and
kernel comparisons forces invertibility of the original middle comparison. -/
theorem isIso_middle_of_isIso_outer
    (h₁ : (ShortComplex.mk i j hij).Exact)
    (h₂ : (ShortComplex.mk j k hjk).Exact)
    (h₃ : (ShortComplex.mk k i hki).Exact)
    (h₁' : (ShortComplex.mk i' j' hij').Exact)
    (h₂' : (ShortComplex.mk j' k' hjk').Exact)
    (h₃' : (ShortComplex.mk k' i' hki').Exact)
    [IsIso (cokernel.map i i' α α hi)] [IsIso (kernel.map i i' α α hi)] : IsIso β :=
  ShortComplex.isIso₂_of_shortExact_of_isIso₁₃
    (map i j k hij hjk hki i' j' k' hij' hjk' hki' α β hi hj hk)
    (shortExact i j k hij hjk hki h₁ h₂ h₃)
    (shortExact i' j' k' hij' hjk' hki' h₁' h₂' h₃')

/-- An invertible comparison on the endomorphism object induces an invertible
comparison on the middle object of exact cyclic triples. -/
theorem isIso_middle_of_isIso_left
    (h₁ : (ShortComplex.mk i j hij).Exact)
    (h₂ : (ShortComplex.mk j k hjk).Exact)
    (h₃ : (ShortComplex.mk k i hki).Exact)
    (h₁' : (ShortComplex.mk i' j' hij').Exact)
    (h₂' : (ShortComplex.mk j' k' hjk').Exact)
    (h₃' : (ShortComplex.mk k' i' hki').Exact) [IsIso α] : IsIso β := by
  letI : IsIso (cokernel.map i i' α α hi) := inferInstance
  letI : IsIso (kernel.map i i' α α hi) := inferInstance
  exact isIso_middle_of_isIso_outer i j k hij hjk hki i' j' k' hij' hjk' hki'
    α β hi hj hk h₁ h₂ h₃ h₁' h₂' h₃'

end CategoryTheory.ShortComplex.CyclicCompression
