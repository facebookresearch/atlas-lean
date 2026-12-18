/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosSixTermNaturality
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# The kernel-tower obstruction to lifting through a sequential epimorphism

Let `g : T ⟶ U` be an epimorphism of inverse sequences in an abelian category.
The native kernel sequence `kernel g ⟶ T ⟶ U` is short exact. With countable
products, exactness of those products and inverse limits, its positive Roos
connecting map has source `limit U` and target `sequentialLimOne (kernel g)`.

The map on inverse limits is epi exactly when this connecting map is zero.
Its cokernel embeds canonically in the original Roos cokernel of the kernel
tower. Commutative squares of epimorphisms preserve both maps, without any
invertibility condition on the square.

For a projective test object, a map into `limit U` lifts to `limit T` exactly
when its obstruction vanishes. The positive product-primitive formula retains
the original limit inclusion and Roos quotient projection. No vanishing,
stabilization, derived-limit identification or limit-exactness hypothesis is
imposed on the sequences.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- In an abelian category, the native kernel complex of an epimorphism is short exact. -/
theorem kernelSequence_shortExact_of_epi {X Y : C} (g : X ⟶ Y) [Epi g] :
    (ShortComplex.kernelSequence g).ShortExact where
  exact := ShortComplex.kernelSequence_exact g
  mono_f := inferInstance
  epi_g := by
    change Epi g
    infer_instance

end CategoryTheory.ShortComplex

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The native kernel map and the original square give a map of kernel sequences. -/
private def nativeKernelSequenceMap {X Y X' Y' : C} {g : X ⟶ Y} {g' : X' ⟶ Y'}
    (a : X ⟶ X') (b : Y ⟶ Y') (h : g ≫ b = a ≫ g') :
    ShortComplex.kernelSequence g ⟶ ShortComplex.kernelSequence g' :=
  ShortComplex.homMk (kernel.map g g' a b h) a b
    (by simp only [kernel.map, kernel.lift_ι]) h.symm

variable [HasCountableProducts C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasLimitsOfShape ℕᵒᵖ C]

section Obstruction

variable {T U : ℕᵒᵖ ⥤ C} (g : T ⟶ U) [Epi g]

/-- The positive Roos boundary for the native short exact kernel sequence of `g`.
Its endpoints are the chosen inverse limit of `U` and the original Roos cokernel
of `kernel g`. -/
def sequentialEpiObstruction : limit U ⟶ sequentialLimOne (kernel g) :=
  sequentialRoosConnecting (ShortComplex.kernelSequence g)
    (ShortComplex.kernelSequence_shortExact_of_epi g)

/-- Every map that lifts through the original inverse-limit map has zero obstruction. -/
@[reassoc]
theorem sequentialLimitMap_epiObstruction :
    limMap g ≫ sequentialEpiObstruction g = 0 :=
  sequentialLimitMap_g_connecting (ShortComplex.kernelSequence g)
    (ShortComplex.kernelSequence_shortExact_of_epi g)

/-- The inverse-limit map of an epi transformation is epi exactly when the positive
boundary of its kernel sequence vanishes. Exact countable products supply the
native six-term sequence; no exactness of inverse limits is assumed. -/
theorem epi_limMap_iff_sequentialEpiObstruction_eq_zero :
    Epi (limMap g) ↔ sequentialEpiObstruction g = 0 :=
  (sequentialLimitConnectingShortComplex_exact (ShortComplex.kernelSequence g)
    (ShortComplex.kernelSequence_shortExact_of_epi g)).epi_f_iff

/-- The original inverse-limit row of the kernel sequence is short exact exactly
when the obstruction vanishes. Its first map is already mono and the row is
already exact by the native Roos sequence. -/
theorem sequentialKernelLimitRow_shortExact_iff :
    (sequentialLimitRow (ShortComplex.kernelSequence g)).ShortExact ↔
      sequentialEpiObstruction g = 0 := by
  constructor
  · intro h
    exact (epi_limMap_iff_sequentialEpiObstruction_eq_zero g).1 h.epi_g
  · intro h
    exact
      { mono_f := sequentialLimitMap_f_mono (ShortComplex.kernelSequence g)
          (ShortComplex.kernelSequence_shortExact_of_epi g)
        exact := sequentialLimitRow_exact (ShortComplex.kernelSequence g)
          (ShortComplex.kernelSequence_shortExact_of_epi g)
        epi_g := (epi_limMap_iff_sequentialEpiObstruction_eq_zero g).2 h }

/-- Vanishing of the original Roos cokernel of the kernel tower is sufficient for
the original inverse-limit map to be epi. This uses an actual zero-object
criterion, with no stabilization condition on either tower. -/
theorem epi_limMap_of_isZero_sequentialLimOne_kernel
    (hK : IsZero (sequentialLimOne (kernel g))) : Epi (limMap g) :=
  (epi_limMap_iff_sequentialEpiObstruction_eq_zero g).2 (hK.eq_of_tgt _ _)

/-- The same zero-object criterion gives a short exact original inverse-limit row. -/
theorem sequentialKernelLimitRow_shortExact_of_isZero
    (hK : IsZero (sequentialLimOne (kernel g))) :
    (sequentialLimitRow (ShortComplex.kernelSequence g)).ShortExact :=
  (sequentialKernelLimitRow_shortExact_iff g).2 (hK.eq_of_tgt _ _)

/-- The cokernel of the original inverse-limit map factors through the positive
boundary by the native cokernel universal property. -/
def sequentialEpiObstructionDesc :
    cokernel (limMap g) ⟶ sequentialLimOne (kernel g) :=
  cokernel.desc (limMap g) (sequentialEpiObstruction g)
    (sequentialLimitMap_epiObstruction g)

/-- The native quotient followed by the obstruction embedding is the original
positive boundary, retaining its actual source and quotient projection. -/
@[reassoc (attr := simp)]
theorem sequentialEpiObstructionDesc_π :
    cokernel.π (limMap g) ≫ sequentialEpiObstructionDesc g =
      sequentialEpiObstruction g :=
  cokernel.π_desc _ _ _

/-- The inverse-limit cokernel embeds in the original Roos cokernel of the kernel
tower. This is the exactness statement at the original positive boundary. -/
theorem sequentialEpiObstructionDesc_mono : Mono (sequentialEpiObstructionDesc g) :=
  ((sequentialLimitConnectingShortComplex (ShortComplex.kernelSequence g)
    (ShortComplex.kernelSequence_shortExact_of_epi g)).exact_iff_mono_cokernel_desc).1
      (sequentialLimitConnectingShortComplex_exact (ShortComplex.kernelSequence g)
        (ShortComplex.kernelSequence_shortExact_of_epi g))

/-- A map from a projective object into the chosen limit of `U` lifts to the chosen
limit of `T` exactly when its positive obstruction is zero. Projectivity is used
only for the sufficient direction, through the native exact-complex lift. -/
theorem sequentialEpi_limit_lift_iff {P : C} [Projective P] (x : P ⟶ limit U) :
    (∃ y : P ⟶ limit T, y ≫ limMap g = x) ↔
      x ≫ sequentialEpiObstruction g = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [Category.assoc, sequentialLimitMap_epiObstruction, comp_zero]
  · intro hx
    let h := sequentialLimitConnectingShortComplex_exact
      (ShortComplex.kernelSequence g) (ShortComplex.kernelSequence_shortExact_of_epi g)
    exact ⟨h.liftFromProjective x hx, h.liftFromProjective_comp x hx⟩

/-- A nonzero positive obstruction prevents a lift, for any test object. No
projectivity condition is needed to obstruct an existing lift. -/
theorem sequentialEpi_no_limit_lift {P : C} (x : P ⟶ limit U)
    (hx : x ≫ sequentialEpiObstruction g ≠ 0) :
    ¬ ∃ y : P ⟶ limit T, y ≫ limMap g = x := by
  rintro ⟨y, rfl⟩
  apply hx
  rw [Category.assoc, sequentialLimitMap_epiObstruction, comp_zero]

/-- If a product lift of a limit point has difference in the product image of the
native kernel inclusion, the original Roos quotient of that primitive is exactly
its positive obstruction. The two hypotheses are actual product-map equations. -/
@[reassoc]
theorem sequentialEpiObstruction_eq {P : C}
    (xU : P ⟶ limit U) (xT : P ⟶ sequentialProduct T)
    (xK : P ⟶ sequentialProduct (kernel g))
    (hT : xT ≫ sequentialProductMap g = xU ≫ sequentialLimitToProduct U)
    (hK : xK ≫ sequentialProductMap (kernel.ι g) = xT ≫ sequentialDifference T) :
    xU ≫ sequentialEpiObstruction g = xK ≫ sequentialLimOneπ (kernel g) :=
  sequentialRoosConnecting_eq (ShortComplex.kernelSequence g)
    (ShortComplex.kernelSequence_shortExact_of_epi g) xU xT xK hT hK

/-- Two actual product lifts and kernel primitives of the same inverse-limit point
have the same original Roos quotient class. The primitive is allowed to change;
its class is fixed by the positive boundary, without a selected lifting rule. -/
theorem sequentialEpiObstruction_primitive_independent {P : C}
    (xU : P ⟶ limit U) (xT yT : P ⟶ sequentialProduct T)
    (xK yK : P ⟶ sequentialProduct (kernel g))
    (hxT : xT ≫ sequentialProductMap g = xU ≫ sequentialLimitToProduct U)
    (hyT : yT ≫ sequentialProductMap g = xU ≫ sequentialLimitToProduct U)
    (hxK : xK ≫ sequentialProductMap (kernel.ι g) = xT ≫ sequentialDifference T)
    (hyK : yK ≫ sequentialProductMap (kernel.ι g) = yT ≫ sequentialDifference T) :
    xK ≫ sequentialLimOneπ (kernel g) = yK ≫ sequentialLimOneπ (kernel g) :=
  (sequentialEpiObstruction_eq g xU xT xK hxT hxK).symm.trans
    (sequentialEpiObstruction_eq g xU yT yK hyT hyK)

end Obstruction

section Naturality

variable {T U T' U' : ℕᵒᵖ ⥤ C} {g : T ⟶ U} {g' : T' ⟶ U'} [Epi g] [Epi g']

/-- A commutative square of epi transformations induces the canonical kernel map
and preserves the positive obstruction. Neither map in the square is required
to be mono, epi or invertible. -/
@[reassoc]
theorem sequentialEpiObstruction_naturality (a : T ⟶ T') (b : U ⟶ U')
    (h : g ≫ b = a ≫ g') :
    sequentialEpiObstruction g ≫ sequentialLimOneMap (kernel.map g g' a b h) =
      limMap b ≫ sequentialEpiObstruction g' :=
  sequentialRoosConnecting_naturality (nativeKernelSequenceMap a b h)
    (ShortComplex.kernelSequence_shortExact_of_epi g)
    (ShortComplex.kernelSequence_shortExact_of_epi g')

/-- The canonical cokernel map between the original inverse-limit maps preserves
their obstruction embeddings. Its square is earned by applying the native limit
functor to the original transformation square. -/
@[reassoc]
theorem sequentialEpiObstructionDesc_naturality (a : T ⟶ T') (b : U ⟶ U')
    (h : g ≫ b = a ≫ g') :
    cokernel.map (limMap g) (limMap g') (limMap a) (limMap b)
        (by
          change (lim (J := ℕᵒᵖ) (C := C)).map g ≫
              (lim (J := ℕᵒᵖ) (C := C)).map b =
            (lim (J := ℕᵒᵖ) (C := C)).map a ≫
              (lim (J := ℕᵒᵖ) (C := C)).map g'
          simpa only [Functor.map_comp] using
            congrArg (fun f : T ⟶ U' => (lim (J := ℕᵒᵖ) (C := C)).map f) h) ≫
        sequentialEpiObstructionDesc g' =
      sequentialEpiObstructionDesc g ≫ sequentialLimOneMap (kernel.map g g' a b h) := by
  apply (cancel_epi (cokernel.π (limMap g))).1
  have hlim : limMap g ≫ limMap b = limMap a ≫ limMap g' := by
    change (lim (J := ℕᵒᵖ) (C := C)).map g ≫
        (lim (J := ℕᵒᵖ) (C := C)).map b =
      (lim (J := ℕᵒᵖ) (C := C)).map a ≫
        (lim (J := ℕᵒᵖ) (C := C)).map g'
    simpa only [Functor.map_comp] using
      congrArg (fun f : T ⟶ U' => (lim (J := ℕᵒᵖ) (C := C)).map f) h
  have hdesc :
      (cokernel.π (limMap g) ≫
        cokernel.map (limMap g) (limMap g') (limMap a) (limMap b) hlim) ≫
          sequentialEpiObstructionDesc g' =
        (cokernel.π (limMap g) ≫ sequentialEpiObstructionDesc g) ≫
          sequentialLimOneMap (kernel.map g g' a b h) := by
    calc
      (cokernel.π (limMap g) ≫
          cokernel.map (limMap g) (limMap g') (limMap a) (limMap b) hlim) ≫
          sequentialEpiObstructionDesc g' =
        limMap b ≫ (cokernel.π (limMap g') ≫ sequentialEpiObstructionDesc g') := by
            rw [cokernel.map, cokernel.π_desc, Category.assoc]
      _ = limMap b ≫ sequentialEpiObstruction g' := by
        rw [sequentialEpiObstructionDesc_π]
      _ = sequentialEpiObstruction g ≫ sequentialLimOneMap (kernel.map g g' a b h) :=
        (sequentialEpiObstruction_naturality a b h).symm
      _ = (cokernel.π (limMap g) ≫ sequentialEpiObstructionDesc g) ≫
          sequentialLimOneMap (kernel.map g g' a b h) := by
        rw [sequentialEpiObstructionDesc_π]
  simpa only [Category.assoc] using hdesc

/-- Naturality preserves the original product-primitive obstruction reader.
A point and primitive in the first kernel sequence are transported by the
actual target-limit and kernel-cokernel maps of the original square. -/
@[reassoc]
theorem sequentialEpiObstruction_eq_naturality (a : T ⟶ T') (b : U ⟶ U')
    (h : g ≫ b = a ≫ g') {P : C}
    (xU : P ⟶ limit U) (xT : P ⟶ sequentialProduct T)
    (xK : P ⟶ sequentialProduct (kernel g))
    (hT : xT ≫ sequentialProductMap g = xU ≫ sequentialLimitToProduct U)
    (hK : xK ≫ sequentialProductMap (kernel.ι g) = xT ≫ sequentialDifference T) :
    (xU ≫ limMap b) ≫ sequentialEpiObstruction g' =
      (xK ≫ sequentialLimOneπ (kernel g)) ≫
        sequentialLimOneMap (kernel.map g g' a b h) := by
  rw [Category.assoc, ← sequentialEpiObstruction_naturality, ← Category.assoc,
    sequentialEpiObstruction_eq g xU xT xK hT hK]

end Naturality

end CategoryTheory.Limits
