/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Smooth Cartesian spaces

An object is a finite real dimension `n`, with carrier `EuclideanSpace ℝ (Fin n)`.
Morphisms are bundled `C^∞` maps. Products use sum dimensions and the two projections
of `EuclideanSpace.finAddEquivProd`; pairing uses its inverse. Dimension zero is terminal.

A smooth open embedding is an injective local `C^∞` diffeomorphism. Its set-theoretic
inverse is smooth on its open image, and any smooth map into that image has a unique
smooth lift. Positive-radius ball charts are the maps of
`OpenPartialHomeomorph.univBall`, with range the specified ball.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Set
open scoped ContDiff Manifold

namespace SyntheticDifferentialGeometry.Smooth

/-- A nominal finite-dimensional real Cartesian space, with carrier
`EuclideanSpace ℝ (Fin dimension)` and all bundled `C^∞` maps as morphisms. -/
@[ext]
structure CartesianSpace where
  /-- The nonnegative finite real dimension. -/
  dimension : ℕ
  deriving DecidableEq

namespace CartesianSpace

/-- The equivalence `CartesianSpace ≃ ℕ`, taking an object to its dimension and a
natural number `n` to `CartesianSpace.mk n`, with both inverse laws. -/
def dimensionEquiv : CartesianSpace ≃ ℕ where
  toFun := dimension
  invFun := mk
  left_inv X := by cases X; rfl
  right_inv _ := rfl

/-- The carrier of `X : CartesianSpace` is `EuclideanSpace ℝ (Fin X.dimension)`. -/
abbrev Carrier (X : CartesianSpace) := EuclideanSpace ℝ (Fin X.dimension)

/-- The numeral `n : CartesianSpace` denotes the object of dimension `n`. -/
instance (n : ℕ) : OfNat CartesianSpace n where
  ofNat := ⟨n⟩

/-- The Euclidean carrier of dimension zero is a subsingleton. -/
instance : Subsingleton (Carrier (0 : CartesianSpace)) := by
  change Subsingleton (EuclideanSpace ℝ (Fin 0))
  infer_instance

/-- Cartesian spaces form a small category: `Hom X Y` is the type of bundled
`C^∞` maps between their Euclidean carriers, identity is `ContMDiffMap.id`, and
`f ≫ g = g.comp f`. -/
instance : SmallCategory CartesianSpace where
  Hom X Y := ContMDiffMap 𝓘(ℝ, X.Carrier) 𝓘(ℝ, Y.Carrier) X.Carrier Y.Carrier ∞
  id _ := ContMDiffMap.id
  comp f g := g.comp f
  id_comp _ := by apply ContMDiffMap.ext; intro x; rfl
  comp_id _ := by apply ContMDiffMap.ext; intro x; rfl
  assoc _ _ _ := by apply ContMDiffMap.ext; intro x; rfl

/-- The concrete category of Cartesian spaces uses its Euclidean carriers and
the underlying functions of its bundled `C^∞` maps. Identity acts as the identity
function and `(f ≫ g) x = g (f x)`. -/
instance : ConcreteCategory.{0} CartesianSpace
    (fun X Y ↦ ContMDiffMap 𝓘(ℝ, X.Carrier) 𝓘(ℝ, Y.Carrier) X.Carrier Y.Carrier ∞) where
  hom f := f
  ofHom f := f
  hom_ofHom _ := rfl
  ofHom_hom _ := rfl
  id_apply _ := rfl
  comp_apply _ _ _ := rfl

/-- For `X Y : CartesianSpace` and `y : Y.Carrier`, the smooth map
`constant X Y y : X ⟶ Y` whose value at every point is `y`. -/
def constant (X Y : CartesianSpace) (y : Y.Carrier) : X ⟶ Y :=
  ContMDiffMap.const y

/-- For `X Y : CartesianSpace`, their chosen product object has dimension
`X.dimension + Y.dimension` and its corresponding sum-dimensional Euclidean carrier. -/
def product (X Y : CartesianSpace) : CartesianSpace :=
  ⟨X.dimension + Y.dimension⟩

/-- For `X Y : CartesianSpace`, the smooth first product projection
`product X Y ⟶ X`, given by `x ↦ (EuclideanSpace.finAddEquivProd x).1`. -/
def prodFst (X Y : CartesianSpace) : product X Y ⟶ X :=
  ⟨fun x ↦ (EuclideanSpace.finAddEquivProd x).1,
    (contDiff_fst.comp
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)
        (n := X.dimension) (m := Y.dimension)).contDiff).contMDiff⟩

/-- For `X Y : CartesianSpace`, the smooth second product projection
`product X Y ⟶ Y`, given by `x ↦ (EuclideanSpace.finAddEquivProd x).2`. -/
def prodSnd (X Y : CartesianSpace) : product X Y ⟶ Y :=
  ⟨fun x ↦ (EuclideanSpace.finAddEquivProd x).2,
    (contDiff_snd.comp
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)
        (n := X.dimension) (m := Y.dimension)).contDiff).contMDiff⟩

/-- For Cartesian spaces `T X Y` and smooth maps `f : T ⟶ X`, `g : T ⟶ Y`,
the smooth pairing `T ⟶ product X Y`, given by
`x ↦ EuclideanSpace.finAddEquivProd.symm (f x, g x)`. -/
def prodLift {T X Y : CartesianSpace} (f : T ⟶ X) (g : T ⟶ Y) :
    T ⟶ product X Y :=
  ⟨fun x ↦ EuclideanSpace.finAddEquivProd.symm (f x, g x),
    ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ)
      (n := X.dimension) (m := Y.dimension)).symm.contDiff.comp
      (f.contMDiff.contDiff.prodMk g.contMDiff.contDiff)).contMDiff⟩

/-- For smooth maps `f : T ⟶ X`, `g : T ⟶ Y` between Cartesian spaces,
`prodLift f g ≫ prodFst X Y = f`. -/
@[reassoc (attr := simp)]
lemma prodLift_fst {T X Y : CartesianSpace} (f : T ⟶ X) (g : T ⟶ Y) :
    prodLift f g ≫ prodFst X Y = f := by
  apply ContMDiffMap.ext
  intro x
  exact congrArg Prod.fst (EuclideanSpace.finAddEquivProd.apply_symm_apply (f x, g x))

/-- For smooth maps `f : T ⟶ X`, `g : T ⟶ Y` between Cartesian spaces,
`prodLift f g ≫ prodSnd X Y = g`. -/
@[reassoc (attr := simp)]
lemma prodLift_snd {T X Y : CartesianSpace} (f : T ⟶ X) (g : T ⟶ Y) :
    prodLift f g ≫ prodSnd X Y = g := by
  apply ContMDiffMap.ext
  intro x
  exact congrArg Prod.snd (EuclideanSpace.finAddEquivProd.apply_symm_apply (f x, g x))

/-- For Cartesian spaces `T X Y` and `f : T ⟶ product X Y`,
`prodLift (f ≫ prodFst X Y) (f ≫ prodSnd X Y) = f`. -/
@[simp]
lemma prodLift_eta {T X Y : CartesianSpace} (f : T ⟶ product X Y) :
    prodLift (f ≫ prodFst X Y) (f ≫ prodSnd X Y) = f := by
  apply ContMDiffMap.ext
  intro x
  exact EuclideanSpace.finAddEquivProd.symm_apply_apply (f x)

/-- For Cartesian spaces `R T X Y` and smooth maps `h : R ⟶ T`, `f : T ⟶ X`,
`g : T ⟶ Y`, `h ≫ prodLift f g = prodLift (h ≫ f) (h ≫ g)`. -/
@[reassoc]
lemma comp_prodLift {R T X Y : CartesianSpace} (h : R ⟶ T)
    (f : T ⟶ X) (g : T ⟶ Y) :
    h ≫ prodLift f g = prodLift (h ≫ f) (h ≫ g) := by
  apply ContMDiffMap.ext
  intro x
  rfl

/-- For `X Y : CartesianSpace`, the binary fan with vertex `product X Y` and
legs `prodFst X Y` and `prodSnd X Y`. -/
def productFan (X Y : CartesianSpace) : BinaryFan X Y :=
  BinaryFan.mk (prodFst X Y) (prodSnd X Y)

/-- For `X Y : CartesianSpace`, `productFan X Y` is limiting. The unique lift
from a binary fan `s` is `prodLift s.fst s.snd`, with both projection equations. -/
def productIsLimit (X Y : CartesianSpace) : IsLimit (productFan X Y) :=
  BinaryFan.isLimitMk (fun s ↦ prodLift s.fst s.snd)
    (fun s ↦ prodLift_fst s.fst s.snd)
    (fun s ↦ prodLift_snd s.fst s.snd)
    (fun s f hf hg ↦ by
      calc
        f = prodLift (f ≫ prodFst X Y) (f ≫ prodSnd X Y) := (prodLift_eta f).symm
        _ = prodLift s.fst s.snd := by rw [hf, hg])

/-- The dimension-zero Cartesian space is terminal. Its map from `X` is
`constant X 0 0`, and every `X ⟶ 0` equals that map. -/
def zeroIsTerminal : IsTerminal (0 : CartesianSpace) :=
  IsTerminal.ofUniqueHom (fun X ↦ constant X 0 0) (fun _ f ↦ by
    apply ContMDiffMap.ext
    intro x
    exact Subsingleton.elim (f x) 0)

/-- Cartesian spaces have a terminal object supplied by `zeroIsTerminal`. -/
instance : HasTerminal CartesianSpace := zeroIsTerminal.hasTerminal

/-- Cartesian spaces have binary products supplied by `productFan` and `productIsLimit`. -/
instance : HasBinaryProducts CartesianSpace :=
  @hasBinaryProducts_of_hasLimit_pair _ _ ⟨⟨_, productIsLimit _ _⟩⟩

/-- Cartesian spaces have finite products from their binary products and dimension zero. -/
instance : HasFiniteProducts CartesianSpace :=
  hasFiniteProducts_of_has_binary_and_terminal

/-- For Cartesian spaces `X Y` and a smooth map `f : X ⟶ Y`, the conjunction
`Function.Injective f ∧ IsLocalDiffeomorph 𝓘(ℝ, X.Carrier) 𝓘(ℝ, Y.Carrier) ∞ f`.
Thus `f` has smooth local inverses and is injective on its whole Euclidean carrier. -/
def IsSmoothOpenEmbedding {X Y : CartesianSpace} (f : X ⟶ Y) : Prop :=
  Function.Injective f ∧ IsLocalDiffeomorph 𝓘(ℝ, X.Carrier) 𝓘(ℝ, Y.Carrier) ∞ f

namespace IsSmoothOpenEmbedding

variable {R X Y Z : CartesianSpace}

/-- For `X : CartesianSpace`, the identity smooth map `𝟙 X` is a smooth open embedding. -/
lemma id (X : CartesianSpace) : IsSmoothOpenEmbedding (𝟙 X) :=
  ⟨Function.injective_id,
    (Diffeomorph.refl 𝓘(ℝ, X.Carrier) X.Carrier ∞).isLocalDiffeomorph⟩

/-- For smooth maps `f : X ⟶ Y`, `g : Y ⟶ Z` between Cartesian spaces,
`IsSmoothOpenEmbedding g` and `IsSmoothOpenEmbedding f` imply
`IsSmoothOpenEmbedding (f ≫ g)`. -/
lemma comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : IsSmoothOpenEmbedding g) (hf : IsSmoothOpenEmbedding f) :
    IsSmoothOpenEmbedding (f ≫ g) := by
  refine ⟨hg.1.comp hf.1, ?_⟩
  intro x
  exact (hf.2 x).comp (K := 𝓘(ℝ, Z.Carrier)) (P := Z.Carrier) (hg.2 (f x))

/-- For Cartesian spaces `X Y`, a smooth map `f : X ⟶ Y` and
`hf : IsSmoothOpenEmbedding f`, the range `Set.range f` in `Y.Carrier` is open. -/
lemma isOpen_range {f : X ⟶ Y} (hf : IsSmoothOpenEmbedding f) :
    IsOpen (Set.range f) := hf.2.isOpen_range

/-- For a smooth open embedding `f : X ⟶ Y` of Cartesian spaces and
`y : Y.Carrier` in `Set.range f`, `Function.invFun f` is `C^∞` at `y`.
No smoothness of this inverse outside the range is asserted. -/
lemma contDiffAt_invFun {f : X ⟶ Y} (hf : IsSmoothOpenEmbedding f)
    {y : Y.Carrier} (hy : y ∈ Set.range f) :
    ContDiffAt ℝ ∞ (Function.invFun (f : X.Carrier → Y.Carrier)) y := by
  obtain ⟨x, rfl⟩ := hy
  let hlocal := hf.2 x
  refine hlocal.contMDiffAt_localInverse.contDiffAt.congr_of_eventuallyEq ?_
  refine Filter.eventuallyEq_of_mem
    (hlocal.localInverse_open_source.mem_nhds hlocal.localInverse_mem_source) ?_
  intro z hz
  apply hf.1
  have hzrange : z ∈ Set.range f :=
    ⟨hlocal.localInverse z, hlocal.localInverse_right_inv hz⟩
  exact (Function.invFun_eq hzrange).trans (hlocal.localInverse_right_inv hz).symm

/-- For a smooth open embedding `f : X ⟶ Y` of Cartesian spaces,
`Function.invFun f` is `C^∞` on `Set.range f`, with the self-models of the
Euclidean carriers. No assertion is made outside that open range. -/
lemma contDiffOn_invFun {f : X ⟶ Y} (hf : IsSmoothOpenEmbedding f) :
    ContDiffOn ℝ ∞ (Function.invFun (f : X.Carrier → Y.Carrier)) (Set.range f) :=
  fun _ hy ↦ (hf.contDiffAt_invFun hy).contDiffWithinAt

/-- For Cartesian spaces `R X Y`, a smooth open embedding `f : X ⟶ Y`,
`g : R ⟶ Y` and `hg : ∀ x, g x ∈ Set.range f`, the smooth lift `R ⟶ X`
whose function is `Function.invFun f ∘ g`. It satisfies `hf.lift g hg ≫ f = g`
and is the unique smooth map with that composite. -/
def lift {f : X ⟶ Y} (hf : IsSmoothOpenEmbedding f) (g : R ⟶ Y)
    (hg : ∀ x, g x ∈ Set.range f) : R ⟶ X :=
  ⟨Function.invFun (f : X.Carrier → Y.Carrier) ∘ (g : R.Carrier → Y.Carrier),
    (hf.contDiffOn_invFun.comp_contDiff g.contMDiff.contDiff hg).contMDiff⟩

/-- For a smooth open embedding `f : X ⟶ Y` of Cartesian spaces,
`g : R ⟶ Y` with `hg : ∀ x, g x ∈ Set.range f`, `hf.lift g hg ≫ f = g`. -/
@[reassoc (attr := simp)]
lemma lift_comp {f : X ⟶ Y} (hf : IsSmoothOpenEmbedding f) (g : R ⟶ Y)
    (hg : ∀ x, g x ∈ Set.range f) : hf.lift g hg ≫ f = g := by
  apply ContMDiffMap.ext
  intro x
  exact Function.invFun_eq (hg x)

/-- For Cartesian spaces `R X Y`, a smooth open embedding `f : X ⟶ Y`,
`g : R ⟶ Y` with `hg : ∀ x, g x ∈ Set.range f`, and `h : R ⟶ X` satisfying
`h ≫ f = g`, `h = hf.lift g hg`. -/
lemma lift_unique {f : X ⟶ Y} (hf : IsSmoothOpenEmbedding f) (g : R ⟶ Y)
    (hg : ∀ x, g x ∈ Set.range f) (h : R ⟶ X) (hh : h ≫ f = g) :
    h = hf.lift g hg := by
  apply ContMDiffMap.ext
  intro x
  apply hf.1
  exact (ConcreteCategory.congr_hom hh x).trans (Function.invFun_eq (hg x)).symm

end IsSmoothOpenEmbedding

private def ballPartialDiffeomorph (X : CartesianSpace) (x : X.Carrier)
    (r : ℝ) (hr : 0 < r) :
    PartialDiffeomorph 𝓘(ℝ, X.Carrier) 𝓘(ℝ, X.Carrier) X.Carrier X.Carrier ∞ where
  toPartialEquiv := (OpenPartialHomeomorph.univBall x r).toPartialEquiv
  open_source := (OpenPartialHomeomorph.univBall x r).open_source
  open_target := (OpenPartialHomeomorph.univBall x r).open_target
  contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
  contMDiffOn_invFun := by
    rw [OpenPartialHomeomorph.univBall_target x hr]
    exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn

/-- For `X : CartesianSpace`, `x : X.Carrier` and `r : ℝ`, the smooth map
`X ⟶ X` of `OpenPartialHomeomorph.univBall x r`. For `0 < r` its image is
`Metric.ball x r`; for nonpositive `r`, Mathlib defines it as translation by `x`. -/
def ballMap (X : CartesianSpace) (x : X.Carrier) (r : ℝ) : X ⟶ X :=
  ⟨OpenPartialHomeomorph.univBall x r, OpenPartialHomeomorph.contDiff_univBall.contMDiff⟩

/-- For `X : CartesianSpace`, `x : X.Carrier` and any radius `r : ℝ`,
`ballMap X x r 0 = x`. No positive-radius hypothesis is needed. -/
@[simp]
lemma ballMap_zero (X : CartesianSpace) (x : X.Carrier) (r : ℝ) :
    ballMap X x r 0 = x := OpenPartialHomeomorph.univBall_apply_zero x r

/-- For `X : CartesianSpace`, `x : X.Carrier` and `0 < r`,
`ballMap X x r` is an injective smooth local diffeomorphism. -/
lemma ballMap_isSmoothOpenEmbedding (X : CartesianSpace) (x : X.Carrier)
    {r : ℝ} (hr : 0 < r) : IsSmoothOpenEmbedding (ballMap X x r) := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    exact (OpenPartialHomeomorph.univBall x r).injOn (by simp) (by simp) hab
  · intro z
    exact (ballPartialDiffeomorph X x r hr).isLocalDiffeomorphAt _ _ _ (by
      change z ∈ (OpenPartialHomeomorph.univBall x r).source
      rw [OpenPartialHomeomorph.univBall_source]
      exact Set.mem_univ z)

/-- For `X : CartesianSpace`, `x : X.Carrier` and `0 < r`,
`Set.range (ballMap X x r) = Metric.ball x r`. -/
lemma range_ballMap (X : CartesianSpace) (x : X.Carrier) {r : ℝ} (hr : 0 < r) :
    Set.range (ballMap X x r) = Metric.ball x r := by
  change Set.range (OpenPartialHomeomorph.univBall x r) = Metric.ball x r
  rw [← Set.image_univ, ← OpenPartialHomeomorph.univBall_source x r,
    (OpenPartialHomeomorph.univBall x r).image_source_eq_target,
    OpenPartialHomeomorph.univBall_target x hr]

end CartesianSpace

end SyntheticDifferentialGeometry.Smooth
