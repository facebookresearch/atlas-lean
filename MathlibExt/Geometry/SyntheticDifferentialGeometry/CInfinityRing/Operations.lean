/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Smooth.CartesianSpace

/-!
# Finite-arity smooth operations

The operations of the smooth Lawvere theory are the smooth real-valued functions on
`EuclideanSpace ℝ (Fin n)`, for every `n : ℕ`, including zero. Substitution is composition
with a tuple of smooth functions. The category of Cartesian spaces supplies the maps
with several outputs; its one-output maps are identified with these operations.

## References

* A. Kock, *Synthetic Differential Geometry*, second edition (2006), §III.5.
* I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis* (1991), §I.1.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped ContDiff Manifold

namespace SyntheticDifferentialGeometry

open Smooth

/-- An `n`-ary smooth operation is a bundled smooth function `ℝⁿ → ℝ`, with
`ℝⁿ = EuclideanSpace ℝ (Fin n)`. The arity `n` may be zero. -/
abbrev SmoothOperation (n : ℕ) :=
  C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), EuclideanSpace ℝ (Fin n); ℝ⟯

namespace SmoothOperation

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]

/-- For a real charted space `M` modeled on `I` and smooth functions `gᵢ : M → ℝ`,
`tuple g : M → ℝⁿ` is `x ↦ WithLp.toLp 2 (fun i ↦ g i x)`. -/
def tuple {n : ℕ} (g : Fin n → C^∞⟮I, M; ℝ⟯) :
    C^∞⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin n)), EuclideanSpace ℝ (Fin n)⟯ :=
  ⟨fun x ↦ WithLp.toLp 2 (fun i ↦ g i x),
    (PiLp.contDiff_toLp (𝕜 := ℝ) (p := 2)).contMDiff.comp
      (contMDiff_pi_module_iff.mpr fun i ↦ (g i).contMDiff)⟩

/-- Each coordinate of the tuple of smooth functions on a real charted space is
its corresponding function: `tuple g x i = g i x`. -/
@[simp]
lemma tuple_apply {n : ℕ} (g : Fin n → C^∞⟮I, M; ℝ⟯) (x : M) (i : Fin n) :
    tuple g x i = g i x := rfl

/-- The `i`-th coordinate operation of arity `n` is the smooth function `x ↦ x i`. -/
def proj (n : ℕ) (i : Fin n) : SmoothOperation n :=
  ⟨fun x ↦ x i, (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := i)).contMDiff⟩

/-- The coordinate operation evaluates to its coordinate. -/
@[simp]
lemma proj_apply (n : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    proj n i x = x i := rfl

/-- The constant smooth operation of arity `n` with real value `r`. -/
def constant (n : ℕ) (r : ℝ) : SmoothOperation n := ContMDiffMap.const r

/-- The constant operation has value `r` at every input, including the unique
input when `n = 0`. -/
@[simp]
lemma constant_apply (n : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    constant n r x = r := rfl

/-- Substitution of `n` operations of arity `m` in `f : ℝⁿ → ℝ` is the smooth
operation `x ↦ f (WithLp.toLp 2 (fun i ↦ g i x))` of arity `m`. -/
def subst {n m : ℕ} (f : SmoothOperation n) (g : Fin n → SmoothOperation m) :
    SmoothOperation m := f.comp (tuple g)

/-- Substitution is pointwise composition with the tuple of its inner operations. -/
@[simp]
lemma subst_apply {n m : ℕ} (f : SmoothOperation n)
    (g : Fin n → SmoothOperation m) (x : EuclideanSpace ℝ (Fin m)) :
    f.subst g x = f (WithLp.toLp 2 (fun i ↦ g i x)) := rfl

/-- Substitution in a projection selects the corresponding inner operation. -/
@[simp]
lemma proj_subst {n m : ℕ} (i : Fin n) (g : Fin n → SmoothOperation m) :
    (proj n i).subst g = g i := by
  ext x
  rfl

/-- Substituting the coordinate operations into a smooth operation leaves it unchanged. -/
@[simp]
lemma subst_proj {n : ℕ} (f : SmoothOperation n) : f.subst (proj n) = f := by
  ext x
  rfl

/-- Substitution is associative, for arbitrary finite arities, including zero:
`(f[gᵢ])[hⱼ] = f[gᵢ[hⱼ]]`. -/
lemma subst_assoc {n m k : ℕ} (f : SmoothOperation n)
    (g : Fin n → SmoothOperation m) (h : Fin m → SmoothOperation k) :
    (f.subst g).subst h = f.subst (fun i ↦ (g i).subst h) := by
  ext x
  rfl

/-- Substitution in a constant operation leaves its real value unchanged. -/
@[simp]
lemma constant_subst {n m : ℕ} (r : ℝ) (g : Fin n → SmoothOperation m) :
    (constant n r).subst g = constant m r := by
  ext x
  rfl

/-- Substitution preserves pointwise addition of smooth operations. -/
@[simp]
lemma add_subst {n m : ℕ} (f h : SmoothOperation n)
    (g : Fin n → SmoothOperation m) :
    (f + h).subst g = f.subst g + h.subst g := rfl

/-- Substitution preserves pointwise multiplication of smooth operations. -/
@[simp]
lemma mul_subst {n m : ℕ} (f h : SmoothOperation n)
    (g : Fin n → SmoothOperation m) :
    (f * h).subst g = f.subst g * h.subst g := rfl

/-- Substitution preserves pointwise negation of smooth operations. -/
@[simp]
lemma neg_subst {n m : ℕ} (f : SmoothOperation n)
    (g : Fin n → SmoothOperation m) : (-f).subst g = -(f.subst g) := rfl

/-- A smooth operation as a one-output Cartesian-space morphism, with output
`WithLp.toLp 2 (fun _ : Fin 1 ↦ f x)`. -/
def toArrow {n : ℕ} (f : SmoothOperation n) :
    CartesianSpace.mk n ⟶ CartesianSpace.mk 1 := tuple (fun _ ↦ f)

/-- The scalar-valued operation associated to a Cartesian-space morphism
`h : ℝⁿ → ℝ`, given by the zeroth coordinate of its one-dimensional output. -/
def ofArrow {n : ℕ} (h : CartesianSpace.mk n ⟶ CartesianSpace.mk 1) :
    SmoothOperation n := (proj 1 0).comp h

/-- Passing from a smooth operation to a one-output morphism and back is the identity. -/
@[simp]
lemma ofArrow_toArrow {n : ℕ} (f : SmoothOperation n) : ofArrow f.toArrow = f := by
  ext x
  rfl

/-- Passing from a one-output morphism to a smooth operation and back is the identity. -/
@[simp]
lemma toArrow_ofArrow {n : ℕ} (h : CartesianSpace.mk n ⟶ CartesianSpace.mk 1) :
    (ofArrow h).toArrow = h := by
  apply ContMDiffMap.ext
  intro x
  apply (WithLp.equiv 2 (Fin 1 → ℝ)).injective
  funext i
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  simp [toArrow, ofArrow, hi]

/-- The `i`-th output coordinate of a smooth Cartesian-space morphism `h : X → Y`,
as a smooth scalar operation of arity `X.dimension`. -/
def coordinate {X Y : CartesianSpace} (h : X ⟶ Y) (i : Fin Y.dimension) :
    SmoothOperation X.dimension := (proj Y.dimension i).comp h

/-- The coordinate operation of a Cartesian-space morphism is pointwise its output coordinate. -/
@[simp]
lemma coordinate_apply {X Y : CartesianSpace} (h : X ⟶ Y)
    (i : Fin Y.dimension) (x : X.Carrier) : coordinate h i x = h x i := rfl

/-- A smooth Cartesian-space morphism is the tuple of all its output coordinates. -/
@[simp]
lemma tuple_coordinate {X Y : CartesianSpace} (h : X ⟶ Y) :
    tuple (coordinate h) = h := by
  apply ContMDiffMap.ext
  intro x
  rfl

/-- Output coordinates of a composite are obtained by substitution of the first
map's coordinates into those of the second. -/
lemma coordinate_comp {X Y Z : CartesianSpace} (h : X ⟶ Y) (k : Y ⟶ Z)
    (i : Fin Z.dimension) :
    coordinate (h ≫ k) i = (coordinate k i).subst (coordinate h) := by
  ext x
  rfl

end SmoothOperation

end SyntheticDifferentialGeometry
