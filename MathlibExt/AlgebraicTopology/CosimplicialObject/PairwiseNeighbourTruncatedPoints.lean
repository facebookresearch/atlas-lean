/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.CosimplicialObject.PairwiseNeighbourTruncationTransitions
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

/-!
# Points of truncated pairwise-neighbour coordinates

A point of the order-`r` quotient is a based pairwise-neighbour tuple for which every
product of `r + 1` displacement coordinates vanishes. Factors may repeat, and each
factor may use a different block or coordinate. The order transition on rings induces
the inclusion of lower-order tuples among higher-order tuples on points.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped BigOperators Pointwise

namespace PairwiseNeighbour

universe u v w

variable (R : Type u) [CommRing R] {ι : Type v} {A : Type w} [CommRing A] [Algebra R A]

/-- The product condition on the displacements of a tuple based at vertex zero, in order `r`:
every product indexed by `Fin (r + 1)` of coordinates at nonzero vertices is zero. -/
def DisplacementProductsVanish {k : ℕ} (r : ℕ) (p : Fin (k + 1) → ι → A) : Prop :=
  ∀ a : Fin (r + 1) → Fin k × ι, (∏ t, p (a t).1.succ (a t).2) = 0

private theorem span_pow_set {B : Type*} [CommRing B] (s : Set B) (n : ℕ) :
    Ideal.span s ^ n = Ideal.span (s ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Ideal.one_eq_top]
    exact (Ideal.span_singleton_one (α := B)).symm
  | succ n ih => rw [pow_succ, pow_succ, ih, Ideal.span_mul_span]

/-- An algebra map on the coordinate ring annihilates the `(r + 1)`st augmentation-kernel
power exactly when its based tuple satisfies the order-`r` displacement-product equations. -/
theorem ker_augmentation_pow_le_iff {k : ℕ} (r : ℕ) (f : CoordinateRing R k ι →ₐ[R] A) :
    RingHom.ker (augmentation R k ι).toRingHom ^ (r + 1) ≤ RingHom.ker f.toRingHom ↔
      DisplacementProductsVanish r (basedPointsEquiv f).val := by
  rw [ker_augmentation_eq_span, span_pow_set, Ideal.span_le]
  constructor
  · intro h a
    have hz := h (Set.mem_pow_iff_prod.mpr
      ⟨fun t ↦ coord R (a t).1 (a t).2, fun t ↦ ⟨a t, rfl⟩, rfl⟩)
    have he : f (∏ t, coord R (a t).1 (a t).2) = 0 := RingHom.mem_ker.mp hz
    simpa only [map_prod, basedPointsEquiv_apply, vertex_succ] using he
  · intro h x hx
    obtain ⟨g, hg, rfl⟩ := Set.mem_pow_iff_prod.mp hx
    choose a ha using hg
    apply RingHom.mem_ker.mpr
    have he := h a
    simp only [basedPointsEquiv_apply, vertex_succ, ha, map_prod] at he ⊢
    exact he

/-- The descended evaluation at a based tuple satisfying the order-`r` product equations. -/
def liftTruncated {K : SimplexCategory} {p : Fin (K.len + 1) → ι → A}
    (r : ℕ) (hp : IsBasedPairwise p) (hv : DisplacementProductsVanish r p) :
    TruncatedCoordinateRing R ι r K →ₐ[R] A :=
  Ideal.Quotient.liftₐ _ (lift hp) fun _ hx ↦
    RingHom.mem_ker.mp ((ker_augmentation_pow_le_iff R r (lift hp)).mpr
      (fun a ↦ by simpa only [basedPointsEquiv_apply, lift_vertex] using hv a) hx)

/-- Precomposing descended tuple evaluation with the quotient projection gives the original
coordinate-ring evaluation. -/
theorem liftTruncated_comp_truncation {K : SimplexCategory} {p : Fin (K.len + 1) → ι → A}
    (r : ℕ) (hp : IsBasedPairwise p) (hv : DisplacementProductsVanish r p) :
    (liftTruncated R r hp hv).comp (truncation R ι r K) = lift hp :=
  Ideal.Quotient.liftₐ_comp _ _ _

/-- Evaluation on the quotient class of a vertex coordinate recovers the input tuple. -/
@[simp]
theorem liftTruncated_vertex {K : SimplexCategory} {p : Fin (K.len + 1) → ι → A}
    (r : ℕ) (hp : IsBasedPairwise p) (hv : DisplacementProductsVanish r p)
    (v : Fin (K.len + 1)) (i : ι) :
    liftTruncated R r hp hv (truncation R ι r K (vertex R v i)) = p v i :=
  lift_vertex hp v i

/-- Algebra maps out of the actual order-`r` quotient correspond to based pairwise-neighbour
 tuples obeying the order-`r` product equations. The forward map reads the quotient vertex
 coordinates and the inverse is descended evaluation. -/
def truncatedPointsEquiv (r : ℕ) (K : SimplexCategory) :
    (TruncatedCoordinateRing R ι r K →ₐ[R] A) ≃
      {p : Fin (K.len + 1) → ι → A // IsBasedPairwise p ∧ DisplacementProductsVanish r p} where
  toFun f :=
    let g := f.comp (truncation R ι r K)
    let p := basedPointsEquiv g
    ⟨p.val, p.property, (ker_augmentation_pow_le_iff R r g).mp (fun x hx ↦
      RingHom.mem_ker.mpr <| show f (truncation R ι r K x) = 0 by
        rw [show truncation R ι r K x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero])⟩
  invFun p := liftTruncated R r p.property.1 p.property.2
  left_inv f := by
    apply Ideal.Quotient.algHom_ext
    rw [liftTruncated_comp_truncation]
    exact basedPointsEquiv.left_inv (f.comp (truncation R ι r K))
  right_inv p := Subtype.ext (funext fun v ↦ funext fun i ↦
    liftTruncated_vertex R r p.property.1 p.property.2 v i)

/-- The tuple underlying a point is obtained by evaluation at the projected vertex coordinates. -/
@[simp]
theorem truncatedPointsEquiv_apply (r : ℕ) (K : SimplexCategory)
    (f : TruncatedCoordinateRing R ι r K →ₐ[R] A) (v : Fin (K.len + 1)) (i : ι) :
    (truncatedPointsEquiv R r K f).val v i = f (truncation R ι r K (vertex R v i)) := rfl

/-- Precomposing with the order-decreasing quotient map keeps the underlying tuple unchanged. -/
theorem truncatedPointsEquiv_comp_orderTransition {lo hi : ℕ} (h : lo ≤ hi)
    (K : SimplexCategory) (f : TruncatedCoordinateRing R ι lo K →ₐ[R] A) :
    (truncatedPointsEquiv R hi K (f.comp (orderTransition R ι h K))).val =
      (truncatedPointsEquiv R lo K f).val := by
  funext v i
  rw [truncatedPointsEquiv_apply, AlgHom.comp_apply, orderTransition_apply,
    truncatedPointsEquiv_apply]

/-- Precomposition with truncated reindexing pulls back the tuple and subtracts the image of
vertex zero. -/
theorem truncatedPointsEquiv_comp_reindex (r : ℕ) {K L : SimplexCategory} (θ : K ⟶ L)
    (f : TruncatedCoordinateRing R ι r L →ₐ[R] A) (v : Fin (K.len + 1)) (i : ι) :
    (truncatedPointsEquiv R r K (f.comp (truncatedReindex R r θ))).val v i =
      (truncatedPointsEquiv R r L f).val (θ.toOrderHom v) i -
        (truncatedPointsEquiv R r L f).val (θ.toOrderHom 0) i := by
  change (basedPointsEquiv ((f.comp (truncatedReindex R r θ)).comp
    (truncation R ι r K))).val v i = _
  rw [AlgHom.comp_assoc, truncatedReindex_comp_truncation, ← AlgHom.comp_assoc]
  exact basedPointsEquiv_comp_reindex R θ (f.comp (truncation R ι r L)) v i

end PairwiseNeighbour
