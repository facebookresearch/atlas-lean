/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Finite polydisc bodies

A polydisc over a nontrivially normed field has finitely many coordinates, a center, and a
strictly positive radius in each coordinate. Its points satisfy the corresponding strict
ball inequalities. Products concatenate coordinates, including when either dimension is zero.
These are ordinary open bodies, with no infinitesimal thickening or Taylor-generated morphisms.
-/

@[expose] public section

noncomputable section

open Set

namespace SyntheticDifferentialGeometry

universe u

/-- A polydisc over `𝕜` consists of a dimension `n`, a center in `Fin n → 𝕜`, and real
radii `rᵢ > 0`; its body is given by `dist (z i) (center i) < rᵢ` in every coordinate. -/
structure Polydisc (𝕜 : Type u) [NontriviallyNormedField 𝕜] where
  /-- Number of scalar coordinates. -/
  dimension : ℕ
  /-- Center in finite affine coordinate space. -/
  center : Fin dimension → 𝕜
  /-- Real radius in each coordinate. -/
  radius : Fin dimension → ℝ
  /-- Strict positivity of every coordinate radius. -/
  radius_pos : ∀ i, 0 < radius i

namespace Polydisc

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]

/-- The ambient sup-norm coordinate space `Fin P.dimension → 𝕜`. -/
abbrev Ambient (P : Polydisc 𝕜) := Fin P.dimension → 𝕜

/-- The set of points lying in the ball of radius `P.radius i` about `P.center i` for all `i`. -/
def carrier (P : Polydisc 𝕜) : Set P.Ambient :=
  Set.univ.pi fun i ↦ Metric.ball (P.center i) (P.radius i)

/-- Membership in a polydisc is the family of strict coordinate ball inequalities. -/
@[simp]
lemma mem_carrier (P : Polydisc 𝕜) (z : P.Ambient) :
    z ∈ P.carrier ↔ ∀ i, dist (z i) (P.center i) < P.radius i := by
  simp [carrier, Metric.mem_ball]

/-- A finite polydisc body is open in its ambient sup-norm space. -/
lemma isOpen_carrier (P : Polydisc 𝕜) : IsOpen P.carrier := by
  apply isOpen_set_pi Set.finite_univ
  intro i _
  exact Metric.isOpen_ball

/-- The open subset of coordinate space with underlying set `P.carrier`. -/
def toOpen (P : Polydisc 𝕜) : TopologicalSpace.Opens P.Ambient :=
  ⟨P.carrier, P.isOpen_carrier⟩

/-- The center, regarded as a point of the open polydisc. -/
def centerPoint (P : Polydisc 𝕜) : P.toOpen :=
  ⟨P.center, by simp [toOpen, mem_carrier, P.radius_pos]⟩

instance (P : Polydisc 𝕜) : Nonempty P.toOpen := ⟨P.centerPoint⟩

/-- The dimension-`n` polydisc with center zero and all radii equal to one. -/
abbrev unit (𝕜 : Type u) [NontriviallyNormedField 𝕜] (n : ℕ) : Polydisc 𝕜 where
  dimension := n
  center := 0
  radius := 1
  radius_pos := by simp

/-- The polydisc with no coordinates, whose point set has one element. -/
abbrev zero (𝕜 : Type u) [NontriviallyNormedField 𝕜] : Polydisc 𝕜 := unit 𝕜 0

/-- The polydisc centered at `x` with the same positive radius `r` in every coordinate. -/
abbrev centered {n : ℕ} (x : Fin n → 𝕜) (r : ℝ) (hr : 0 < r) : Polydisc 𝕜 where
  dimension := n
  center := x
  radius := fun _ ↦ r
  radius_pos := fun _ ↦ hr

/-- For `r > 0`, a centered constant-radius polydisc is the sup-metric ball `ball x r`. -/
lemma centered_carrier_eq_ball {n : ℕ} (x : Fin n → 𝕜) (r : ℝ) (hr : 0 < r) :
    (centered x r hr).carrier = Metric.ball x r := by
  simpa [centered, carrier] using (ball_pi x hr).symm

/-- Inclusion of the centered polydisc about `x` of radius `r > 0` into `P`, given containment
of its body in `P.carrier`; it leaves every ambient coordinate unchanged. -/
def centeredInclusionFun (P : Polydisc 𝕜) (x : P.Ambient) (r : ℝ) (hr : 0 < r)
    (hsub : (centered x r hr).carrier ⊆ P.carrier) :
    (centered x r hr).toOpen → P.toOpen := Set.inclusion hsub

/-- A centered-polydisc inclusion with `r > 0` and the stated body containment is an open
embedding of topological spaces. -/
lemma centeredInclusionFun_isOpenEmbedding (P : Polydisc 𝕜) (x : P.Ambient)
    (r : ℝ) (hr : 0 < r) (hsub : (centered x r hr).carrier ⊆ P.carrier) :
    Topology.IsOpenEmbedding (centeredInclusionFun P x r hr hsub) :=
  TopologicalSpace.Opens.isOpenEmbedding_of_le hsub

/-- If `s` is open in `P` and `x ∈ s`, a centered positive-radius polydisc inclusion contains
`x` in its image and has its whole image contained in `s`. -/
lemma exists_centeredInclusion_of_isOpen (P : Polydisc 𝕜) {s : Set P.toOpen}
    (hs : IsOpen s) {x : P.toOpen} (hx : x ∈ s) :
    ∃ (r : ℝ) (hr : 0 < r) (hsub : (centered x.1 r hr).carrier ⊆ P.carrier),
      x ∈ Set.range (centeredInclusionFun P x.1 r hr hsub) ∧
        Set.range (centeredInclusionFun P x.1 r hr hsub) ⊆ s := by
  have hsAmbient : IsOpen (Subtype.val '' s) :=
    P.isOpen_carrier.isOpenMap_subtype_val s hs
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hsAmbient x.1 ⟨x, hx, rfl⟩
  have hAmbient : (centered x.1 r hr).carrier ⊆ Subtype.val '' s := by
    rwa [centered_carrier_eq_ball]
  have hsub : (centered x.1 r hr).carrier ⊆ P.carrier := by
    intro z hz
    obtain ⟨y, _, hy⟩ := hAmbient hz
    rw [← hy]
    exact y.2
  refine ⟨r, hr, hsub, ⟨(centered x.1 r hr).centerPoint, rfl⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  obtain ⟨y, hy, hyz⟩ := hAmbient z.2
  have heq : centeredInclusionFun P x.1 r hr hsub z = y := Subtype.ext hyz.symm
  rwa [heq]

/-- Product of polydiscs, concatenating their centers and radii in left-then-right order. -/
abbrev product (P Q : Polydisc 𝕜) : Polydisc 𝕜 where
  dimension := P.dimension + Q.dimension
  center := fun i ↦ (finSumFinEquiv.symm i).elim P.center Q.center
  radius := fun i ↦ (finSumFinEquiv.symm i).elim P.radius Q.radius
  radius_pos := by
    intro i
    rcases finSumFinEquiv.symm i with j | j
    · exact P.radius_pos j
    · exact Q.radius_pos j

/-- Continuous linear projection to the first `P.dimension` coordinates of `P × Q`. -/
def productLeft (P Q : Polydisc 𝕜) : (product P Q).Ambient →L[𝕜] P.Ambient :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.castAdd Q.dimension i)

/-- Continuous linear projection to the last `Q.dimension` coordinates of `P × Q`. -/
def productRight (P Q : Polydisc 𝕜) : (product P Q).Ambient →L[𝕜] Q.Ambient :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.natAdd P.dimension i)

/-- Continuous linear concatenation `(x,y) ↦ [x,y]` into the ambient space of `P × Q`.
No completeness of `𝕜` is required. -/
def productMerge (P Q : Polydisc 𝕜) :
    P.Ambient × Q.Ambient →L[𝕜] (product P Q).Ambient :=
  ContinuousLinearMap.pi fun i ↦ (finSumFinEquiv.symm i).elim
    (fun j ↦ (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst 𝕜 _ _))
    (fun j ↦ (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd 𝕜 _ _))

/-- Concatenation at a left coordinate returns the corresponding left input coordinate. -/
@[simp]
lemma productMerge_castAdd (P Q : Polydisc 𝕜) (x : P.Ambient) (y : Q.Ambient)
    (i : Fin P.dimension) : productMerge P Q (x, y) (Fin.castAdd Q.dimension i) = x i := by
  simp [productMerge]

/-- Concatenation at a right coordinate returns the corresponding right input coordinate. -/
@[simp]
lemma productMerge_natAdd (P Q : Polydisc 𝕜) (x : P.Ambient) (y : Q.Ambient)
    (i : Fin Q.dimension) : productMerge P Q (x, y) (Fin.natAdd P.dimension i) = y i := by
  simp [productMerge]

/-- Concatenating the two coordinate projections recovers the original ambient product point. -/
@[simp]
lemma productMerge_left_right (P Q : Polydisc 𝕜) (z : (product P Q).Ambient) :
    productMerge P Q (productLeft P Q z, productRight P Q z) = z := by
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · rw [productMerge_castAdd]
    rfl
  · rw [productMerge_natAdd]
    rfl

/-- The first coordinate block of a point of `P × Q` lies in `P`. -/
lemma productLeft_mem {P Q : Polydisc 𝕜} {z : (product P Q).Ambient}
    (hz : z ∈ (product P Q).carrier) : productLeft P Q z ∈ P.carrier := by
  rw [mem_carrier] at hz ⊢
  intro i
  change dist (z (Fin.castAdd Q.dimension i)) (P.center i) < P.radius i
  simpa [product] using hz (Fin.castAdd Q.dimension i)

/-- The second coordinate block of a point of `P × Q` lies in `Q`. -/
lemma productRight_mem {P Q : Polydisc 𝕜} {z : (product P Q).Ambient}
    (hz : z ∈ (product P Q).carrier) : productRight P Q z ∈ Q.carrier := by
  rw [mem_carrier] at hz ⊢
  intro i
  change dist (z (Fin.natAdd P.dimension i)) (Q.center i) < Q.radius i
  simpa [product] using hz (Fin.natAdd P.dimension i)

/-- Concatenating points of `P` and `Q` produces a point of the product polydisc. -/
lemma productMerge_mem {P Q : Polydisc 𝕜} {x : P.Ambient} {y : Q.Ambient}
    (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier) :
    productMerge P Q (x, y) ∈ (product P Q).carrier := by
  rw [mem_carrier] at hx hy ⊢
  intro i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · rw [productMerge_castAdd]
    simpa [product] using hx j
  · rw [productMerge_natAdd]
    simpa [product] using hy j

/-- The first coordinate projection on polydisc points. -/
def productFstFun (P Q : Polydisc 𝕜) : (product P Q).toOpen → P.toOpen :=
  fun z ↦ ⟨productLeft P Q z, productLeft_mem z.2⟩

/-- The second coordinate projection on polydisc points. -/
def productSndFun (P Q : Polydisc 𝕜) : (product P Q).toOpen → Q.toOpen :=
  fun z ↦ ⟨productRight P Q z, productRight_mem z.2⟩

/-- Pointwise concatenation of functions `f : R → P` and `g : R → Q`. -/
def productLiftFun {R P Q : Polydisc 𝕜} (f : R.toOpen → P.toOpen)
    (g : R.toOpen → Q.toOpen) : R.toOpen → (product P Q).toOpen :=
  fun x ↦ ⟨productMerge P Q (f x, g x), productMerge_mem (f x).2 (g x).2⟩

/-- The first projection of a pointwise concatenation is its first component. -/
@[simp]
lemma productFstFun_lift {R P Q : Polydisc 𝕜} (f : R.toOpen → P.toOpen)
    (g : R.toOpen → Q.toOpen) (x : R.toOpen) :
    productFstFun P Q (productLiftFun f g x) = f x := by
  apply Subtype.ext
  funext i
  change productMerge P Q (f x, g x) (Fin.castAdd Q.dimension i) = (f x).1 i
  exact productMerge_castAdd P Q (f x) (g x) i

/-- The second projection of a pointwise concatenation is its second component. -/
@[simp]
lemma productSndFun_lift {R P Q : Polydisc 𝕜} (f : R.toOpen → P.toOpen)
    (g : R.toOpen → Q.toOpen) (x : R.toOpen) :
    productSndFun P Q (productLiftFun f g x) = g x := by
  apply Subtype.ext
  funext i
  change productMerge P Q (f x, g x) (Fin.natAdd P.dimension i) = (g x).1 i
  exact productMerge_natAdd P Q (f x) (g x) i

instance : Subsingleton (zero 𝕜).toOpen where
  allEq _ _ := Subtype.ext (funext fun i ↦ Fin.elim0 i)

end Polydisc
end SyntheticDifferentialGeometry
