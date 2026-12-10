/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding

/-! # Conformal compactification of Minkowski space -/

open scoped Manifold ContDiff LinearAlgebra.Projectivization
open Metric (sphere)

namespace WantedExt.Physics

-- Named proofs of the side conditions of the `Fin 4` and `Fin 6` numerals and the real numeral
-- `2` below, so that the public definitions mention these public theorems rather than private
-- auxiliary proofs.
public theorem neZero_four : NeZero (4 : ℕ) := ⟨by decide⟩
public theorem neZero_six : NeZero (6 : ℕ) := ⟨by decide⟩
public theorem atLeastTwo_two : Nat.AtLeastTwo 2 := ⟨le_refl 2⟩

attribute [local instance 2000] neZero_four neZero_six atLeastTwo_two

/-- Minkowski space `ℝ^{1,3}`, as a smooth manifold with its standard structure. -/
public abbrev Minkowski := EuclideanSpace ℝ (Fin 4)

/-- The ambient space `ℝ^{2,4} = ℝ^{1,3} ⊕ ℝ^2`, with coordinates `(x, U, V)`. -/
public abbrev Ambient := Fin 6 → ℝ

/-- The Minkowski quadratic form `η(x, x) = t^2 - x_1^2 - x_2^2 - x_3^2`. -/
public noncomputable def minkowskiQuad (x : Minkowski) : ℝ :=
  (x 0) ^ 2 - (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2

/-- The Minkowski bilinear form `η(x, y) = x_0 y_0 - x_1 y_1 - x_2 y_2 - x_3 y_3`. -/
public noncomputable def minkowskiBilin (x y : Minkowski) : ℝ :=
  x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3

/-- The standard Minkowski bilinear form `x_0 y_0 - x_1 y_1 - x_2 y_2 - x_3 y_3` on
`Fin 4 → ℝ`, used for signatures. -/
public noncomputable def stdBilin (x y : Fin 4 → ℝ) : ℝ :=
  x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3

/-- The quadratic form `q(x, U, V) = η(x, x) - U * V` of signature `(2, 4)`. -/
public noncomputable def ambientQuad (X : Ambient) : ℝ :=
  (X 0) ^ 2 - (X 1) ^ 2 - (X 2) ^ 2 - (X 3) ^ 2 - X 4 * X 5

/-- The polarization `B(X, Y) = η(x, y) - (U * V' + U' * V) / 2` of `q`. -/
public noncomputable def ambientBilin (X Y : Ambient) : ℝ :=
  X 0 * Y 0 - X 1 * Y 1 - X 2 * Y 2 - X 3 * Y 3 - 1 / 2 * (X 4 * Y 5 + X 5 * Y 4)

/-- Ambient coordinates `(x, U, V)` from Minkowski coordinates and two scalars. -/
public noncomputable def repvec (x : Minkowski) (U V : ℝ) : Ambient :=
  ![x 0, x 1, x 2, x 3, U, V]

/-- The coordinate representative `(x, 1, η(x, x))` of `ι(x)`. -/
public noncomputable def iotaRep (x : Minkowski) : Ambient :=
  repvec x 1 (minkowskiQuad x)

/-- The projective null quadric `Q = {[X] ∈ ℝP^5 : q(X) = 0}`. -/
public noncomputable def nullQuadric : Set (ℙ ℝ Ambient) :=
  {p | ∃ X : Ambient, ∃ _hX : X ≠ 0, Projectivization.mk ℝ X _hX = p ∧ ambientQuad X = 0}

-- The representative `(x, 1, η(x, x))` is nonzero.
public theorem iotaRep_ne_zero (x : Minkowski) : iotaRep x ≠ 0 := by
  intro h
  have h4 := congrFun h 4
  simp [iotaRep, repvec] at h4

-- The point `[x : 1 : η(x, x)]` lies on the null quadric.
public theorem iota_mem (x : Minkowski) :
    Projectivization.mk ℝ (iotaRep x) (iotaRep_ne_zero x) ∈ nullQuadric := by
  refine ⟨iotaRep x, iotaRep_ne_zero x, rfl, ?_⟩
  simp [iotaRep, repvec, ambientQuad, minkowskiQuad]

/-- The map `ι(x) = [x : 1 : η(x, x)]` from Minkowski space into `Q`. -/
public noncomputable def iota (x : Minkowski) : ↥nullQuadric :=
  ⟨Projectivization.mk ℝ (iotaRep x) (iotaRep_ne_zero x), iota_mem x⟩

/-- Points `[X], [Y]` of `Q` are null separated when `B(X, Y) = 0`. -/
public noncomputable def NullSeparated (p r : ℙ ℝ Ambient) : Prop :=
  ∃ X : Ambient, ∃ _hX : X ≠ 0, ∃ Y : Ambient, ∃ _hY : Y ≠ 0,
    Projectivization.mk ℝ X _hX = p ∧ Projectivization.mk ℝ Y _hY = r ∧
    ambientBilin X Y = 0

-- The representative `(0, 0, 1)` of the point at infinity is nonzero.
public theorem repvec_zero_zero_one_ne_zero : repvec 0 0 1 ≠ 0 := by
  intro h
  have h5 := congrFun h 5
  simp [repvec] at h5

/-- The point at infinity `[0 : 0 : 1]`. -/
public noncomputable def pointAtInfinity : ℙ ℝ Ambient :=
  Projectivization.mk ℝ (repvec 0 0 1) repvec_zero_zero_one_ne_zero

/-- The set `{U ≠ 0}` of projective points with a representative of nonzero `U`. -/
public noncomputable def U_nonzero : Set (ℙ ℝ Ambient) :=
  {q | ∃ X : Ambient, ∃ _hX : X ≠ 0, Projectivization.mk ℝ X _hX = q ∧ X 4 ≠ 0}

-- The antipode of a point of `S^1` lies on `S^1`.
public theorem neg_mem_sphere1 (x : ↥(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    -(x : EuclideanSpace ℝ (Fin 2)) ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have h := Metric.mem_sphere.mp x.2
  refine Metric.mem_sphere.mpr ?_
  rw [dist_eq_norm] at h ⊢
  rw [sub_zero] at h
  rw [sub_zero, norm_neg]
  exact h

/-- The antipodal map on `S^1`. -/
public noncomputable def sphereNeg1 (x : ↥(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    ↥(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨-(x : EuclideanSpace ℝ (Fin 2)), neg_mem_sphere1 x⟩

-- The antipode of a point of `S^3` lies on `S^3`.
public theorem neg_mem_sphere3 (x : ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    -(x : EuclideanSpace ℝ (Fin 4)) ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have h := Metric.mem_sphere.mp x.2
  refine Metric.mem_sphere.mpr ?_
  rw [dist_eq_norm] at h ⊢
  rw [sub_zero] at h
  rw [sub_zero, norm_neg]
  exact h

/-- The antipodal map on `S^3`. -/
public noncomputable def sphereNeg3 (x : ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨-(x : EuclideanSpace ℝ (Fin 4)), neg_mem_sphere3 x⟩

/-- The product `S^1 × S^3`. -/
public abbrev S1xS3 :=
  ↥(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- The diagonal antipodal map on `S^1 × S^3`. -/
public noncomputable def antipode (p : S1xS3) : S1xS3 :=
  (sphereNeg1 p.1, sphereNeg3 p.2)

-- The antipodal relation on `S^1 × S^3` is an equivalence relation.
public theorem antipodal_equivalence :
    Equivalence (fun x y : S1xS3 => x = y ∨ x = antipode y) :=
    have hinv : ∀ p : S1xS3, antipode (antipode p) = p := fun p =>
      Prod.ext (Subtype.ext (neg_neg _)) (Subtype.ext (neg_neg _))
    ⟨fun x => Or.inl rfl,
     fun h => h.elim (fun heq => Or.inl heq.symm) (fun hxy => Or.inr (by
       have h2 := congrArg antipode hxy
       rw [hinv] at h2
       exact h2.symm)),
     fun h1 h2 => by
       rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
       · exact Or.inl rfl
       · exact Or.inr h2
       · exact Or.inr h1
       · left
         have h3 := congrArg antipode h2
         rw [hinv] at h3
         exact h1.trans h3⟩

/-- The antipodal relation on `S^1 × S^3`, identifying `x` with `-x`. -/
public noncomputable def antipodalSetoid : Setoid S1xS3 where
  r := fun x y => x = y ∨ x = antipode y
  iseqv := antipodal_equivalence

/-- The quotient `(S^1 × S^3)/{±1}` by the diagonal antipodal map. -/
public abbrev AntipodalQuot := Quotient antipodalSetoid

/-- A pointwise bilinear form on the tangent spaces of a 4-manifold. -/
@[expose] public noncomputable def TangentBilin (Q' : Type) [TopologicalSpace Q']
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Q'] :=
  (p : Q') → (TangentSpace (𝓡 4) p →ₗ[ℝ] TangentSpace (𝓡 4) p →ₗ[ℝ] ℝ)

/-- A bilinear form has Minkowski signature when equivalent to the standard one. -/
public noncomputable def HasMinkowskiSignature {E : Type} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Prop :=
  ∃ e : E ≃ₗ[ℝ] (Fin 4 → ℝ), ∀ v w, B v w = stdBilin (e v) (e w)

/-- The linear equivalence of `ℝ^{2,4}` given by an invertible `6 × 6` matrix. -/
public noncomputable def equivOf (g : GL (Fin 6) ℝ) : Ambient ≃ₗ[ℝ] Ambient :=
  (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv

-- The identity preserves `B`.
public theorem o24_one_mem :
    ∀ X Y, ambientBilin (equivOf 1 X) (equivOf 1 Y) = ambientBilin X Y := by
  intro X Y
  simp [equivOf]

-- Products of matrices preserving `B` preserve `B`.
public theorem o24_mul_mem {a b : GL (Fin 6) ℝ}
    (ha : ∀ X Y, ambientBilin (equivOf a X) (equivOf a Y) = ambientBilin X Y)
    (hb : ∀ X Y, ambientBilin (equivOf b X) (equivOf b Y) = ambientBilin X Y) :
    ∀ X Y, ambientBilin (equivOf (a * b) X) (equivOf (a * b) Y) = ambientBilin X Y := by
  intro X Y
  have hmul : equivOf (a * b) = equivOf a * equivOf b := by
    simp [equivOf, map_mul, LinearMap.GeneralLinearGroup.toLinearEquiv_mul]
  rw [hmul, mul_apply_eq_comp, mul_apply_eq_comp]
  exact (ha _ _).trans (hb _ _)

-- Inverses of matrices preserving `B` preserve `B`.
public theorem o24_inv_mem {a : GL (Fin 6) ℝ}
    (ha : ∀ X Y, ambientBilin (equivOf a X) (equivOf a Y) = ambientBilin X Y) :
    ∀ X Y, ambientBilin (equivOf a⁻¹ X) (equivOf a⁻¹ Y) = ambientBilin X Y := by
  intro X Y
  have hinv : equivOf a⁻¹ = (equivOf a).symm := by
    simp only [equivOf, map_inv, LinearMap.GeneralLinearGroup.toLinearEquiv_inv]
    rfl
  have h := ha ((equivOf a).symm X) ((equivOf a).symm Y)
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
  rw [hinv]
  exact h.symm

/-- The group `O(2,4)` of invertible matrices preserving `B`, with the subspace topology. -/
public noncomputable def O24 : Subgroup (GL (Fin 6) ℝ) where
  carrier := {g | ∀ X Y, ambientBilin (equivOf g X) (equivOf g Y) = ambientBilin X Y}
  one_mem' := o24_one_mem
  mul_mem' := o24_mul_mem
  inv_mem' := o24_inv_mem

-- The linear map of an element of `O(2,4)` is injective.
public theorem o24_injective (g : O24) :
    Function.Injective (equivOf g.1 : Ambient →ₗ[ℝ] Ambient) :=
  (equivOf g.1).injective

-- An element of `O(2,4)` maps the null quadric to itself.
public theorem o24Act_mem (g : O24) (p : ↥nullQuadric) :
    Projectivization.map (equivOf g.1 : Ambient →ₗ[ℝ] Ambient) (o24_injective g) p.1 ∈
      nullQuadric := by
  obtain ⟨X, hX, heq, hq⟩ := p.2
  have hne : equivOf g.1 X ≠ 0 := by
    intro h0
    apply hX
    have h1 : (equivOf g.1).symm (equivOf g.1 X) = (equivOf g.1).symm 0 := by rw [h0]
    simpa using h1
  refine ⟨equivOf g.1 X, hne, ?_, ?_⟩
  · rw [← heq, Projectivization.map_mk]
    rfl
  · have hB := g.2 X X
    have hquad : ∀ Z : Ambient, ambientQuad Z = ambientBilin Z Z := by
      intro Z
      simp [ambientQuad, ambientBilin]
      ring
    rw [hquad, hB, ← hquad, hq]

/-- The action of `O(2,4)` on `Q` induced by its linear action. -/
public noncomputable def o24Act (g : O24) (p : ↥nullQuadric) : ↥nullQuadric :=
  ⟨Projectivization.map (equivOf g.1 : Ambient →ₗ[ℝ] Ambient) (o24_injective g) p.1,
    o24Act_mem g p⟩

/-- Minkowski space embeds conformally as an open dense subset of the projective null quadric of
`ℝ^{2,4}`, a compact manifold diffeomorphic to `(S^1 × S^3)/{±1\}` with its standard smooth
quotient structure; the complement of the image is the light cone of a single point at infinity.

More precisely: with `η` the Minkowski form on `ℝ^{1,3}`, `q(x, U, V) = η(x, x) - U * V` on
`ℝ^{2,4}` and `Q = {[X] ∈ ℝP^5 : q(X) = 0}`,
(1) `Q` is a smooth compact four-manifold; the quotient map from `S^1 × S^3` (with the product of
the standard sphere manifold structures) to `(S^1 × S^3)/{±1\}` is a smooth local diffeomorphism,
and `Q` is diffeomorphic to that quotient;
(2) `ι(x) = [x : 1 : η(x, x)]` is a smooth embedding with open dense image `{U ≠ 0\}`;
(3) `q` induces a conformal class of Lorentzian metrics on `Q`: around every point of `Q` there is
a smooth section of the null cone whose `B`-pullback is a positive smooth multiple of the
representative `gQ`, and the same holds for every smooth null-cone section; the pullback of the
class along `ι` is the class of `η` (indeed `η` on the nose for the `U = 1` section);
(4) the complement of the image is `{[x : 0 : V] : η(x, x) = 0\}`, the light cone of `[0 : 0 : 1]`.
Moreover `O(2,4)` (as `6 × 6` matrices preserving `B`) acts on `Q` by conformal transformations
with kernel `{±1\}`, and its identity component acts through `SO_0(2,4)/{±1\}`: `-1` lies in the
identity component, the restricted action has kernel exactly `{1, -1}`, and every element of the
identity component acts as a determinant-one element of it does.
For distinct points of `Q`, null separation holds exactly when the projective line through them
lies in `Q`.

Sources: R. Penrose, "Republication of: Conformal treatment of infinity", General Relativity and
Gravitation 43 (2011), 901-922, https://doi.org/10.1007/s10714-010-1110-5 ;
R. Penrose and W. Rindler, Spinors and Space-Time, Volume 2, Cambridge University Press, 1986,
Chapter 9, https://doi.org/10.1017/CBO9780511524486 ;
S. A. Huggett and K. P. Tod, An Introduction to Twistor Theory, 2nd edition, Cambridge University
Press, 1994, https://doi.org/10.1017/CBO9780511624018 ;
A. Jadczyk, "Conformally Compactified Minkowski Space", Mathematics 14 (2026), 1228,
https://doi.org/10.3390/math14071228 ;
T. Adamo, "Lectures on twistor theory", PoS Modave2017, 003 (2018), arXiv:1712.02196v2. -/
public theorem_wanted minkowski_conformal_compactification :
  ∃ _cQ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) ↥nullQuadric,
    letI := _cQ;
    ∃ _mQ : IsManifold (𝓡 4) ∞ ↥nullQuadric,
      ∃ _cN : ChartedSpace (EuclideanSpace ℝ (Fin 4)) AntipodalQuot,
        letI := _cN;
        ∃ _mN : IsManifold (𝓡 4) ∞ AntipodalQuot,
          ∃ (gQ : TangentBilin ↥nullQuadric) (Ω : Minkowski → ℝ),
            (∀ x, 0 < Ω x) ∧
            ContDiff ℝ ∞ Ω ∧
            CompactSpace ↥nullQuadric ∧
            IsLocalDiffeomorph ((𝓡 1).prod (𝓡 3)) (𝓡 4) ∞
              (Quotient.mk antipodalSetoid) ∧
            Nonempty (↥nullQuadric ≃ₘ⟮𝓡 4, 𝓡 4⟯ AntipodalQuot) ∧
            Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4) ∞ iota ∧
            Set.range iota = {p | p.val ∈ U_nonzero} ∧
            IsOpen (Set.range iota) ∧ Dense (Set.range iota) ∧
            (∀ p, HasMinkowskiSignature (gQ p)) ∧
            (∀ p₀ : ↥nullQuadric, ∃ U : Set ↥nullQuadric, p₀ ∈ U ∧ IsOpen U ∧
              ∃ s : ↥nullQuadric → Ambient, ContMDiffOn (𝓡 4) 𝓘(ℝ, Ambient) ∞ s U ∧
                (∀ p ∈ U, ∃ hne : s p ≠ 0, ambientQuad (s p) = 0 ∧
                  Projectivization.mk ℝ (s p) hne = p.val) ∧
                ∃ Λsec : ↥nullQuadric → ℝ, ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ Λsec U ∧
                  (∀ p ∈ U, 0 < Λsec p) ∧
                  ∀ p ∈ U, ∀ v w,
                    ambientBilin (mfderiv (𝓡 4) 𝓘(ℝ, Ambient) s p v)
                      (mfderiv (𝓡 4) 𝓘(ℝ, Ambient) s p w) = (Λsec p) ^ 2 * gQ p v w) ∧
            (∀ (U : Set ↥nullQuadric) (_ : IsOpen U) (s : ↥nullQuadric → Ambient),
              ContMDiffOn (𝓡 4) 𝓘(ℝ, Ambient) ∞ s U →
              (∀ p ∈ U, ∃ hne : s p ≠ 0, ambientQuad (s p) = 0 ∧
                Projectivization.mk ℝ (s p) hne = p.val) →
              ∃ Λsec : ↥nullQuadric → ℝ, ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ Λsec U ∧
                (∀ p ∈ U, 0 < Λsec p) ∧
                ∀ p ∈ U, ∀ v w,
                  ambientBilin (mfderiv (𝓡 4) 𝓘(ℝ, Ambient) s p v)
                    (mfderiv (𝓡 4) 𝓘(ℝ, Ambient) s p w) = (Λsec p) ^ 2 * gQ p v w) ∧
            (∀ x v w,
              gQ (iota x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4) iota x v)
                (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4) iota x w) =
                (Ω x) ^ 2 * minkowskiBilin v w) ∧
            (∀ x v w,
              ambientBilin (fderiv ℝ iotaRep x v) (fderiv ℝ iotaRep x w) =
                minkowskiBilin v w) ∧
            (Set.range iota)ᶜ =
              {p | ∃ (x : Minkowski) (V : ℝ) (hV : repvec x 0 V ≠ 0),
                Projectivization.mk ℝ (repvec x 0 V) hV = p.val ∧ minkowskiQuad x = 0} ∧
            (Set.range iota)ᶜ = {p | NullSeparated p.val pointAtInfinity} ∧
            (∀ g : O24,
              ∃ Φ : ↥nullQuadric ≃ₘ⟮𝓡 4, 𝓡 4⟯ ↥nullQuadric,
                (∀ p, Φ p = o24Act g p) ∧
                ∃ Λ : ↥nullQuadric → ℝ,
                  (∀ p, 0 < Λ p) ∧
                  ContMDiff (𝓡 4) 𝓘(ℝ) ∞ Λ ∧
                  ∀ p v w,
                    gQ (Φ p) (mfderiv (𝓡 4) (𝓡 4) Φ p v) (mfderiv (𝓡 4) (𝓡 4) Φ p w) =
                      (Λ p) ^ 2 * gQ p v w) ∧
            (∀ g : O24,
              (∀ p : ↥nullQuadric, o24Act g p = p) ↔
                ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ∀ X, equivOf g.1 X = c • X) ∧
            (∃ mneg : O24, (∀ X, equivOf mneg.1 X = -X) ∧
              mneg ∈ Subgroup.connectedComponentOfOne O24 ∧
              (∀ g : O24, g ∈ Subgroup.connectedComponentOfOne O24 →
                ((∀ p : ↥nullQuadric, o24Act g p = p) ↔ g = 1 ∨ g = mneg)) ∧
              ∀ g : O24, g ∈ Subgroup.connectedComponentOfOne O24 →
                ∃ h : O24, h ∈ Subgroup.connectedComponentOfOne O24 ∧
                  Matrix.GeneralLinearGroup.det h.1 = 1 ∧
                  ∀ p : ↥nullQuadric, o24Act h p = o24Act g p) ∧
            ∀ p r : ↥nullQuadric, p ≠ r →
              (NullSeparated p.val r.val ↔
                ∀ (X Y : Ambient) (hX : X ≠ 0) (hY : Y ≠ 0) (a b : ℝ)
                  (hne : a • X + b • Y ≠ 0),
                  Projectivization.mk ℝ X hX = p.val →
                    Projectivization.mk ℝ Y hY = r.val →
                      Projectivization.mk ℝ (a • X + b • Y) hne ∈ nullQuadric)

end WantedExt.Physics
