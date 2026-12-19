/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Group.SchemeTangentSpaceSmooth
public import MathlibExt.AlgebraicGeometry.Group.SchemeTangentSpaceDualNumbers

/-!
# The tangent space at the identity of a group scheme

For a group scheme `G` over a field `k`, the tangent space `Lie(G) = T_e G = (𝔪_e/𝔪_e²)^∨` at the
identity: the residue field at the identity, the description of `Lie(G)` by dual-number points,
the differential of a morphism preserving the identity as post-composition of dual-number points,
and the dimension of `Lie(G)` for smooth `G`.

## Main results

* `AlgebraicGeometry.GrpObj.tangentSpaceAtIdentity_properties`.

Reference: the Stacks project, version of 14 July 2026 (commit `4ac4815`), Varieties, Section
33.16 (Tags 0B28, 0B2C, 0B2D, 0B2E and 0B2F) and Morphisms, Tag 02G1; J. S. Milne, *Abelian
Varieties*, version 2.0, the proof of Theorem I.7.2, p. 33.
-/

public section

open CategoryTheory MonoidalCategory MonObj IsLocalRing

namespace AlgebraicGeometry

universe u

attribute [local instance] Scheme.stalkAlgebra

variable {k : Type u} [Field k]

-- The dual-number point of `dφ_p v` is the dual-number point of `v` followed by `φ`.
private lemma tangentSpaceEquivDualNumberPoints_differential {X Y : Over (Spec (.of k))}
    (φ : X ⟶ Y) (p : 𝟙_ (Over (Spec (.of k))) ⟶ X) (v : Scheme.tangentSpace X p) :
    (Scheme.tangentSpaceEquivDualNumberPoints (p ≫ φ) (Scheme.Hom.differential φ p v)).1 =
      (Scheme.tangentSpaceEquivDualNumberPoints p v).1 ≫ φ.left := by
  have halg : dualCotangentSpaceEquivAlgHomDualNumber
      (Scheme.surjective_algebraMap_residueField_pointOfSection (p ≫ φ))
        (Scheme.Hom.differential φ p v) =
      (dualCotangentSpaceEquivAlgHomDualNumber
        (Scheme.surjective_algebraMap_residueField_pointOfSection p) v).comp
        (Scheme.Hom.stalkAlgHom φ (Scheme.pointOfSection p)) := by
    refine (Equiv.eq_symm_apply _).1 ?_
    refine LinearMap.ext fun w => ?_
    obtain ⟨m, rfl⟩ := Ideal.toCotangent_surjective _ w
    exact (dualCotangentSpaceEquivAlgHomDualNumber_apply_snd _ v
      ⟨_, Scheme.Hom.maximalIdeal_le_comap_stalkAlgHom φ (Scheme.pointOfSection p) m.2⟩).symm.trans
      (dualCotangentSpaceEquivAlgHomDualNumber_symm_apply_toCotangent
        (Scheme.surjective_algebraMap_residueField_pointOfSection (p ≫ φ))
        ((dualCotangentSpaceEquivAlgHomDualNumber
          (Scheme.surjective_algebraMap_residueField_pointOfSection p) v).comp
          (Scheme.Hom.stalkAlgHom φ (Scheme.pointOfSection p))) m).symm
  rw [Scheme.tangentSpaceEquivDualNumberPoints_apply_coe,
    Scheme.tangentSpaceEquivDualNumberPoints_apply_coe, halg, Category.assoc,
    ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc, ← Spec.map_comp]
  rfl

-- Transport of dual-number points along an equality of `k`-points.
private lemma tangentSpaceEquivDualNumberPoints_tangentSpaceCongr {X : Over (Spec (.of k))}
    {p q : 𝟙_ (Over (Spec (.of k))) ⟶ X} (h : p = q) (w : Scheme.tangentSpace X p) :
    (Scheme.tangentSpaceEquivDualNumberPoints q (Scheme.tangentSpaceCongr h w)).1 =
      (Scheme.tangentSpaceEquivDualNumberPoints p w).1 := by
  subst h
  rfl

/-- **Tangent space at the identity of a group scheme.** Let `G` be a group scheme over a field `k`
with identity `e : Spec k → G`, and let `Lie(G) = T_e G = (𝔪_e/𝔪_e²)^∨` be its tangent space at
the identity, the `k`-dual of the cotangent space of the local ring `𝒪_{G,e}` (`GrpObj.lie`).

1. The residue field of `𝒪_{G,e}` is `k`.
2. `Lie(G)` is in bijection with the set of morphisms `Spec k[ε] → G` over `k`, with `ε² = 0`,
   restricting to `e` on `Spec k`: the bijection `Scheme.tangentSpaceEquivDualNumberPoints` sends
   `v` to `Spec k[ε] → Spec 𝒪_{G,e} → G` for a `k`-algebra map `φ : 𝒪_{G,e} → k[ε]` whose
   `ε`-coefficient at every `m ∈ 𝔪_e` is `v([m])`.
3. A morphism of `k`-schemes `α : G → H` to a group scheme `H` with `α ∘ e = e` has a differential
   `dα_e : T_e G → T_e H`, the dual of the map of cotangent spaces induced by the local ring map
   `𝒪_{H,e} → 𝒪_{G,e}` (`Scheme.Hom.differential`). Under the bijections of part 2, `dα_e` is
   post-composition with `α`: the point of `dα_e(v)` is the point of `v` followed by `α`.
4. For `G` smooth of relative dimension `d` over `k`, `T_e G` has dimension `d` over `k`.

Source: the Stacks project at commit `4ac4815d5a00dc2eacab7824cf4e4baafe2773ac` (14 July 2026);
J. S. Milne, *Abelian Varieties*, version 2.0 (March 2008).
* Part 1 is derived here from `e` being a section of the structure morphism `G → Spec k`.
  No source cited here states this step.
* Part 2: Tag 0B2C defines the tangent space `T_{X/S,x}` as the set of morphisms
  `Spec κ(x)[ε] → X` over `S` extending the canonical `Spec κ(x) → X`. Tag 0B2D identifies it
  with `Hom_{𝒪_{X,x}}(Ω_{X/S,x}, κ(x))`; its proof writes a `k`-algebra map `A → κ[ε]` as
  `c + D ε` with `D` a derivation. Tag 0B2E, when `κ(x) = κ(s)`, identifies it with the
  `κ(x)`-dual of `𝔪_x/(𝔪_x² + 𝔪_s 𝒪_{X,x})`, which is `𝔪_e/𝔪_e²` here as `S = Spec k`.
* Part 3: Tag 0B2F gives, for a morphism `f : X → Y` over `S` and `x ∈ X` with
  `κ(f(x)) = κ(x)`, a natural linear map `df : T_{X/S,x} → T_{Y/S,f(x)}`, dual to the map
  `Ω_{Y/S,f(x)} ⊗ κ(f(x)) → Ω_{X/S,x} ⊗ κ(x)` (its proof is omitted there). In the proof of
  Theorem I.7.2, p. 33, Milne notes that the differential of a homomorphism `α : A → B` of
  abelian varieties is a linear map `(dα)_0 : Tgt_0(A) → Tgt_0(B)`. The post-composition
  description is derived here. No source cited here states this step.
* Part 4: Tag 02G1 states that for a smooth morphism `f : X → S`, `Ω_{X/S}` is finite locally
  free with `rank_x(Ω_{X/S}) = dim_x(X_{f(x)})`; Tag 0B2E identifies `𝔪_e/𝔪_e²` with
  `Ω_{G/k,e} ⊗ κ(e)`. -/
theorem GrpObj.tangentSpaceAtIdentity_properties (G : Over (Spec (.of k))) [GrpObj G] :
    Function.Surjective (algebraMap k
        (ResidueField (G.left.presheaf.stalk (Scheme.pointOfSection η[G])))) ∧
    (∀ v : GrpObj.lie G,
      ∃ φ : G.left.presheaf.stalk (Scheme.pointOfSection η[G]) →ₐ[k] DualNumber k,
        (∀ m : maximalIdeal (G.left.presheaf.stalk (Scheme.pointOfSection η[G])),
          (φ m).snd = v ((maximalIdeal _).toCotangent m)) ∧
        (Scheme.tangentSpaceEquivDualNumberPoints η[G] v).1 =
          Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
            G.left.fromSpecStalk (Scheme.pointOfSection η[G])) ∧
    (∀ (H : Over (Spec (.of k))) [GrpObj H] (α : G ⟶ H) (hα : η[G] ≫ α = η[H])
        (v : GrpObj.lie G),
      (Scheme.tangentSpaceEquivDualNumberPoints η[H]
          (Scheme.tangentSpaceCongr hα (Scheme.Hom.differential α η[G] v))).1 =
        (Scheme.tangentSpaceEquivDualNumberPoints η[G] v).1 ≫ α.left) ∧
    ∀ (d : ℕ) [SmoothOfRelativeDimension d G.hom], Module.rank k (GrpObj.lie G) = d :=
  ⟨Scheme.surjective_algebraMap_residueField_pointOfSection η[G],
    fun v => ⟨dualCotangentSpaceEquivAlgHomDualNumber
        (Scheme.surjective_algebraMap_residueField_pointOfSection η[G]) v,
      fun m => dualCotangentSpaceEquivAlgHomDualNumber_apply_snd _ v m,
      Scheme.tangentSpaceEquivDualNumberPoints_apply_coe η[G] v⟩,
    fun _ _ α hα v => (tangentSpaceEquivDualNumberPoints_tangentSpaceCongr hα _).trans
      (tangentSpaceEquivDualNumberPoints_differential α η[G] v),
    fun d _ => Scheme.rank_tangentSpace_of_smoothOfRelativeDimension d η[G]⟩

end AlgebraicGeometry
