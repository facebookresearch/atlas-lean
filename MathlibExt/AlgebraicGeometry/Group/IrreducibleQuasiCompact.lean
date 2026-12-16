/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.Topology.Sober
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.ResidueField
import MathlibExt.AlgebraicGeometry.GroupSchemeTranslates

/-!
# Irreducible group schemes are quasi-compact

* `AlgebraicGeometry.compactSpace_of_irreducibleSpace_of_grpObj`: a group scheme over a field whose
  underlying space is irreducible is quasi-compact.

Let `V` be a nonempty affine open and `ξ` the generic point. For a point `g`, the translate `g V`
(`isOpen_range_mul_of_grpObj`) is a nonempty open set, so it contains `ξ`, and so does `V`. On the
open subscheme of `Spec κ(g) ×_k V` where the product lands in `V`, `g` is a quotient `a b⁻¹` of two
points of `V`. So `G` is the image of the affine `V ×_k V` under `(a, b) ↦ a b⁻¹`.

Reference: the Stacks project, Groupoid Schemes, Lemma 39.7.9 (Tag 0B7P). The proof there first
passes to a large algebraically closed field, where `G` is Jacobson with rational closed points; the
argument here uses the generic point instead and needs no base change.
-/

@[expose] public section


open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {G : Scheme.{u}}

/-- **Irreducible group schemes are quasi-compact.** A group scheme over a field whose underlying
space is irreducible is quasi-compact. -/
theorem compactSpace_of_irreducibleSpace_of_grpObj (f : G ⟶ Spec (.of k)) [GrpObj (Over.mk f)]
    [IrreducibleSpace G] : CompactSpace G := by
  obtain ⟨x⟩ : Nonempty G := inferInstance
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    G.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let V' : G.Opens := V
  have : IsAffine V'.toScheme := hV
  let Q := Over.mk (V'.ι ≫ f)
  let ιV : Q ⟶ Over.mk f := Over.homMk V'.ι rfl
  -- the division map `V ×_k V ⟶ G`, `(a, b) ↦ a * b⁻¹`
  let D : Q ⊗ Q ⟶ Over.mk f := (fst Q Q ≫ ιV) * (snd Q Q ≫ ιV)⁻¹
  have : CompactSpace (Q ⊗ Q).left := by
    have : IsAffine Q.left := (inferInstance : IsAffine V'.toScheme)
    have : IsAffine (pullback Q.hom Q.hom) := inferInstance
    change CompactSpace ↥(pullback Q.hom Q.hom)
    infer_instance
  suffices h : Set.range D.left = Set.univ by
    rw [← isCompact_univ_iff, ← h]
    exact isCompact_range D.left.continuous
  refine Set.eq_univ_of_forall fun g => ?_
  let a : Spec (G.residueField g) ⟶ G := G.fromSpecResidueField g
  have ha (t : Spec (G.residueField g)) : a t = g := by
    have : a t ∈ Set.range a := ⟨t, rfl⟩
    rwa [Scheme.range_fromSpecResidueField] at this
  let T := Over.mk (a ≫ f)
  let A : T ⟶ Over.mk f := Over.homMk a rfl
  let Φ := (A ⊗ₘ ιV) ≫ μ
  have hΦ : Φ = (fst T Q ≫ A) * (snd T Q ≫ ιV) := by
    simp only [Φ, ← lift_fst_comp_snd_comp, Hom.mul_def]
  -- the generic point lies in the open translate `g V` and in `V`
  let ξ := genericPoint G
  have hξ (W : Set G) (hW : IsOpen W) (hne : W.Nonempty) : ξ ∈ W :=
    ((genericPoint_spec G).mem_open_set_iff hW).2 (by simpa using hne)
  obtain ⟨ζ, hζ⟩ : ξ ∈ Set.range Φ.left := by
    refine hξ _ (isOpen_range_mul_of_grpObj f a V') ?_
    obtain ⟨t⟩ : Nonempty (Spec (G.residueField g)) := inferInstance
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := a ≫ f) (g := V'.ι ≫ f)
      t (⟨x, hxV⟩ : V'.toScheme) (Subsingleton.elim _ _)
    exact ⟨_, z, rfl⟩
  have hξV : ξ ∈ V' := hξ _ V'.isOpen ⟨x, hxV⟩
  -- restrict to the open subscheme where the product lands in `V`
  let O : (T ⊗ Q).left.Opens := Φ.left ⁻¹ᵁ V'
  have hζO : ζ ∈ O := by
    change Φ.left ζ ∈ V'
    rw [hζ]
    exact hξV
  let S' := Over.mk (O.ι ≫ (T ⊗ Q).hom)
  let J : S' ⟶ T ⊗ Q := Over.homMk O.ι rfl
  have hsub : Set.range (O.ι ≫ Φ.left) ⊆ Set.range V'.ι := by
    rw [V'.range_ι]
    rintro _ ⟨w, rfl⟩
    exact w.2
  let c := IsOpenImmersion.lift V'.ι _ hsub
  have hc : c ≫ V'.ι = O.ι ≫ Φ.left := IsOpenImmersion.lift_fac _ _ _
  let cO : S' ⟶ Q := Over.homMk c (by
    change c ≫ V'.ι ≫ f = O.ι ≫ (T ⊗ Q).hom
    have h1 : Φ.left ≫ f = (T ⊗ Q).hom := Over.w Φ
    rw [← Category.assoc, hc, Category.assoc, h1])
  have hcO : cO ≫ ιV = J ≫ Φ := by
    ext1
    exact hc
  have key : J ≫ fst T Q ≫ A = lift cO (J ≫ snd T Q) ≫ D := by
    have h1 : J ≫ Φ = (J ≫ fst T Q ≫ A) * (J ≫ snd T Q ≫ ιV) := by
      rw [hΦ, comp_mul]
    simp only [D, comp_mul, GrpObj.comp_inv, lift_fst_assoc, lift_snd_assoc, hcO, h1,
      Category.assoc, mul_inv_cancel_right]
  refine ⟨(lift cO (J ≫ snd T Q)).left (show S'.left from ⟨ζ, hζO⟩), ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ← key]
  simp only [Over.comp_left]
  exact ha _

end AlgebraicGeometry
