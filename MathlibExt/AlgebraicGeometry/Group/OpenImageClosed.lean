/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.AlgebraicGeometry.PullbackCarrier
import MathlibExt.AlgebraicGeometry.GroupSchemeTranslates

/-!
# Open images of homomorphisms of group schemes are closed

* `AlgebraicGeometry.isClosed_range_of_isOpen_range_of_isMonHom`: for a homomorphism `ψ : G' ⟶ G`
  of group schemes over a field, if the image of `ψ` is open, then it is closed.

For a point `z` outside the image `U` of `ψ`, the image of `Spec κ(z) ×_k U ⟶ G`, `(t, u) ↦ z(t) u`,
is open (`isOpen_range_mul_of_grpObj`), contains `z`, and misses `U`: if `z(t) u` lay in `U`, then
after a base change both `u` and `z(t) u` come from `G'`, and so does `z(t)`.

Reference: the Stacks project, Groupoid Schemes, Lemma 39.7.7 (Tag 047S).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {G G' : Scheme.{u}} {f : G ⟶ Spec (.of k)}
  {f' : G' ⟶ Spec (.of k)} [GrpObj (Over.mk f)] [GrpObj (Over.mk f')]

-- A morphism `y : S ⟶ G` over `k` whose value at `p` lies in the image of the homomorphism `ψ`
-- lifts through `ψ` after a base change `e : S' ⟶ S` whose image contains `p`. Public for the
-- closed-immersion criterion for immersions of group schemes.
omit [GrpObj (Over.mk f)] [GrpObj (Over.mk f')] in
lemma exists_lift_comp_eq_of_mem_range (ψ : Over.mk f' ⟶ Over.mk f) {S : Over (Spec (.of k))}
    (y : S ⟶ Over.mk f) (p : S.left) (hp : y.left p ∈ Set.range ψ.left) :
    ∃ (S' : Over (Spec (.of k))) (e : S' ⟶ S) (y' : S' ⟶ Over.mk f') (p' : S'.left),
      e.left p' = p ∧ y' ≫ ψ = e ≫ y := by
  obtain ⟨x, hx⟩ := hp
  obtain ⟨q, hq1, hq2⟩ := Scheme.Pullback.exists_preimage_pullback x p hx
  refine ⟨Over.mk (pullback.snd ψ.left y.left ≫ S.hom), Over.homMk (pullback.snd _ _) rfl,
    Over.homMk (pullback.fst _ _) ?_, q, hq2, ?_⟩
  · have h1 : ψ.left ≫ f = f' := Over.w ψ
    have h2 : y.left ≫ f = S.hom := Over.w y
    change pullback.fst ψ.left y.left ≫ f' = pullback.snd ψ.left y.left ≫ S.hom
    refine (congrArg (pullback.fst ψ.left y.left ≫ ·) h1).symm.trans ?_
    rw [← Category.assoc, pullback.condition, Category.assoc, h2]
  · ext1
    simp [pullback.condition]

/-- **Open images of homomorphisms of group schemes are closed.** Let `ψ : G' ⟶ G` be a
homomorphism of group schemes over a field `k`. If the image of `ψ` is open in `G`, then it is
also closed. -/
theorem isClosed_range_of_isOpen_range_of_isMonHom (ψ : Over.mk f' ⟶ Over.mk f) [IsMonHom ψ]
    (h : IsOpen (Set.range ψ.left)) : IsClosed (Set.range ψ.left) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro z hz
  let U : G.Opens := ⟨Set.range ψ.left, h⟩
  let a : Spec (G.residueField z) ⟶ G := G.fromSpecResidueField z
  let A : Over.mk (a ≫ f) ⟶ Over.mk f := Over.homMk a rfl
  let ιU : Over.mk (U.ι ≫ f) ⟶ Over.mk f := Over.homMk U.ι rfl
  let Φ := (A ⊗ₘ ιU) ≫ μ
  have ha (t : Spec (G.residueField z)) : a t = z := by
    have : a t ∈ Set.range a := ⟨t, rfl⟩
    rwa [Scheme.range_fromSpecResidueField] at this
  have hΦ : Φ = lift (fst _ _ ≫ A) (snd _ _ ≫ ιU) ≫ μ := by
    simp only [Φ, ← lift_fst_comp_snd_comp]
  refine ⟨Set.range Φ.left, ?_, isOpen_range_mul_of_grpObj f a U, ?_⟩
  · rintro _ ⟨ξ, rfl⟩ hw
    let uc := snd (Over.mk (a ≫ f)) (Over.mk (U.ι ≫ f)) ≫ ιU
    have huc : uc.left ξ ∈ Set.range ψ.left := by
      change U.ι ((snd (Over.mk (a ≫ f)) (Over.mk (U.ι ≫ f))).left ξ) ∈ (U : Set G)
      exact Subtype.prop _
    obtain ⟨S₁, e₁, g₁, ξ₁, he₁, hg₁⟩ := exists_lift_comp_eq_of_mem_range ψ uc ξ huc
    obtain ⟨S₂, e₂, g₂, ξ₂, he₂, hg₂⟩ := exists_lift_comp_eq_of_mem_range ψ (e₁ ≫ Φ) ξ₁ (by
      rw [Over.comp_left, Scheme.Hom.comp_apply, he₁]; exact hw)
    have key : e₂ ≫ e₁ ≫ fst _ _ ≫ A = (g₂ * (e₂ ≫ g₁)⁻¹) ≫ ψ := by
      have h1 : e₂ ≫ e₁ ≫ Φ = (e₂ ≫ e₁ ≫ fst _ _ ≫ A) * (e₂ ≫ e₁ ≫ uc) := by
        rw [hΦ, Hom.mul_def, comp_lift_assoc, comp_lift_assoc]
      rw [mul_comp, GrpObj.inv_comp, Category.assoc, hg₁, hg₂, ← Category.assoc, h1,
        mul_inv_cancel_right]
      simp only [Category.assoc]
    apply hz
    obtain ⟨t⟩ : Nonempty (Spec (G.residueField z)) := inferInstance
    refine ⟨(g₂ * (e₂ ≫ g₁)⁻¹).left ξ₂, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ← key]
    simp only [Over.comp_left, Scheme.Hom.comp_apply]
    exact ha _
  · -- `z = a(t) * e` lies in the image
    have hsub : Set.range ψ.left ⊆ Set.range U.ι := by rw [U.range_ι]; rfl
    let ψU' : G' ⟶ U := IsOpenImmersion.lift U.ι ψ.left hsub
    have hψU' : ψU' ≫ U.ι = ψ.left := IsOpenImmersion.lift_fac _ _ _
    let ψU : Over.mk f' ⟶ Over.mk (U.ι ≫ f) := Over.homMk ψU' (by
      change ψU' ≫ U.ι ≫ f = f'
      rw [← Category.assoc, hψU']
      exact Over.w ψ)
    have hψ : ψU ≫ ιU = ψ := by
      ext1
      exact hψU'
    let σ : Over.mk (a ≫ f) ⟶ Over.mk (a ≫ f) ⊗ Over.mk (U.ι ≫ f) :=
      lift (𝟙 _) (toUnit _ ≫ η ≫ ψU)
    have hσ : σ ≫ Φ = A := by
      rw [hΦ, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.id_comp, Category.assoc,
        Category.assoc, hψ, IsMonHom.one_hom, ← Hom.one_def, ← Hom.mul_def, _root_.mul_one]
    obtain ⟨t⟩ : Nonempty (Spec (G.residueField z)) := inferInstance
    refine ⟨σ.left t, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hσ]
    exact ha t

end AlgebraicGeometry
