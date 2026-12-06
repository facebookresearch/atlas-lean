/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import
  MathlibExt.AlgebraicTopology.CosimplicialObject.PairwiseNeighbourFirstOrderDegeneracyKernel

/-!
# The kernel of first-order displacement rebasing

For a simplex injection, the coefficient at the image of a nonzero vertex recovers the
original coefficient: the basepoint correction is in a different block. Factoring any
simplex map through its image then identifies the kernel with the linear span of
same-label differences between vertices in a common fiber.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace PairwiseNeighbour

universe u v

variable (R : Type u) [CommRing R] (ι : Type v) {K L : SimplexCategory}

private theorem vector_apply [DecidableEq ι] (v : Fin (L.len + 1)) (b : Fin L.len) (j i : ι) :
    displacementVector R ι L v j (b, i) = if v = b.succ ∧ j = i then 1 else 0 := by
  rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨a, rfl⟩
  · simp [Ne.symm (Fin.succ_ne_zero b)]
  · simp [Finsupp.single_apply, Prod.mk.injEq]

/-- At the image of a nonzero vertex of a simplex injection, the rebased coefficient is
exactly the original coefficient with the same label. -/
theorem rebaseLinear_apply_of_injective (θ : K ⟶ L) (hθ : Function.Injective θ.toOrderHom)
    (b : Fin K.len) (c : Fin L.len) (hc : θ.toOrderHom b.succ = c.succ)
    (i : ι) (x : (Fin K.len × ι) →₀ R) : rebaseLinear R ι θ x (c, i) = x (b, i) := by
  classical
  have hzero : θ.toOrderHom 0 ≠ c.succ := fun he ↦ Fin.succ_ne_zero b (hθ (hc.trans he.symm))
  have himage (a : Fin K.len) : θ.toOrderHom a.succ = c.succ ↔ a = b :=
    ⟨fun h ↦ Fin.succ_injective _ (hθ (h.trans hc.symm)), fun h ↦ h ▸ hc⟩
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]; rfl
  | add x y hx hy => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hx, hy]
  | single p a =>
    obtain ⟨d, j⟩ := p
    rw [rebaseLinear, Finsupp.linearCombination_single, Finsupp.smul_apply, Finsupp.sub_apply,
      vector_apply, vector_apply]
    by_cases h : d = b <;> by_cases hl : j = i <;>
      simp [himage, hzero, h, hl, Prod.mk.injEq, smul_eq_mul]

/-- An injective simplex map induces an injective map on free displacement modules. -/
theorem rebaseLinear_injective (θ : K ⟶ L) (hθ : Function.Injective θ.toOrderHom) :
    Function.Injective (rebaseLinear R ι θ) := by
  intro x y hxy
  ext ⟨b, i⟩
  have hn : θ.toOrderHom b.succ ≠ 0 := by
    intro hz
    have hle := θ.toOrderHom.monotone (Fin.zero_le b.succ)
    rw [hz] at hle
    have hb : θ.toOrderHom 0 = 0 := le_antisymm hle (Fin.zero_le _)
    exact Fin.succ_ne_zero b (hθ (hz.trans hb.symm))
  obtain ⟨c, hc⟩ := Fin.exists_succ_eq.mpr hn
  rw [← rebaseLinear_apply_of_injective R ι θ hθ b c hc.symm i x,
    ← rebaseLinear_apply_of_injective R ι θ hθ b c hc.symm i y, hxy]

private theorem fiberDifferences_comp {J : SimplexCategory} (p : K ⟶ J) (m : J ⟶ L)
    (hm : Function.Injective m.toOrderHom) :
    fiberDisplacementDifferences R ι (p ≫ m) = fiberDisplacementDifferences R ι p := by
  ext x
  constructor
  · rintro ⟨v, w, i, h, rfl⟩
    exact ⟨v, w, i, hm h, rfl⟩
  · rintro ⟨v, w, i, h, rfl⟩
    exact ⟨v, w, i, congrArg m.toOrderHom h, rfl⟩

/-- For any simplex map, the kernel of first-order displacement rebasing is the span of the
same-label differences of vertex displacements in each fiber, taking vertex zero to zero. -/
theorem ker_rebaseLinear_eq_span_fiberDifferences_of_hom (θ : K ⟶ L) :
    LinearMap.ker (rebaseLinear R ι θ) =
      Submodule.span R (fiberDisplacementDifferences R ι θ) := by
  let p := factorThruImage θ
  let m := image.ι θ
  have hfac : p ≫ m = θ := image.fac θ
  have hp : Function.Surjective p.toOrderHom := SimplexCategory.epi_iff_surjective.mp (by
    dsimp [p]; infer_instance)
  have hm : Function.Injective m.toOrderHom := SimplexCategory.mono_iff_injective.mp (by
    dsimp [m]; infer_instance)
  calc
    LinearMap.ker (rebaseLinear R ι θ) = LinearMap.ker (rebaseLinear R ι p) := by
      have hmap : rebaseLinear R ι θ = (rebaseLinear R ι m).comp (rebaseLinear R ι p) :=
        (congrArg (fun f : K ⟶ L ↦ rebaseLinear R ι f) hfac.symm).trans
          (rebaseLinear_comp R ι p m)
      rw [hmap]
      ext x
      simp only [LinearMap.mem_ker, LinearMap.comp_apply]
      constructor
      · intro h
        apply rebaseLinear_injective R ι m hm
        exact h.trans (map_zero _).symm
      · intro h
        rw [h, map_zero]
    _ = Submodule.span R (fiberDisplacementDifferences R ι p) :=
      ker_rebaseLinear_eq_span_fiberDifferences R ι p hp
    _ = Submodule.span R (fiberDisplacementDifferences R ι θ) := by
      exact congrArg (Submodule.span R) ((fiberDifferences_comp R ι p m hm).symm.trans
        (congrArg (fun f : K ⟶ L ↦ fiberDisplacementDifferences R ι f) hfac))

end PairwiseNeighbour
