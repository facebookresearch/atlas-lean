/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChainComplex.IntegralBlocks.Pieces
import Mathlib.Tactic

/-!
# The coproduct of the Smith pieces of a two-term complex
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace ChainComplex.AdjacentBlocks
universe u
variable {R : Type u} [CommRing R] {U V : ModuleCat.{u} R} (f : U ⟶ V) [Mono f]
variable {I : Type} {m : ℕ} (b : Module.Basis.SmithNormalForm f.hom.range I m) (n : ℕ)

private abbrev degreeCofan (k : ℕ) := Cofan.mk ((double f (step n)).X k) fun j =>
  (pieceLeg f b n j).f k

private def topColimit : IsColimit (degreeCofan f b n (n + 1)) := by
  let e := doubleXIso₀ f (step n)
  let h (j : Fin m) := doubleXIso₀ (multiplier (b.a j)) (step n)
  apply basisCoproduct ((upperBasis f b).map e.symm.toLinearEquiv) _ Sum.inl h
  · intro j; rw [pair_upper, Module.Basis.map_apply]
    change e.inv (LinearMap.toSpanSingleton R U _ ((h j).hom ((h j).inv 1))) = _
    rw [Iso.inv_hom_id_apply, LinearMap.toSpanSingleton_apply_one]; rfl
  · rintro (j | i)
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr (isZero_single_obj_X _ n _ (n + 1) (by omega))

private def labels : slot f b ≃ I := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective b.f b.f.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range b.f))

private abbrev lowUnit : ∀ j, (piece f b n j).X n ≅ ModuleCat.of R R
  | .inl j => doubleXIso₁ (multiplier (b.a j)) (step n) (by omega)
  | .inr _ => singleObjXSelf (.down ℕ) n (ModuleCat.of R R)

private def lowColimit : IsColimit (degreeCofan f b n n) := by
  let e := doubleXIso₁ f (step n) (by omega)
  let bas := (b.bM.reindex (labels f b).symm).map e.symm.toLinearEquiv
  apply basisCoproduct bas _ id (lowUnit f b n)
  · rintro (j | i)
    · change ((pieceLeg f b n (.inl j)).f n) _ = _
      rw [pair_lower]; change e.inv (LinearMap.toSpanSingleton R V _
        ((lowUnit f b n (.inl j)).hom ((lowUnit f b n (.inl j)).inv 1))) = _
      rw [Iso.inv_hom_id_apply, LinearMap.toSpanSingleton_apply_one]
      simp only [bas, Module.Basis.map_apply, Module.Basis.reindex_apply, Equiv.symm_symm]
      rfl
    · change ((pieceLeg f b n (.inr i)).f n) _ = _
      rw [solo_lower]; change e.inv (LinearMap.toSpanSingleton R V _
        ((lowUnit f b n (.inr i)).hom ((lowUnit f b n (.inr i)).inv 1))) = _
      rw [Iso.inv_hom_id_apply, LinearMap.toSpanSingleton_apply_one]
      simp only [bas, Module.Basis.map_apply, Module.Basis.reindex_apply, Equiv.symm_symm]
      rfl
  · exact fun j => Or.inl ⟨j, rfl⟩

private def zeroColimit (k : ℕ) (hu : k ≠ n + 1) (hl : k ≠ n) :
    IsColimit (degreeCofan f b n k) := by
  refine Cofan.IsColimit.mk _ (fun _ => 0) ?_ ?_
  · rintro t (j | i)
    · exact (isZero_double_X (multiplier (b.a j)) (step n) k hu hl).eq_of_src ..
    · exact (isZero_single_obj_X _ n _ k hl).eq_of_src ..
  · intro t g _; exact (isZero_double_X f (step n) k hu hl).eq_of_src ..

/-- **A two-term boundary block is the sum of its matched pairs and unmatched cycles.**
For a boundary inclusion in Smith coordinates, each matched basis pair gives a two-term
rank-one complex with scalar differential. Each unmatched cycle gives a single rank-one term
in the lower degree. Their coproduct is the original two-term complex, with the indicated
injections of the basis generators.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.2, Exercise 43(b), printed p. 159, for free integral chains of finite rank in each degree.
The coproduct statement for a specified Smith basis over a commutative ring is derived here. -/
def piecesColimit : IsColimit (Cofan.mk (double f (step n)) (pieceLeg f b n)) := by
  apply isColimitOfEval; intro k
  refine (isColimitMapCoconeCofanMkEquiv (eval _ _ k) (piece f b n) (pieceLeg f b n)).symm ?_
  by_cases hu : k = n + 1
  · subst k; exact topColimit ..
  by_cases hl : k = n
  · subst k; exact lowColimit ..
  exact zeroColimit f b n k hu hl

end ChainComplex.AdjacentBlocks
