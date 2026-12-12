/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Category.TopCat.HomotopyPullback
public import Mathlib.CategoryTheory.LiftingProperties.Limits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Topology.Order.ProjIcc

/-!
# The endpoint fibration of the mapping path space

The two endpoints of a compact-open path can move independently during a homotopy. Lift the
endpoint tracks simultaneously, starting with the exact original path. Stability of lifting
under pullback then gives Hatcher's mapping path fibration, without a hypothesis on the
original map. The interval used by the categorical path object is universe lifted.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §4.3,
  Proposition 4.64 and proof, p. 407; p. 405 for lifting with both ends prescribed.
  Page numbers here are those of that edition.
-/

public noncomputable section

open Set ContinuousMap CategoryTheory Limits
open scoped MonoidalCategory

universe u v

namespace ContinuousMap

namespace EndpointLift

variable {W : Type v} {B : Type u} [TopologicalSpace W] [TopologicalSpace B]
    (a : C(W, C(unitInterval, B))) (l r : C(W × unitInterval, B))

-- The original path occupies the middle unit of the interval [-t,1+t]; its two end
-- pieces traverse the left track backwards and the right track forwards.
private def phase (t s : unitInterval) : ℝ := (1 + 2 * (t : ℝ)) * s - t
private abbrev clip := projIcc (0 : ℝ) 1 zero_le_one

private def fill (hl : ∀ w, l (w, 0) = a w 0) (hr : ∀ w, r (w, 0) = a w 1) :
    C((W × unitInterval) × unitInterval, B) := by
  let u (z : (W × unitInterval) × unitInterval) := phase z.1.2 z.2
  have hu : Continuous u := by dsimp [u, phase]; fun_prop
  let L (z : (W × unitInterval) × unitInterval) := l (z.1.1, clip (-u z))
  let M (z : (W × unitInterval) × unitInterval) := a z.1.1 (clip (u z))
  let R (z : (W × unitInterval) × unitInterval) := r (z.1.1, clip (u z - 1))
  have hclip : Continuous clip := continuous_projIcc
  have hL : Continuous L := l.continuous.comp (continuous_fst.fst.prodMk
    (hclip.comp hu.neg))
  have hM : Continuous M := continuous_eval.comp ((a.continuous.comp continuous_fst.fst).prodMk
    (hclip.comp hu))
  have hR : Continuous R := r.continuous.comp (continuous_fst.fst.prodMk
    (hclip.comp (hu.sub continuous_const)))
  let S z := if u z ≤ 1 then M z else R z
  have hS : Continuous S := hM.if_le hR hu continuous_const (fun z hz ↦ by
    dsimp [M, R, clip]; rw [hz, sub_self, projIcc_left, projIcc_right]; exact (hr _).symm)
  exact ⟨fun z ↦ if u z ≤ 0 then L z else S z,
    hL.if_le hS hu continuous_const (fun z hz ↦ by
      dsimp only [L, S, M, clip]; rw [hz]
      simp only [neg_zero, projIcc_left, zero_le_one, ↓reduceIte]
      exact hl _)⟩

variable (hl : ∀ w, l (w, 0) = a w 0) (hr : ∀ w, r (w, 0) = a w 1)

private theorem fill_left (w : W) (t : unitInterval) : fill a l r hl hr ((w, t), 0) = l (w, t) := by
  change (if phase t 0 ≤ 0 then l (w, clip (-phase t 0)) else _) = l (w, t)
  have hu : phase t 0 = -(t : ℝ) := by simp [phase]
  rw [hu, ite_eq_left (neg_nonpos.mpr t.2.1), neg_neg, clip, projIcc_val]

private theorem fill_right (w : W) (t : unitInterval) :
    fill a l r hl hr ((w, t), 1) = r (w, t) := by
  change (if phase t 1 ≤ 0 then _ else if phase t 1 ≤ 1 then a w (clip (phase t 1)) else
    r (w, clip (phase t 1 - 1))) = r (w, t)
  have hu : phase t 1 = 1 + (t : ℝ) := by simp [phase]; ring
  rw [hu, ite_eq_right (by linarith [t.2.1] : ¬1 + (t : ℝ) ≤ 0)]
  split_ifs with ht
  · obtain rfl : t = 0 := Subtype.ext (le_antisymm (show (t : ℝ) ≤ 0 by linarith) t.2.1)
    simpa [clip] using (hr w).symm
  · rw [add_sub_cancel_left, clip, projIcc_val]

private theorem fill_initial (w : W) (s : unitInterval) : fill a l r hl hr ((w, 0), s) = a w s := by
  change (if phase 0 s ≤ 0 then l (w, clip (-phase 0 s)) else
    if phase 0 s ≤ 1 then a w (clip (phase 0 s)) else _) = a w s
  have hu : phase 0 s = s := by simp [phase]
  rw [hu]; split_ifs with hs hs'
  · obtain rfl : s = 0 := Subtype.ext (le_antisymm hs s.2.1)
    simpa [clip] using hl w
  · rw [clip, projIcc_val]
  · exact (hs' s.2.2).elim

end EndpointLift

-- Unbundled form of the endpoint-pair lifting theorem, with independent universes for the
-- parameter and the target. At time zero the entire original path is preserved.
theorem exists_pathEndpointLift {W B : Type*} [TopologicalSpace W] [TopologicalSpace B]
    (a : C(W, C(unitInterval, B))) (l r : C(W × unitInterval, B))
    (hl : ∀ w, l (w, 0) = a w 0) (hr : ∀ w, r (w, 0) = a w 1) :
    ∃ L : C(W × unitInterval, C(unitInterval, B)), (∀ w, L (w, 0) = a w) ∧
      (∀ w t, L (w, t) 0 = l (w, t)) ∧ (∀ w t, L (w, t) 1 = r (w, t)) :=
  ⟨(EndpointLift.fill a l r hl hr).curry,
    fun w ↦ ContinuousMap.ext (EndpointLift.fill_initial a l r hl hr w),
    EndpointLift.fill_left a l r hl hr, EndpointLift.fill_right a l r hl hr⟩

end ContinuousMap

namespace TopCat

variable {A B Y : TopCat.{u}}

-- Reparametrizing paths along the lifted interval does not change their endpoint data.
private abbrev lowerPath (W B : TopCat.{u}) (a : W ⟶ pathObject B) : C(W, C(unitInterval, B)) :=
  ⟨fun w ↦ (a w).comp (ContinuousMap.ofClass I.homeomorph.symm),
    (continuous_precomp (ContinuousMap.ofClass I.homeomorph.symm)).comp a.hom.continuous⟩

/-- **The endpoint pair is a fibration.** For any space $B$, sending a compact-open path to
its ordered pair of endpoints has the homotopy lifting property for every parameter space.
The lift agrees with the prescribed paths at time zero even when both endpoints move.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.3, pp. 405 and 407, for the square with endpoint constraints and the
one-endpoint lifting argument of Proposition 4.64. Here both endpoints vary. -/
theorem pathEndpoints_hasLiftingProperty (B W : TopCat.{u}) :
    HasLiftingProperty (ι₀ (X := W)) (pathEndpoints B) := by
  constructor; intro a b sq
  let t : C(W × unitInterval, (W ⊗ I : TopCat)) := ⟨fun z ↦ (z.1, I.homeomorph.symm z.2),
    continuous_fst.prodMk (I.homeomorph.symm.continuous.comp continuous_snd)⟩
  let l := (b ≫ prod.fst).hom.comp t
  let r := (b ≫ prod.snd).hom.comp t
  have h₀ (w : W) : l (w, 0) = lowerPath W B a w 0 := by
    have e := sq.w_assoc (prod.fst : B ⨯ B ⟶ B)
    simp only [pathEndpoints, prod.lift_fst] at e
    exact (ConcreteCategory.congr_hom e w).symm
  have h₁ (w : W) : r (w, 0) = lowerPath W B a w 1 := by
    have e := sq.w_assoc (prod.snd : B ⨯ B ⟶ B)
    simp only [pathEndpoints, prod.lift_snd] at e
    exact (ConcreteCategory.congr_hom e w).symm
  obtain ⟨L, ha, hl, hr⟩ := exists_pathEndpointLift (lowerPath W B a) l r h₀ h₁
  let m : W ⊗ I ⟶ pathObject B := ofHom ⟨fun z ↦ (L (z.1, I.homeomorph z.2)).comp
    (ContinuousMap.ofClass I.homeomorph),
    (continuous_precomp (ContinuousMap.ofClass I.homeomorph)).comp
      (L.continuous.comp (continuous_fst.prodMk (I.homeomorph.continuous.comp continuous_snd)))⟩
  refine CommSq.HasLift.mk' ⟨m, ConcreteCategory.hom_ext _ _ (fun w ↦ ContinuousMap.ext ?_), ?_⟩
  · intro s
    change L (w, I.homeomorph.{u} 0) (I.homeomorph s) = a w s
    rw [I.homeomorph_zero, ha]; exact congrArg (a w) (I.homeomorph.symm_apply_apply s)
  · apply prod.hom_ext
    · simp only [Category.assoc, pathEndpoints, prod.lift_fst]
      apply ConcreteCategory.hom_ext; rintro ⟨w, t'⟩
      change L (w, I.homeomorph t') (I.homeomorph.{u} 0) = _
      rw [I.homeomorph_zero, hl]; change (b ≫ prod.fst) (w, I.homeomorph.symm (I.homeomorph t')) = _
      rw [I.homeomorph.symm_apply_apply]
    · simp only [Category.assoc, pathEndpoints, prod.lift_snd]
      apply ConcreteCategory.hom_ext; rintro ⟨w, t'⟩
      change L (w, I.homeomorph t') (I.homeomorph.{u} 1) = _
      rw [I.homeomorph_one, hr]; change (b ≫ prod.snd) (w, I.homeomorph.symm (I.homeomorph t')) = _
      rw [I.homeomorph.symm_apply_apply]

-- Pull the endpoint-pair fibration back along the pair of input maps.
theorem homotopyPullback_pair_hasLiftingProperty (f : A ⟶ B) (g : Y ⟶ B) (W : TopCat.{u}) :
    HasLiftingProperty (ι₀ (X := W)) (pullback.fst (prod.map f g) (pathEndpoints B)) := by
  have := pathEndpoints_hasLiftingProperty B W
  infer_instance

private theorem snd_lifts (X Y W : TopCat.{u}) :
    HasLiftingProperty (ι₀ (X := W)) (prod.snd : X ⨯ Y ⟶ Y) := by
  constructor; intro a b sq
  let k : W ⊗ I ⟶ X := ofHom ((a ≫ prod.fst).hom.comp ContinuousMap.fst)
  refine CommSq.HasLift.mk' ⟨prod.lift k b, prod.hom_ext ?_ ?_, prod.lift_snd ..⟩
  · rw [Category.assoc, prod.lift_fst]; rfl
  · rw [Category.assoc, prod.lift_snd]; exact sq.w.symm

/-- **The mapping path projection is a fibration.** For any continuous map $f:A\to B$ the
space of points $a$ with paths beginning at $f(a)$ projects to $B$ by sending a path to its
endpoint. This projection has the homotopy lifting property for all parameter spaces. The
mapping path space is the compact-open homotopy pullback of $f$ and the identity of $B$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.3, Proposition 4.64, p. 407. -/
theorem mappingPathProjection_hasLiftingProperty (f : A ⟶ B) (W : TopCat.{u}) :
    HasLiftingProperty (ι₀ (X := W)) (homotopyPullbackRight f (𝟙 B)) := by
  have := homotopyPullback_pair_hasLiftingProperty f (𝟙 B) W
  have := snd_lifts A B W
  exact HasLiftingProperty.of_comp_right ..

-- Forget the right parameter but retain its image in the base and the full path.
abbrev homotopyPullbackToMappingPath (f : A ⟶ B) (g : Y ⟶ B) :
    homotopyPullback f g ⟶ homotopyPullback f (𝟙 B) :=
  homotopyPullbackMap (𝟙 A) g (𝟙 B) (by simp) (by simp)

/-- **The homotopy pullback is a base change of the mapping path fibration.** Given continuous
maps $f:A\to B$ and $g:Y\to B$, their compact-open homotopy pullback is the strict pullback
over $B$ of the endpoint projection of the mapping path space of $f$ along $g$. The maps to
$Y$ and to the mapping path space remember the parameter and the path with its start point,
respectively. No fibration hypothesis on $f$ or $g$ is needed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.3, p. 407, for the point fibers of the mapping path projection. Here the
specified endpoint varies along $g$. -/
theorem isPullback_mappingPathProjection (f : A ⟶ B) (g : Y ⟶ B) :
    IsPullback (homotopyPullbackToMappingPath f g) (homotopyPullbackRight f g)
      (homotopyPullbackRight f (𝟙 B)) g := by
  let k := homotopyPullbackToMappingPath f g
  let h := prod.map (𝟙 A) g
  let m := prod.map f g
  let m' := prod.map f (𝟙 B)
  let e := pathEndpoints B
  have top : IsPullback k (pullback.fst m e) (pullback.fst m' e) h := by
    apply IsPullback.of_right (h₁₂ := pullback.snd m' e) (h₂₂ := m') _ _
      (IsPullback.of_hasPullback m' e).flip
    · have hk : k ≫ pullback.snd m' e = pullback.snd m e := by
        change homotopyPullbackMap .. ≫ homotopyPullbackPath .. = _
        rw [homotopyPullbackMap_path, pathObjectMap_id, Category.comp_id]
      have he : h ≫ m' = m := by simp [h, m', m]
      rw [hk, he]; exact (IsPullback.of_hasPullback m e).flip
    · dsimp only [k, homotopyPullbackToMappingPath, homotopyPullbackMap, h]
      rw [pullback.lift_fst]
  have bottom : IsPullback h prod.snd (prod.snd : A ⨯ B ⟶ B) g := by
    apply IsPullback.of_iso_pullback ⟨prod.map_snd ..⟩ (pullbackProdSndIsoProd g A).symm
    · change (pullbackProdSndIsoProd g A).inv ≫ pullback.fst _ _ = h
      apply prod.hom_ext <;> simp [h]
    · exact pullbackProdSndIsoProd_inv_snd ..
  exact top.paste_vert bottom

-- Base changing the fibration gives lifts of motions in the right parameter space itself.
theorem homotopyPullbackRight_hasLiftingProperty (f : A ⟶ B) (g : Y ⟶ B) (W : TopCat.{u}) :
    HasLiftingProperty (ι₀ (X := W)) (homotopyPullbackRight f g) := by
  have := mappingPathProjection_hasLiftingProperty f W
  exact (isPullback_mappingPathProjection f g).hasLiftingProperty _

end TopCat
