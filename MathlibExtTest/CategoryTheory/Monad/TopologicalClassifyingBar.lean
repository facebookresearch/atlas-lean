/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: @toskua -/

module

public import MathlibExt.CategoryTheory.Monad.TopologicalClassifyingBar
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Tactic.FinCases

/-!
# Ordered faces of a noncommutative discrete topological bar

Endomorphisms of `Fin 2` carry the discrete topology and composition multiplication. The
constant-zero map and the swap do not commute. Low-degree faces detect that order, while
degeneracies distinguish insertion before and after the regular endpoint. A conjugation
homomorphism gives a nonidentity continuous map of classifying bars. The extra degeneracy
inserts the unit before the regular endpoint, and the augmented conjugation map acts on the
degree-zero monoid coordinate while fixing the augmentation point.
-/

open CategoryTheory CategoryTheory.Monad Opposite

noncomputable section

namespace TopologicalClassifyingBarTests

private abbrev G := Function.End (Fin 2)
private instance : TopologicalSpace G := ⊥
private instance : DiscreteTopology G := ⟨rfl⟩
private instance : ContinuousMul G := inferInstance

private def a : G := fun _ => 0
private def b : G := fun i => if i = 0 then 1 else 0

private lemma multiplication_order : a * b ≠ b * a := by
  intro h
  have h0 := congrArg (fun f : G => f (0 : Fin 2)) h
  change (0 : Fin 2) = 1 at h0
  exact (by decide : (0 : Fin 2) ≠ 1) h0

private lemma swap_square : b * b = 1 := by
  change (fun i : Fin 2 => b (b i)) = (fun i => i)
  funext i
  fin_cases i <;> rfl

private def conjugate : ContinuousMonoidHom G G where
  toFun := fun f => b * f * b
  map_one' := by simpa only [mul_one] using swap_square
  map_mul' f g := by
    calc
      b * (f * g) * b = b * f * ((b * b) * g) * b := by
        simp only [swap_square, one_mul, mul_assoc]
      _ = (b * f * b) * (b * g * b) := by simp only [mul_assoc]
  continuous_toFun := continuous_of_discreteTopology

private def xB : (BBar G).obj (op (SimplexCategory.mk 2)) :=
  (BBarDegreeHomeomorph G 2).symm ![a, b]

private def xE : (EBar G).obj (op (SimplexCategory.mk 1)) :=
  (EBarDegreeHomeomorph G 1).symm ![a, b]

theorem classifying_inner_face :
    BBarDegreeHomeomorph G 1 ((BBar G).map (SimplexCategory.δ (1 : Fin 3)).op xB) =
      ![a * b] := by
  have hi : (0 : Fin 1).succ.castSucc = (1 : Fin 3) := by decide
  rw [← hi, BBarDegreeHomeomorph_dInterior G 1 (0 : Fin 1)]
  simp only [xB, Homeomorph.apply_symm_apply]
  ext i
  fin_cases i <;> rfl

example :
    BBarDegreeHomeomorph G 1 ((BBar G).map (SimplexCategory.δ (1 : Fin 3)).op xB) ≠
      ![b * a] := by
  rw [classifying_inner_face]
  intro h
  exact multiplication_order (congrFun h 0)

example :
    BBarDegreeHomeomorph G 1 ((BBar G).map (SimplexCategory.δ (0 : Fin 3)).op xB) =
      ![b] := by
  rw [BBarDegreeHomeomorph_d0]
  simp only [xB, Homeomorph.apply_symm_apply]
  ext i
  fin_cases i <;> rfl

example :
    BBarDegreeHomeomorph G 1 ((BBar G).map (SimplexCategory.δ (2 : Fin 3)).op xB) =
      ![a] := by
  have hi : Fin.last 2 = (2 : Fin 3) := by decide
  rw [← hi, BBarDegreeHomeomorph_dLast G 1]
  simp only [xB, Homeomorph.apply_symm_apply]
  ext i
  fin_cases i <;> rfl

example :
    BBarDegreeHomeomorph G 3 ((BBar G).map (SimplexCategory.σ (1 : Fin 3)).op xB) =
      ![a, 1, b] := by
  rw [BBarDegreeHomeomorph_s]
  simp only [xB, Homeomorph.apply_symm_apply]
  ext i
  fin_cases i <;> rfl

example : Subsingleton ((BBar G).obj (op (SimplexCategory.mk 0))) :=
  ⟨fun x y => (BBarDegreeHomeomorph G 0).injective (Subsingleton.elim _ _)⟩

theorem universal_initial_face :
    EBarDegreeHomeomorph G 0 ((EBar G).map (SimplexCategory.δ (0 : Fin 2)).op xE) =
      ![a * b] := by
  rw [EBarDegreeHomeomorph_d0]
  simp only [xE, Homeomorph.apply_symm_apply]
  ext i
  fin_cases i <;> rfl

example :
    EBarDegreeHomeomorph G 0 ((EBar G).map (SimplexCategory.δ (0 : Fin 2)).op xE) ≠
      ![b * a] := by
  rw [universal_initial_face]
  intro h
  exact multiplication_order (congrFun h 0)

example :
    EBarDegreeHomeomorph G 0 ((EBar G).map (SimplexCategory.δ (1 : Fin 2)).op xE) =
      ![a] := by
  have hi : Fin.last 1 = (1 : Fin 2) := by decide
  rw [← hi, EBarDegreeHomeomorph_dLast G 0]
  simp only [xE, Homeomorph.apply_symm_apply]
  ext i
  fin_cases i <;> rfl

example :
    EBarDegreeHomeomorph G 1 ((EBar G).map (SimplexCategory.σ (0 : Fin 1)).op
      ((EBarDegreeHomeomorph G 0).symm ![a])) = ![a, 1] := by
  rw [EBarDegreeHomeomorph_s, Homeomorph.apply_symm_apply]
  ext i
  fin_cases i <;> rfl

example :
    EBarDegreeHomeomorph G 2 ((EBar G).map (SimplexCategory.σ (0 : Fin 2)).op xE) =
      ![a, 1, b] := by
  rw [EBarDegreeHomeomorph_s]
  simp only [xE, Homeomorph.apply_symm_apply]
  ext i
  fin_cases i <;> rfl

example : Nonempty (((EBar G).obj (op (SimplexCategory.mk 0))) ≃ₜ G) :=
  ⟨(EBarDegreeHomeomorph G 0).trans (Homeomorph.piUnique (fun _ : Fin 1 => G))⟩

example : Subsingleton ((BBar PUnit).obj (op (SimplexCategory.mk 2))) :=
  ⟨fun x y => (BBarDegreeHomeomorph PUnit 2).injective (Subsingleton.elim _ _)⟩

theorem conjugation_coordinate :
    BBarDegreeHomeomorph G 1 ((BBarMap G conjugate).app (op (SimplexCategory.mk 1))
      ((BBarDegreeHomeomorph G 1).symm ![a])) = ![b * a * b] := by
  let y := (BBarDegreeHomeomorph G 1).symm ![a]
  have hy : BBarDegreeHomeomorph G 1 y = ![a] :=
    (BBarDegreeHomeomorph G 1).apply_symm_apply _
  have hy0 : y.2.1 = a := by
    have h0 := congrFun hy (Fin.last 0)
    have ht : topMonadPowTupleHomeomorph (G := G) topPoint 1 y.2 =
        (Fin.snoc (fun i : Fin 0 => Fin.elim0 i) y.2.1, y.2.2) := by
      simpa only [topMonadPowTupleHomeomorph_zero_apply] using!
        (topMonadPowTupleHomeomorph_succ_apply (G := G) topPoint 0 y.2)
    rw [BBarDegreeHomeomorph_apply, ht] at h0
    have h0' : y.2.1 = ![a] (Fin.last 0) := by
      simpa only [Fin.snoc_last] using h0
    exact h0'.trans (by rfl)
  have hp : (monadPowHom (topTensorMonadHom G conjugate) 1).app topPoint =
      (topTensorMonadHom G conjugate).app topPoint := by
    rw [monadPowHom_succ_app, monadPowHom_zero_app]
    change 𝟙 _ ≫ (topTensorMonadHom G conjugate).app topPoint = _
    exact Category.id_comp _
  have hbar : (BBarMap G conjugate).app (op (SimplexCategory.mk 1)) =
      (MonoidalCategory.tensorLeft topPoint).map
        ((monadPowHom (topTensorMonadHom G conjugate) 1).app topPoint) :=
    ClassifyingBar.classifyingBarMap_app_op_mk (GTopMonMap G conjugate) 1
  rw [hbar, hp]
  let z : (BBar G).obj (op (SimplexCategory.mk 1)) :=
    ((MonoidalCategory.tensorLeft topPoint).map
      ((topTensorMonadHom G conjugate).app topPoint)) y
  have hz : BBarDegreeHomeomorph G 1 z =
      Fin.snoc (fun i : Fin 0 => Fin.elim0 i) (b * y.2.1 * b) := by
    have hc := BBarDegreeHomeomorph_apply G 1 z
    have ht : topMonadPowTupleHomeomorph (G := G) topPoint 1 z.2 =
        (Fin.snoc (fun i : Fin 0 => Fin.elim0 i) z.2.1, z.2.2) := by
      simpa only [topMonadPowTupleHomeomorph_zero_apply] using!
        (topMonadPowTupleHomeomorph_succ_apply (G := G) topPoint 0 z.2)
    calc
      _ = (topMonadPowTupleHomeomorph (G := G) topPoint 1 z.2).1 := hc
      _ = Fin.snoc (fun i : Fin 0 => Fin.elim0 i) z.2.1 := congrArg Prod.fst ht
      _ = _ := rfl
  change BBarDegreeHomeomorph G 1 z = ![b * a * b]
  exact hz.trans (by rw [hy0]; funext i; fin_cases i; rfl)

example :
    BBarDegreeHomeomorph G 1 ((BBarMap G conjugate).app (op (SimplexCategory.mk 1))
      ((BBarDegreeHomeomorph G 1).symm ![a])) ≠ ![a] := by
  rw [conjugation_coordinate]
  intro h
  have h0 := congrFun (congrFun h 0) (0 : Fin 2)
  change (1 : Fin 2) = 0 at h0
  exact (by decide : (1 : Fin 2) ≠ 0) h0

private theorem universal_bundle_one_coordinate (ga gb : G) :
    BBarDegreeHomeomorph G 1
      ((EBarToBBar G).app (op (SimplexCategory.mk 1))
        ((EBarDegreeHomeomorph G 1).symm ![ga, gb])) = ![gb] := by
  let y := (EBarDegreeHomeomorph G 1).symm ![ga, gb]
  have hy : EBarDegreeHomeomorph G 1 y = ![ga, gb] :=
    (EBarDegreeHomeomorph G 1).apply_symm_apply _
  have ht : topMonadPowTupleHomeomorph (G := G) topPoint 1 y.2 =
      (Fin.snoc (fun i : Fin 0 => Fin.elim0 i) y.2.1, y.2.2) := by
    simpa only [topMonadPowTupleHomeomorph_zero_apply] using!
      (topMonadPowTupleHomeomorph_succ_apply (G := G) topPoint 0 y.2)
  have hyb := congrFun hy (Fin.last 0).succ
  rewrite [EBarDegreeHomeomorph_apply, ht] at hyb
  have hinner : y.2.1 = gb := by
    have hcoord : y.2.1 = ![ga, gb] (Fin.last 0).succ := by
      simpa only [Fin.cons_succ, Fin.snoc_last] using hyb
    exact hcoord.trans (by rfl)
  letI instGTopMonObjForBundleClient : MonObj (GTop G) := GTopMonObj G
  have hπ := ClassifyingBar.universalBundleMap_app_op_mk (GTopMon G) 1
  rewrite [EBarToBBar, ClassifyingBar.universalBundleNatTrans_app, hπ,
    BBarDegreeHomeomorph_apply]
  change (topMonadPowTupleHomeomorph (G := G) topPoint 1 y.2).1 = ![gb]
  rewrite [ht]
  change Fin.snoc (fun i : Fin 0 => Fin.elim0 i) y.2.1 = ![gb]
  rewrite [hinner]
  funext i
  fin_cases i
  rfl

example : BBarDegreeHomeomorph G 1
    ((EBarToBBar G).app (op (SimplexCategory.mk 1)) xE) = ![b] :=
  universal_bundle_one_coordinate a b

example : BBarDegreeHomeomorph G 1
    ((EBarToBBar G).app (op (SimplexCategory.mk 1)) xE) ≠ ![a] := by
  intro h
  have hb : ![b] = ![a] := (universal_bundle_one_coordinate a b).symm.trans h
  have h0 := congrFun (congrFun hb (0 : Fin 1)) (0 : Fin 2)
  change (1 : Fin 2) = 0 at h0
  exact (by decide : (1 : Fin 2) ≠ 0) h0

private def aNonzero : G := fun _ => 1
private def xENonzero : (EBar G).obj (op (SimplexCategory.mk 1)) :=
  (EBarDegreeHomeomorph G 1).symm ![aNonzero, b]

example : aNonzero ≠ (fun _ : Fin 2 => (0 : Fin 2)) ∧
    b ≠ (fun _ : Fin 2 => (0 : Fin 2)) ∧ aNonzero ≠ b := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact (by decide : (1 : Fin 2) ≠ 0) (congrFun h (0 : Fin 2))
  · intro h
    exact (by decide : (1 : Fin 2) ≠ 0) (congrFun h (0 : Fin 2))
  · intro h
    exact (by decide : (1 : Fin 2) ≠ 0) (congrFun h (1 : Fin 2))

example : BBarDegreeHomeomorph G 1
    ((EBarToBBar G).app (op (SimplexCategory.mk 1)) xENonzero) = ![b] :=
  universal_bundle_one_coordinate aNonzero b

example : BBarDegreeHomeomorph G 1
    ((EBarToBBar G).app (op (SimplexCategory.mk 1)) xENonzero) ≠ ![aNonzero] := by
  intro h
  have hb : ![b] = ![aNonzero] := (universal_bundle_one_coordinate aNonzero b).symm.trans h
  have h1 := congrFun (congrFun hb (0 : Fin 1)) (1 : Fin 2)
  change (0 : Fin 2) = 1 at h1
  exact (by decide : (0 : Fin 2) ≠ 1) h1

example : (BBarDegreeHomeomorph G 1
    ((EBarToBBar G).app (op (SimplexCategory.mk 1)) xENonzero) (0 : Fin 1)) (0 : Fin 2) =
      (1 : Fin 2) := by
  exact congrArg (fun t : Fin 1 → G => t (0 : Fin 1) (0 : Fin 2))
    (universal_bundle_one_coordinate aNonzero b)

private lemma extra_degeneracy_zero_coordinate :
    EBarDegreeHomeomorph G 1 ((EBarExtraDegeneracy G).s 0
      ((EBarDegreeHomeomorph G 0).symm ![a])) = ![1, a] := by
  let y := (EBarDegreeHomeomorph G 0).symm ![a]
  have hy : y.1 = a := by
    have h := congrFun ((EBarDegreeHomeomorph G 0).apply_symm_apply ![a]) (0 : Fin 1)
    change y.1 = a at h
    exact h
  let z : (EBar G).obj (op (SimplexCategory.mk 1)) := ((1 : G), y)
  have ht : topMonadPowTupleHomeomorph (G := G) topPoint 1 y =
      (Fin.snoc (fun i : Fin 0 => Fin.elim0 i) y.1, y.2) := by
    simpa only [topMonadPowTupleHomeomorph_zero_apply] using!
      (topMonadPowTupleHomeomorph_succ_apply (G := G) topPoint 0 y)
  have hz : EBarDegreeHomeomorph G 1 z =
      Fin.cons (1 : G) (Fin.snoc (fun i : Fin 0 => Fin.elim0 i) y.1) := by
    have hc : EBarDegreeHomeomorph G 1 z =
        Fin.cons z.1 (topMonadPowTupleHomeomorph (G := G) topPoint 1 z.2).1 :=
      EBarDegreeHomeomorph_apply G 1 z
    calc
      _ = Fin.cons (1 : G) (topMonadPowTupleHomeomorph (G := G) topPoint 1 y).1 := hc
      _ = _ :=
        congrArg (@Fin.cons 1 (fun _ : Fin 2 => G) (1 : G)) (congrArg Prod.fst ht)
  letI instGTopMonObjForExtraClient : MonObj (GTop G) := GTopMonObj G
  rw [EBarExtraDegeneracy_s, BarRegularContraction.s_app]
  change EBarDegreeHomeomorph G 1 z = ![1, a]
  exact hz.trans (by rw [hy]; funext i; fin_cases i <;> rfl)

example : EBarDegreeHomeomorph G 1 ((EBarExtraDegeneracy G).s 0
    ((EBarDegreeHomeomorph G 0).symm ![a])) = ![1, a] :=
  extra_degeneracy_zero_coordinate

example : EBarDegreeHomeomorph G 1 ((EBarExtraDegeneracy G).s 0
    ((EBarDegreeHomeomorph G 0).symm ![a])) ≠ ![a, 1] := by
  rw [extra_degeneracy_zero_coordinate]
  intro h
  have h1 := congrFun (congrFun h (0 : Fin 2)) (1 : Fin 2)
  change (1 : Fin 2) = 0 at h1
  exact (by decide : (1 : Fin 2) ≠ 0) h1

example : EBarDegreeHomeomorph G 0
    ((EBarAugmentedMap G conjugate).left.app (op (SimplexCategory.mk 0))
      ((EBarDegreeHomeomorph G 0).symm ![a])) = ![b * a * b] := by
  let y := (EBarDegreeHomeomorph G 0).symm ![a]
  have hy : y.1 = a := by
    have h := congrFun ((EBarDegreeHomeomorph G 0).apply_symm_apply ![a]) (0 : Fin 1)
    change y.1 = a at h
    exact h
  letI instGTopMonObjForAugmentedClient : MonObj (GTop G) := GTopMonObj G
  have hmap : (EBarAugmentedMap G conjugate).left.app (op (SimplexCategory.mk 0)) =
      (topTensorMonadHom G conjugate).app topPoint ≫
        (tensorMonad (GTop G)).map (𝟙 topPoint) :=
    ClassifyingBar.universalBarMap_app_op_mk (GTopMonMap G conjugate) 0
  have hid : (tensorMonad (GTop G)).map (𝟙 topPoint) =
      𝟙 ((tensorMonad (GTop G)).obj topPoint) :=
    CategoryTheory.Functor.map_id _ _
  have hcomp : (topTensorMonadHom G conjugate).app topPoint ≫
      (tensorMonad (GTop G)).map (𝟙 topPoint) =
        (topTensorMonadHom G conjugate).app topPoint :=
    (congrArg (fun q => (topTensorMonadHom G conjugate).app topPoint ≫ q) hid).trans
      (Category.comp_id _)
  let z : (EBar G).obj (op (SimplexCategory.mk 0)) := (b * y.1 * b, y.2)
  have hvalue : (EBarAugmentedMap G conjugate).left.app (op (SimplexCategory.mk 0)) y = z := by
    rw [hmap.trans hcomp]
    rfl
  have hz : EBarDegreeHomeomorph G 0 z = ![b * a * b] := by
    change Fin.cons (b * y.1 * b) (fun i : Fin 0 => Fin.elim0 i) = ![b * a * b]
    rw [hy]
    funext i
    fin_cases i
    rfl
  change EBarDegreeHomeomorph G 0
    ((EBarAugmentedMap G conjugate).left.app (op (SimplexCategory.mk 0)) y) = ![b * a * b]
  exact (congrArg (EBarDegreeHomeomorph G 0) hvalue).trans hz

example : (EBarAugmentedMap G conjugate).right PUnit.unit = PUnit.unit := by
  rw [EBarAugmentedMap_right]
  rfl

end TopologicalClassifyingBarTests
