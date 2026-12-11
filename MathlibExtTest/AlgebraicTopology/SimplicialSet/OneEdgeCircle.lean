/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialSet.OneEdgeCircle
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Category.Grp.Abelian

open CategoryTheory Limits SSet SSet.S1 HomologicalComplex Opposite
open scoped Simplicial

noncomputable section

namespace OneEdgeCircleTest

-- Deleting the final vertex can wrap an interior cut to the constant simplex. Repeating
-- vertices on opposite sides of a cut produces distinct higher simplices.
example : S1.δ (6 : Fin 7) (cutCoordinates 6 6) = cutCoordinates 5 0 ∧
    S1.σ 0 (cutCoordinates 5 3) ≠ S1.σ 4 (cutCoordinates 5 3) := by
  refine ⟨face_cutCoordinates _ _, ?_⟩
  rw [degeneracy_cutCoordinates, degeneracy_cutCoordinates]
  intro h
  exact (by decide : (4 : Fin 7) ≠ 3) ((cutCoordinates 6).injective h)

private abbrev R := AddCommGrpCat.of ℤ
private abbrev M := Multiplicative ℤ
private abbrev B := nerve (SingleObj M)
private abbrev K := B.chainComplex R
private abbrev arrow (k : ℤ) : SingleObj.star M ⟶ SingleObj.star M := Multiplicative.ofAdd k
private abbrev edge (k : ℤ) : B _⦋1⦌ := ComposableArrows.mk₁ (arrow k)
private abbrev q := MathlibExt.SpectraSource.SSet.S1.quotient

private def labelMap (k : ℤ) : S1 ⟶ B :=
  MathlibExt.SpectraSource.SSet.S1.desc (SSet.yonedaEquiv.symm (edge k)) (by
    apply SSet.yonedaEquiv.injective
    apply nerveEquiv.injective
    exact Subsingleton.elim _ _)

private lemma labelled (k : ℤ) : (labelMap k).app _ (cutCoordinates 1 1) = edge k := by
  have h : q ≫ labelMap k = SSet.yonedaEquiv.symm (edge k) :=
    MathlibExt.SpectraSource.SSet.S1.quotient_desc ..
  have t := congrArg (fun f : Δ[1] ⟶ B => f.app _ (stdSimplex.objMk₁ (1 : Fin 3))) h
  have hi : stdSimplex.objMk₁ (1 : Fin 3) = SSet.yonedaEquiv (𝟙 Δ[1]) := by
    ext j : 1; fin_cases j <;> rfl
  change (labelMap k).app _ (q.app _ _) = _ at t
  rw [quotient_cut, hi, yonedaEquiv_symm_app_id] at t
  exact t

private abbrev weight (x : B _⦋1⦌) : ℤ := Multiplicative.toAdd x.hom
private def readEdge : K.X 1 ⟶ R := Sigma.desc (fun x : B _⦋1⦌ => weight x • 𝟙 R)
private lemma read_edge (x : B _⦋1⦌) : B.ιChainComplex x ≫ readEdge = weight x • 𝟙 R :=
  Sigma.ι_comp_desc ..

-- The reader descends through ordinary integral homology: composing two arrows adds their
-- integer labels, so the signed sum at every triangle vanishes.
private lemma killsTriangles : K.d 2 1 ≫ readEdge = 0 := by
  apply SSet.chainComplex_hom_ext; intro x
  obtain ⟨x₀, x₁, x₂, f, g, rfl⟩ := ComposableArrows.mk₂_surjective x
  erw [← Category.assoc, SSet.ιChainComplex_d, Fin.sum_univ_three]
  simp only [nerve.δ₀_mk₂_eq, nerve.δ₁_mk₂_eq, nerve.δ₂_mk₂_eq, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, one_smul, neg_one_zsmul, Preadditive.add_comp, Preadditive.neg_comp,
    comp_zero]
  have h : weight (ComposableArrows.mk₁ (f ≫ g)) = weight (ComposableArrows.mk₁ g) +
      weight (ComposableArrows.mk₁ f) := rfl
  norm_num [Preadditive.zsmul_comp]
  erw [read_edge, read_edge, read_edge, h, add_zsmul]
  abel

private abbrev reader := K.homologyι 1 ≫ K.descOpcycles readEdge 2 (by simp) killsTriangles

-- Maps into the nerve of ℤ have no such two-value restriction: every signed label is read
-- back from the image of the distinguished homology generator.
example (k : ℤ) : ((edgeHomologyIso R).hom ≫ SSet.homologyMap (labelMap k) R 1 ≫ reader)
    (1 : ℤ) = k := by
  have h : (edgeHomologyIso R).hom ≫ SSet.homologyMap (labelMap k) R 1 ≫ reader = k • 𝟙 R := by
    rw [← Category.assoc, edgeHomologyIso_map]
    dsimp only [reader]
    erw [Category.assoc, homology_π_ι_assoc, ← Category.assoc, liftCycles_i, p_descOpcycles,
      read_edge, labelled]
    rfl
  rw [h]
  change k • (1 : ℤ) = k
  simp

-- In particular, the endomorphism x ↦ -x of H₁ is not induced by any strict circle self-map.
example : ¬ ∃ f : S1 ⟶ S1, (edgeHomologyIso R).hom ≫ SSet.homologyMap f R 1 ≫
    (edgeHomologyIso R).inv = -(𝟙 R) := by
  rintro ⟨f, h⟩
  have hn : ¬ IsZero R := fun hz => (by decide : (1 : ℤ) ≠ 0)
    (ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 R) 0) 1)
  have hm := (faithful_action R hn).2
  have hmem := hm ▸ Set.mem_range_self (f := fun f : S1 ⟶ S1 => SSet.homologyMap f R 1) f
  rcases hmem with h₁ | h₀
  · rw [h₁, Category.id_comp, Iso.hom_inv_id] at h
    exact (by decide : (1 : ℤ) ≠ -1) (ConcreteCategory.congr_hom h 1)
  · rw [show SSet.homologyMap f R 1 = 0 from h₀, zero_comp, comp_zero] at h
    have h' : (0 : R ⟶ R) = -(𝟙 R) := h
    exact (by decide : (0 : ℤ) ≠ -1) (ConcreteCategory.congr_hom h' (1 : ℤ))

-- The fourth normalized chain group vanishes, but the interior-cut simplex is still a
-- nonzero generator of the *ordinary* chain group in that degree.
example : let x := cutCoordinates 4 2
    S1.ιChainComplex (R := R) x ≠ 0 ∧ S1.ιNormalizedChainComplex (R := R) x = 0 ∧
      IsZero (S1.homology R 4) := by
  intro x
  refine ⟨fun h => ?_, S1.ιNormalizedChainComplex_eq_zero _ ?_, (homology_calculation R).2.2 4
    (by decide)⟩
  · let t : (S1.chainComplex R).X 4 ⟶ R := Sigma.desc (fun _ : S1 _⦋4⦌ => 𝟙 R)
    have z : S1.ιChainComplex x ≫ t = 𝟙 R := Sigma.ι_comp_desc ..
    rw [h, zero_comp] at z
    exact (by decide : (0 : ℤ) ≠ 1) (ConcreteCategory.congr_hom z (1 : ℤ))
  · rw [S1.degenerate_eq_univ_of_hasDimensionLT 2 4]; trivial

-- A constant self-map preserves the ordinary vertex class in degree zero. This differs
-- from its action on the loop class in degree one.
example : let v := cutCoordinates 0 0
    let K := S1.chainComplex R
    let c := K.liftCycles (S1.ιChainComplex v) 0 (by simp) (by simp) ≫ K.homologyπ 0
    (c ≫ SSet.homologyMap (const v : S1 ⟶ S1) R 0 ≫ S1.homology₀ε R) (1 : ℤ) = 1 := by
  intro v K c
  have h : c ≫ SSet.homologyMap (const v : S1 ⟶ S1) R 0 ≫ S1.homology₀ε R = 𝟙 R := by
    dsimp only [c, SSet.homologyMap]
    rw [Category.assoc, homologyπ_naturality_assoc, ← Category.assoc, liftCycles_comp_cyclesMap]
    have hv : S1.ιChainComplex (R := R) v ≫ (SSet.chainComplexMap (const v : S1 ⟶ S1) R).f 0 =
        S1.ιChainComplex ((const v : S1 ⟶ S1).app _ v) := SSet.ι_chainComplexMap_f ..
    simpa only [hv] using S1.liftCycles_ιChainComplex_homologyπ_homology₀ε R
      ((const v : S1 ⟶ S1).app _ v)
  rw [h]; rfl

end OneEdgeCircleTest
