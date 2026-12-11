/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.MixedBicomplex.ToCyclic
public import MathlibExt.Algebra.Homology.ChainComplex.DegreewiseSplit
public import MathlibExt.Algebra.Homology.ChainComplex.MixedBicomplex
public import MathlibExt.Algebra.Homology.MixedComplex.OfBoundaryHomotopy
public import MathlibExt.Algebra.Homology.MixedComplex.ConnesTail
public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.ConnesBoundary
public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.UnitalComparison
public import Mathlib.Algebra.Module.Opposite
public import Mathlib.Algebra.Homology.QuasiIso

import Mathlib.Tactic.Abel

/-!
# Connes operators, mixed totals and cyclic homology

For a commutative ring `k` and a nonunital associative ring with
compatible central `k`-action, cyclic `b,b′,t,N` totalization commutes
with carrier lifting and nonunital algebra maps. Write
`C_n(A)=A ⊗[k] A^⊗n` for regular Hochschild chains.

For unital `A`, insertion of `1_A` gives the Connes operator
`B_n=(1-t_(n+1))s_nN_n`. It satisfies `bB+Bb=0` and `B²=0`,
induces a degree-one operator on Hochschild homology, and gives a
mixed bicomplex with supported cell `C_(q-p)(A)` for `p≤q`,
zero below that region, vertical differential `(-1)^p b`, and
horizontal differential `B`. Its total has degree-`n` terms
`⊕_(2p≤n) C_(n-2p)(A)`.

The translated odd `b′` columns contract by unit insertion, giving
the mixed-to-cyclic comparison and its SBI presentation. The unit-
preserving condition on an algebra map is explicit wherever Connes
and normalization maps use it.

## References

* J.-L. Loday, *Cyclic Homology*, §2.1, for the cyclic and mixed bicomplexes and Connes operator.
-/

@[expose] public section
noncomputable section

open CategoryTheory Category Limits CategoryTheory.Preadditive HomologicalComplex
open scoped TensorProduct

universe u v w

namespace ModuleCat.Algebra.Hochschild.NonUnital

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A]

theorem cyclicToOddComponent_cell_comm (c r n : ℕ) (h : c + r = n + 1) :
    ((cyclicBicomplex k A).ιTotal (ComplexShape.down ℕ) c r (n + 1) h ≫
        cyclicToOddComponent k A (n + 1)) ≫ (connesOddTotal k A).d (n + 1) n =
      ((cyclicBicomplex k A).ιTotal (ComplexShape.down ℕ) c r (n + 1) h ≫
        (cyclicTotal k A).d (n + 1) n) ≫ cyclicToOddComponent k A n := by
  by_cases hc : Even c
  · obtain ⟨p, hp⟩ := hc
    have hcp : c = 2 * p := by omega
    clear hp
    subst c
    cases p with
    | zero =>
      cases r with
      | zero => omega
      | succ r =>
        have hZero : connesOddInclusionOrZero k A (0 - 1) (r + 2) (n + 1) = 0 := by
          unfold connesOddInclusionOrZero
          exact dif_neg (by omega)
        erw [cyclicToOddComponent_even k A 0 (r + 1) (n + 1) h,
          hZero, comp_zero, neg_zero, zero_comp]
        erw [cyclicInclusion_d, cyclic_d₁_even, if_pos rfl, cyclic_d₂_even, zero_add,
          Category.assoc, cyclicToOddComponent_evenOrZero]
        simp only [cyclicToOddEvenImage, if_pos rfl, if_true, comp_zero]
        erw [comp_zero]
    | succ p =>
      have hcol : 2 * (p + 1) - 1 = 2 * p + 1 := by omega
      erw [cyclicToOddComponent_even]
      cases r with
      | zero =>
        erw [connesOddInclusionOrZero_eq k A p 1 (n + 1) (by omega), neg_comp,
          Category.assoc, Category.assoc, connesOddInclusion_dOrZero,
          cyclicInclusion_d, cyclic_d₁_even, if_neg (Nat.succ_ne_zero p),
          cyclic_d₂_bottom, add_zero, hcol]
        let N : chainLevel k A A 0 ⟶ chainLevel k A A 0 := normMap k A 0
        let s : chainLevel k A A 0 ⟶ chainLevel k A A 1 := extraDegeneracy k A 0
        let d : chainLevel k A A 1 ⟶ chainLevel k A A 0 := (bPrimeComplex k A).d 1 0
        let io : chainLevel k A A 0 ⟶ (cyclicTotal k A).X n :=
          (cyclicBicomplex k A).ιTotalOrZero (ComplexShape.down ℕ) (2 * p + 1) 0 n
        let iq : chainLevel k A A 0 ⟶ (connesOddTotal k A).X n :=
          connesOddInclusionOrZero k A p 0 n
        let q : (cyclicTotal k A).X n ⟶ (connesOddTotal k A).X n :=
          cyclicToOddComponent k A n
        have ho : io ≫ q = iq := cyclicToOddComponent_oddOrZero k A p 0 n
        have hCancel : ((N ≫ s) ≫ d) ≫ iq = N ≫ iq :=
          congrArg (fun a : chainLevel k A A 0 ⟶ chainLevel k A A 0 => a ≫ iq)
            (norm_extra_contraction_bottom k A)
        change @Eq (chainLevel k A A 0 ⟶ (connesOddTotal k A).X n)
          (-(N ≫ s ≫ (-(d ≫ iq)))) ((N ≫ io) ≫ q)
        erw [Category.assoc N io q, ho]
        simp only [Preadditive.comp_neg, Preadditive.neg_comp, neg_neg, Category.assoc]
        simpa only [Category.assoc] using hCancel
      | succ r =>
        erw [connesOddInclusionOrZero_eq k A p (r + 2) (n + 1) (by omega), neg_comp,
          Category.assoc, Category.assoc, connesOddInclusion_dOrZero,
          cyclicInclusion_d, cyclic_d₁_even, if_neg (Nat.succ_ne_zero p),
          cyclic_d₂_even, hcol,
          add_comp, Category.assoc, Category.assoc,
          cyclicToOddComponent_oddOrZero, cyclicToOddComponent_evenOrZero]
        let X₀ := chainLevel k A A r
        let X₁ := chainLevel k A A (r + 1)
        let X₂ := chainLevel k A A (r + 2)
        let N₀ : X₀ ⟶ X₀ := normMap k A r
        let N₁ : X₁ ⟶ X₁ := normMap k A (r + 1)
        let s₀ : X₀ ⟶ X₁ := extraDegeneracy k A r
        let s₁ : X₁ ⟶ X₂ := extraDegeneracy k A (r + 1)
        let d₀ : X₁ ⟶ X₀ := (bComplex k A).d (r + 1) r
        let d₁' : X₂ ⟶ X₁ := (bPrimeComplex k A).d (r + 2) (r + 1)
        let iq : X₁ ⟶ (connesOddTotal k A).X n :=
          connesOddInclusionOrZero k A p (r + 1) n
        change @Eq (X₁ ⟶ (connesOddTotal k A).X n)
          (-(N₁ ≫ s₁ ≫ (-(d₁' ≫ iq))))
          (N₁ ≫ iq + d₀ ≫ (-(N₀ ≫ s₀ ≫ iq)))
        have hContraction : (N₁ ≫ s₁) ≫ d₁' + d₀ ≫ N₀ ≫ s₀ = N₁ :=
          norm_extra_contraction_succ k A r
        have hCancel := congrArg (fun x : X₁ ⟶ X₁ => x ≫ iq) hContraction
        rw [Preadditive.add_comp] at hCancel
        simp only [Category.assoc] at hCancel
        simp only [neg_one_zsmul, Units.neg_smul, one_smul,
          Preadditive.comp_neg, Preadditive.neg_comp, neg_neg, Category.assoc]
        erw [← hCancel]
        abel
  · obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hc
    have hcj : c = 2 * j + 1 := by omega
    clear hj
    subst c
    erw [cyclicToOddComponent_odd]
    cases r with
    | zero =>
      erw [connesOddInclusion_d_bottom k A j (n + 1) n (by omega),
        cyclicInclusion_d, cyclic_d₁_odd, cyclic_d₂_bottom, add_zero,
        Category.assoc, cyclicToOddComponent_evenOrZero, oneSub_comp_evenImage]
    | succ r =>
      erw [connesOddInclusion_dOrZero,
        cyclicInclusion_d, cyclic_d₁_odd, cyclic_d₂_odd, add_comp]
      let d : chainLevel k A A (r + 1) ⟶ chainLevel k A A r :=
        (bPrimeComplex k A).d (r + 1) r
      let a : chainLevel k A A (r + 1) ⟶ chainLevel k A A (r + 1) :=
        𝟙 (chainLevel k A A (r + 1)) - cyclicMap k A (r + 1)
      let ie : chainLevel k A A (r + 1) ⟶ (cyclicTotal k A).X n :=
        (cyclicBicomplex k A).ιTotalOrZero (ComplexShape.down ℕ) (2 * j) (r + 1) n
      let io : chainLevel k A A r ⟶ (cyclicTotal k A).X n :=
        (cyclicBicomplex k A).ιTotalOrZero (ComplexShape.down ℕ) (2 * j + 1) r n
      let iq : chainLevel k A A r ⟶ (connesOddTotal k A).X n :=
        connesOddInclusionOrZero k A j r n
      let q : (cyclicTotal k A).X n ⟶ (connesOddTotal k A).X n :=
        cyclicToOddComponent k A n
      have hEven : ie ≫ q = cyclicToOddEvenImage k A j (r + 1) n :=
        cyclicToOddComponent_evenOrZero k A j (r + 1) n
      have hOdd : io ≫ q = iq := cyclicToOddComponent_oddOrZero k A j r n
      have he : (a ≫ ie) ≫ q = 0 :=
        (Category.assoc a ie q).trans
          ((congrArg (fun x : chainLevel k A A (r + 1) ⟶ (connesOddTotal k A).X n =>
            a ≫ x) hEven).trans (oneSub_comp_evenImage k A j (r + 1) n))
      have ho : (-(d ≫ io)) ≫ q = -(d ≫ iq) := by
        rw [Preadditive.neg_comp, Category.assoc d io q, hOdd]
      change @Eq (chainLevel k A A (r + 1) ⟶ (connesOddTotal k A).X n)
        (-(d ≫ iq)) (((a ≫ ie) ≫ q) + ((-(d ≫ io)) ≫ q))
      exact ((congrArg₂ (fun x y : chainLevel k A A (r + 1) ⟶
          (connesOddTotal k A).X n => x + y) he ho).trans (zero_add (-(d ≫ iq)))).symm

theorem cyclicToOddComponent_comm (n : ℕ) :
    cyclicToOddComponent k A (n + 1) ≫ (connesOddTotal k A).d (n + 1) n =
      (cyclicTotal k A).d (n + 1) n ≫ cyclicToOddComponent k A n := by
  apply HomologicalComplex₂.total.hom_ext
  intro c r h
  simpa only [Category.assoc] using cyclicToOddComponent_cell_comm k A c r n h

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Let `T` be its Connes mixed total,
`Z` its cyclic total, and `O` the contractible translated odd-column
sum. The mixed-to-cyclic map `i : T → Z` uses the positive `sN`
correction, and the odd projection uses `(-sN,id)` on even/odd coordinates. The degreewise
  odd projection is a chain map
`π : Z → O`. -/
def cyclicToOdd : cyclicTotal k A ⟶ connesOddTotal k A :=
  ChainComplex.ofHom (cyclicToOddComponent k A) (cyclicToOddComponent_comm k A)

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Let `T` be its Connes mixed total,
`Z` its cyclic total, and `O` the contractible translated odd-column
sum. The mixed-to-cyclic map `i : T → Z` uses the positive `sN`
correction, and the odd projection uses `(-sN,id)` on even/odd coordinates. The degree-`n`
  component of `π` is the computed
projection using `-sN` on even columns and identity on odd columns. -/
@[simp]
theorem cyclicToOdd_f (n : ℕ) : (cyclicToOdd k A).f n = cyclicToOddComponent k A n := rfl

theorem mixedEvenProjection_evenOrZero (p r n : ℕ) :
    (cyclicBicomplex k A).ιTotalOrZero (ComplexShape.down ℕ) (2 * p) r n ≫
        mixedEvenProjection k A n = mixedLevelInclusionOrZero k A p r n := by
  by_cases h : 2 * p + r = n
  · erw [(cyclicBicomplex k A).ιTotalOrZero_eq (ComplexShape.down ℕ) (2 * p) r n h,
      mixedEvenProjection_even k A p r n h, mixedLevelInclusionOrZero_eq k A p r n h]
  · erw [(cyclicBicomplex k A).ιTotalOrZero_eq_zero (ComplexShape.down ℕ) (2 * p) r n h,
      zero_comp]
    unfold mixedLevelInclusionOrZero
    erw [(connesMixedBicomplex k A).ιTotalOrZero_eq_zero (ComplexShape.down ℕ) p (r + p) n
      (by change p + (r + p) ≠ n; omega), comp_zero] <;> rfl

theorem mixedEvenProjection_oddOrZero (j r n : ℕ) :
    (cyclicBicomplex k A).ιTotalOrZero (ComplexShape.down ℕ) (2 * j + 1) r n ≫
        mixedEvenProjection k A n = 0 := by
  by_cases h : 2 * j + 1 + r = n
  · erw [(cyclicBicomplex k A).ιTotalOrZero_eq (ComplexShape.down ℕ) (2 * j + 1) r n h,
      mixedEvenProjection_odd k A j r n h]
  · erw [(cyclicBicomplex k A).ιTotalOrZero_eq_zero (ComplexShape.down ℕ)
      (2 * j + 1) r n h, zero_comp]

theorem mixedToCyclic_evenProjection (n : ℕ) :
    (mixedToCyclic k A).f n ≫ mixedEvenProjection k A n = 𝟙 _ := by
  apply connesMixedTotal_hom_ext k A n
  intro p r h
  erw [← Category.assoc, mixedToCyclic_f, mixedToCyclicComponent_levelImage]
  unfold mixedToCyclicLevelImage
  erw [add_comp, mixedEvenProjection_evenOrZero, mixedLevelInclusionOrZero_eq k A p r n h]
  by_cases hp : p = 0
  · erw [if_pos hp, zero_comp, add_zero, Category.comp_id]
  · let X := chainLevel k A A r
    let Y := chainLevel k A A (r + 1)
    let C := (cyclicTotal k A).X n
    let M := (connesMixedTotal k A).X n
    let N : X ⟶ X := normMap k A r
    let S : X ⟶ Y := extraDegeneracy k A r
    let i : Y ⟶ C :=
      (cyclicBicomplex k A).ιTotalOrZero (ComplexShape.down ℕ) (2 * p - 1) (r + 1) n
    let P : C ⟶ M := mixedEvenProjection k A n
    let x : X ⟶ M := mixedLevelInclusion k A p r n h
    have hcol : 2 * p - 1 = 2 * (p - 1) + 1 := by omega
    have hi : i ≫ P = 0 := by
      change (cyclicBicomplex k A).ιTotalOrZero (ComplexShape.down ℕ)
        (2 * p - 1) (r + 1) n ≫ mixedEvenProjection k A n = 0
      erw [hcol]
      exact mixedEvenProjection_oddOrZero k A (p - 1) (r + 1) n
    have hy : (N ≫ S ≫ i) ≫ P = 0 := by
      calc
        _ = (N ≫ S) ≫ (i ≫ P) := by simp only [Category.assoc]
        _ = (N ≫ S) ≫ (0 : Y ⟶ M) :=
          congrArg (fun f : Y ⟶ M => (N ≫ S) ≫ f) hi
        _ = 0 := comp_zero
    erw [if_neg hp]
    change x + (N ≫ S ≫ i) ≫ P = x
    exact (congrArg (fun f : X ⟶ M => x + f) hy).trans (add_zero x)
theorem oddSection_cyclicToOdd (n : ℕ) :
    connesOddSection k A n ≫ (cyclicToOdd k A).f n = 𝟙 _ := by
  apply connesOddTotal_hom_ext k A n
  intro j r h
  erw [← Category.assoc, connesOddInclusion_section, cyclicToOdd_f,
    cyclicToOddComponent_oddOrZero, connesOddInclusionOrZero_eq k A j r n h,
    Category.comp_id]

theorem mixedToCyclic_comp_cyclicToOdd : mixedToCyclic k A ≫ cyclicToOdd k A = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  change (mixedToCyclic k A).f n ≫ (cyclicToOdd k A).f n = 0
  apply connesMixedTotal_hom_ext k A n
  intro p r h
  erw [← Category.assoc, mixedToCyclic_f, mixedToCyclicComponent_levelImage, cyclicToOdd_f]
  unfold mixedToCyclicLevelImage
  erw [add_comp, cyclicToOddComponent_evenOrZero]
  by_cases hp : p = 0
  · simp only [if_pos hp, cyclicToOddEvenImage, zero_comp, add_zero, comp_zero]
  · let X := chainLevel k A A r
    let Y := chainLevel k A A (r + 1)
    let C := (cyclicTotal k A).X n
    let O := (connesOddTotal k A).X n
    let N : X ⟶ X := normMap k A r
    let S : X ⟶ Y := extraDegeneracy k A r
    let i : Y ⟶ C :=
      (cyclicBicomplex k A).ιTotalOrZero (ComplexShape.down ℕ) (2 * p - 1) (r + 1) n
    let j : Y ⟶ O := connesOddInclusionOrZero k A (p - 1) (r + 1) n
    let Q : C ⟶ O := cyclicToOddComponent k A n
    let F : X ⟶ O := N ≫ S ≫ j
    have hcol : 2 * p - 1 = 2 * (p - 1) + 1 := by omega
    have hi : i ≫ Q = j := by
      change (cyclicBicomplex k A).ιTotalOrZero (ComplexShape.down ℕ)
        (2 * p - 1) (r + 1) n ≫ cyclicToOddComponent k A n = j
      erw [hcol]
      exact cyclicToOddComponent_oddOrZero k A (p - 1) (r + 1) n
    have hy : (N ≫ S ≫ i) ≫ Q = F := by
      calc
        _ = (N ≫ S) ≫ (i ≫ Q) := by simp only [Category.assoc]
        _ = (N ≫ S) ≫ j := congrArg (fun f : Y ⟶ O => (N ≫ S) ≫ f) hi
        _ = F := Category.assoc N S j
    have hEven : cyclicToOddEvenImage k A p r n = -F := if_neg hp
    erw [if_neg hp]
    change cyclicToOddEvenImage k A p r n + (N ≫ S ≫ i) ≫ Q = 0
    exact (congrArg₂ (fun f g : X ⟶ O => f + g) hEven hy).trans (neg_add_cancel F)
theorem mixedCyclicSplitting_id (n : ℕ) :
    mixedEvenProjection k A n ≫ (mixedToCyclic k A).f n +
        (cyclicToOdd k A).f n ≫ connesOddSection k A n = 𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext
  intro c r h
  change c + r = n at h
  erw [comp_add, ← Category.assoc, ← Category.assoc, cyclicToOdd_f]
  by_cases hc : Even c
  · obtain ⟨p, hp⟩ := hc
    have hcp : c = 2 * p := by omega
    clear hp
    subst c
    erw [mixedEvenProjection_even, mixedToCyclic_f, mixedToCyclicComponent_levelImage,
      cyclicToOddComponent_even]
    unfold mixedToCyclicLevelImage
    by_cases hp : p = 0
    · subst p
      have hz : connesOddInclusionOrZero k A (0 - 1) (r + 1) n = 0 := by
        unfold connesOddInclusionOrZero
        erw [dif_neg (by omega)]
      erw [if_pos rfl, hz, comp_zero, neg_zero, zero_comp, add_zero, add_zero]
      simpa only [Category.comp_id] using
        (cyclicBicomplex k A).ιTotalOrZero_eq (ComplexShape.down ℕ) 0 r n h
    · let X := chainLevel k A A r
      let Y := chainLevel k A A (r + 1)
      let C := (cyclicTotal k A).X n
      let O := (connesOddTotal k A).X n
      let N : X ⟶ X := normMap k A r
      let S : X ⟶ Y := extraDegeneracy k A r
      let i₀ : X ⟶ C :=
        (cyclicBicomplex k A).ιTotalOrZero (ComplexShape.down ℕ) (2 * p) r n
      let i : Y ⟶ C :=
        (cyclicBicomplex k A).ιTotalOrZero (ComplexShape.down ℕ) (2 * p - 1) (r + 1) n
      let j : Y ⟶ O := connesOddInclusionOrZero k A (p - 1) (r + 1) n
      let Q : O ⟶ C := connesOddSection k A n
      let F : X ⟶ O := N ≫ S ≫ j
      let V : X ⟶ C := N ≫ S ≫ i
      have hcol : 2 * p - 1 = 2 * (p - 1) + 1 := by omega
      have hj : j ≫ Q = i := by
        change connesOddInclusionOrZero k A (p - 1) (r + 1) n ≫ connesOddSection k A n =
          (cyclicBicomplex k A).ιTotalOrZero (ComplexShape.down ℕ) (2 * p - 1) (r + 1) n
        erw [hcol]
        exact connesOddInclusionOrZero_section k A (p - 1) (r + 1) n
      have hF : F ≫ Q = V := by
        calc
          _ = (N ≫ S) ≫ (j ≫ Q) := by simp only [F, Category.assoc]
          _ = (N ≫ S) ≫ i := congrArg (fun f : Y ⟶ C => (N ≫ S) ≫ f) hj
          _ = V := Category.assoc N S i
      have hNeg : (-F) ≫ Q = -V :=
        (Preadditive.neg_comp F Q).trans (congrArg (fun f : X ⟶ C => -f) hF)
      have hi₀ : i₀ = (cyclicBicomplex k A).ιTotal (ComplexShape.down ℕ) (2 * p) r n h :=
        (cyclicBicomplex k A).ιTotalOrZero_eq (ComplexShape.down ℕ) (2 * p) r n h
      erw [if_neg hp]
      change (i₀ + V) + (-F) ≫ Q =
        (cyclicBicomplex k A).ιTotal (ComplexShape.down ℕ) (2 * p) r n h ≫ 𝟙 C
      have hAdd : (i₀ + V) + -V = i₀ := _root_.add_neg_cancel_right i₀ V
      have hId : (cyclicBicomplex k A).ιTotal (ComplexShape.down ℕ) (2 * p) r n h ≫ 𝟙 C =
          (cyclicBicomplex k A).ιTotal (ComplexShape.down ℕ) (2 * p) r n h :=
        Category.comp_id _
      exact (congrArg (fun f : X ⟶ C => (i₀ + V) + f) hNeg).trans
        (hAdd.trans (hi₀.trans hId.symm))
  · obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hc
    have hcj : c = 2 * j + 1 := by omega
    clear hj
    subst c
    erw [mixedEvenProjection_odd, zero_comp, cyclicToOddComponent_odd,
      connesOddInclusion_section, zero_add,
      (cyclicBicomplex k A).ιTotalOrZero_eq (ComplexShape.down ℕ) (2 * j + 1) r n h,
      Category.comp_id]

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Let `T` be its Connes mixed total,
`Z` its cyclic total, and `O` the contractible translated odd-column
sum. The mixed-to-cyclic map `i : T → Z` uses the positive `sN`
correction, and the odd projection uses `(-sN,id)` on even/odd coordinates. The maps `i,π`,
  with zero composite, define the short
complex `T → Z → O` of nonnegative chain complexes. -/
def mixedCyclicShortComplex : ShortComplex (ChainComplex (ModuleCat.{max u v} k) ℕ) :=
  ShortComplex.mk (mixedToCyclic k A) (cyclicToOdd k A)
    (mixedToCyclic_comp_cyclicToOdd k A)

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Let `T` be its Connes mixed total,
`Z` its cyclic total, and `O` the contractible translated odd-column
sum. The mixed-to-cyclic map `i : T → Z` uses the positive `sN`
correction, and the odd projection uses `(-sN,id)` on even/odd coordinates. Each degree row
  `T_n → Z_n → O_n` is split by the
 even-coordinate retraction and the odd-coordinate section. -/
def mixedCyclicSplitting (n : ℕ) :
    ((mixedCyclicShortComplex k A).map
      (HomologicalComplex.eval _ (ComplexShape.down ℕ) n)).Splitting where
  r := mixedEvenProjection k A n
  s := connesOddSection k A n
  f_r := mixedToCyclic_evenProjection k A n
  s_g := oddSection_cyclicToOdd k A n
  id := mixedCyclicSplitting_id k A n

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Let `T` be its Connes mixed total,
`Z` its cyclic total, and `O` the contractible translated odd-column
sum. The mixed-to-cyclic map `i : T → Z` uses the positive `sN`
correction, and the odd projection uses `(-sN,id)` on even/odd coordinates. The
  degreewise-split short complex and contraction of
`O` give a chain-homotopy equivalence `T ≃ Z`. -/
def mixedToCyclicHomotopyEquiv : HomotopyEquiv (connesMixedTotal k A) (cyclicTotal k A) :=
  ChainComplex.homotopyEquivOfDegreewiseSplit (mixedCyclicShortComplex k A)
    (mixedCyclicSplitting k A) (connesOddContraction k A)

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Let `T` be its Connes mixed total,
`Z` its cyclic total, and `O` the contractible translated odd-column
sum. The mixed-to-cyclic map `i : T → Z` uses the positive `sN`
correction, and the odd projection uses `(-sN,id)` on even/odd coordinates. The forward map
  of this homotopy equivalence is
`i : T → Z`. -/
@[simp]
theorem mixedToCyclicHomotopyEquiv_hom :
    (mixedToCyclicHomotopyEquiv k A).hom = mixedToCyclic k A :=
  ChainComplex.homotopyEquivOfDegreewiseSplit_hom _ _ _

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Let `T` be its Connes mixed total,
`Z` its cyclic total, and `O` the contractible translated odd-column
sum. The mixed-to-cyclic map `i : T → Z` uses the positive `sN`
correction, and the odd projection uses `(-sN,id)` on even/odd coordinates. The
  mixed-to-cyclic chain map `i` is a quasi-isomorphism. -/
theorem mixedToCyclic_quasiIso : QuasiIso (mixedToCyclic k A) := by
  simpa only [mixedToCyclicHomotopyEquiv_hom] using
    (mixedToCyclicHomotopyEquiv k A).quasiIso_hom

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Let `T` be its Connes mixed total,
`Z` its cyclic total, and `O` the contractible translated odd-column
sum. The mixed-to-cyclic map `i : T → Z` uses the positive `sN`
correction, and the odd projection uses `(-sN,id)` on even/odd coordinates. Taking homology
  gives a canonical comparison
`H_n(T) ≅ HC_n(k,A)=H_n(Z)`. -/
def mixedCyclicHomologyIso (n : ℕ) :
    (connesMixedTotal k A).homology n ≅ cyclicHomology k A n :=
  (mixedToCyclicHomotopyEquiv k A).toHomologyIso n

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Let `T` be its Connes mixed total,
`Z` its cyclic total, and `O` the contractible translated odd-column
sum. The mixed-to-cyclic map `i : T → Z` uses the positive `sN`
correction, and the odd projection uses `(-sN,id)` on even/odd coordinates. The forward map
  of `H_n(T) ≅ HC_n(k,A)` is
`H_n(i)`. -/
@[simp]
theorem mixedCyclicHomologyIso_hom (n : ℕ) :
    (mixedCyclicHomologyIso k A n).hom = homologyMap (mixedToCyclic k A) n := by
  change homologyMap (mixedToCyclicHomotopyEquiv k A).hom n = _
  rw [mixedToCyclicHomotopyEquiv_hom]

/-- Let `k` be a commutative ring in height `u`, `A` a unital
ring in `v` with compatible central `k`-action, and `ℓ` an extra
carrier height. Write `L_ℓ` for carrier lifting to `max(u,v,ℓ)`;
`K_mix,K_cyc` are its mixed and cyclic bicomplexes. The lifted mixed total is canonically
  isomorphic to
the total of the lifted mixed bicomplex:
`L_ℓ(Tot K_mix) ≅ Tot(L_ℓ K_mix)`. -/
def connesMixedTotalLiftIso.{lift, ground, algebra}
    (k : Type ground) [CommRing k] (A : Type algebra) [Ring A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] :
    ((ModuleCat.uliftFunctor.{lift, max ground algebra} k).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (connesMixedTotal k A) ≅
        ((HomologicalComplex₂.total
            ((((ModuleCat.uliftFunctor.{lift, max ground algebra} k).mapHomologicalComplex
          (ComplexShape.down ℕ)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
            (connesMixedBicomplex k A))) (ComplexShape.down ℕ)) := by
  let U := ModuleCat.uliftFunctor.{lift, max ground algebra} k
  let R := connesMixedBicomplex k A
  letI : ∀ n, PreservesColimit (Discrete.functor
      (R.toGradedObject.mapObjFun (fun pq : ℕ × ℕ => pq.1 + pq.2) n)) U := fun n => by
    letI : Fintype ((fun pq : ℕ × ℕ => pq.1 + pq.2) ⁻¹' {n}) :=
      Fintype.ofFinset (Finset.antidiagonal n) (fun pq => by
        simp only [Finset.mem_antidiagonal, Set.mem_preimage, Set.mem_singleton_iff])
    infer_instance
  exact HomologicalComplex₂.functorTotalIso U R

/-- Let `k` be a commutative ring in height `u`, `A` a unital
ring in `v` with compatible central `k`-action, and `ℓ` an extra
carrier height. Write `L_ℓ` for carrier lifting to `max(u,v,ℓ)`;
`K_mix,K_cyc` are its mixed and cyclic bicomplexes. Exact lifting and totalization give
`L_ℓ(H_n(Tot K_mix)) ≅ H_n(Tot(L_ℓ K_mix))`. -/
def connesMixedHomologyLiftIso.{lift, ground, algebra}
    (k : Type ground) [CommRing k] (A : Type algebra) [Ring A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] (n : ℕ) :
    (ModuleCat.uliftFunctor.{lift, max ground algebra} k).obj ((connesMixedTotal k A).homology n) ≅
      ((HomologicalComplex₂.total
          ((((ModuleCat.uliftFunctor.{lift, max ground algebra} k).mapHomologicalComplex
        (ComplexShape.down ℕ)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
          (connesMixedBicomplex k A))) (ComplexShape.down ℕ)).homology n := by
  let U := ModuleCat.uliftFunctor.{lift, max ground algebra} k
  let h : ((U.mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (connesMixedTotal k A)).homology n ≅ U.obj ((connesMixedTotal k A).homology n) :=
    ((connesMixedTotal k A).sc n).mapHomologyIso U
  exact h.symm ≪≫ HomologicalComplex.homologyMapIso (connesMixedTotalLiftIso.{lift} k A) n

/-- Let `k` be a commutative ring in height `u`, `A` a unital
ring in `v` with compatible central `k`-action, and `ℓ` an extra
carrier height. Write `L_ℓ` for carrier lifting to `max(u,v,ℓ)`;
`K_mix,K_cyc` are its mixed and cyclic bicomplexes. For `2p+r=n`, the lifted regular term
  `L_ℓ(C_r(A))`
has its supported summand injection into
`Tot(L_ℓ K_mix)_n`. -/
def mixedLevelInclusionLift.{lift, ground, algebra}
    (k : Type ground) [CommRing k] (A : Type algebra) [Ring A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] (p r n : ℕ) (h : 2 * p + r = n) :
    (ModuleCat.uliftFunctor.{lift, max ground algebra} k).obj (chainLevel k A A r) ⟶
      ((HomologicalComplex₂.total
          ((((ModuleCat.uliftFunctor.{lift, max ground algebra} k).mapHomologicalComplex
        (ComplexShape.down ℕ)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
          (connesMixedBicomplex k A))) (ComplexShape.down ℕ)).X n :=
  (ModuleCat.uliftFunctor.{lift, max ground algebra} k).map
      (ChainComplex.mixedColumnIso (bComplex k A) p r (r + p) rfl).inv ≫
    (HomologicalComplex₂.ιTotal
        ((((ModuleCat.uliftFunctor.{lift, max ground algebra} k).mapHomologicalComplex
      (ComplexShape.down ℕ)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (connesMixedBicomplex k A))) (ComplexShape.down ℕ) p (r + p) n (by
      change p + (r + p) = n
      omega)

/-- Let `k` be a commutative ring in height `u`, `A` a unital
ring in `v` with compatible central `k`-action, and `ℓ` an extra
carrier height. Write `L_ℓ` for carrier lifting to `max(u,v,ℓ)`;
`K_mix,K_cyc` are its mixed and cyclic bicomplexes. Lifting a supported mixed-level injection
  and then
the total-lift comparison gives the supported injection into
the total of the lifted mixed bicomplex. -/
@[reassoc]
theorem map_mixedLevelInclusion_lift.{lift, ground, algebra}
    (k : Type ground) [CommRing k] (A : Type algebra) [Ring A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A]
    (p r n : ℕ) (h : 2 * p + r = n) :
    (ModuleCat.uliftFunctor.{lift, max ground algebra} k).map (mixedLevelInclusion k A p r n h) ≫
        (connesMixedTotalLiftIso.{lift} k A).hom.f n =
      mixedLevelInclusionLift.{lift} k A p r n h := by
  let U := ModuleCat.uliftFunctor.{lift, max ground algebra} k
  let R := connesMixedBicomplex k A
  letI : ∀ m, PreservesColimit (Discrete.functor
      (R.toGradedObject.mapObjFun (fun pq : ℕ × ℕ => pq.1 + pq.2) m)) U := fun m => by
    letI : Fintype ((fun pq : ℕ × ℕ => pq.1 + pq.2) ⁻¹' {m}) :=
      Fintype.ofFinset (Finset.antidiagonal m) (fun pq => by
        simp only [Finset.mem_antidiagonal, Set.mem_preimage, Set.mem_singleton_iff])
    infer_instance
  let a := (ChainComplex.mixedColumnIso (bComplex k A) p r (r + p) rfl).inv
  let i := R.ιTotal (ComplexShape.down ℕ) p (r + p) n (by change p + (r + p) = n; omega)
  let P : HomologicalComplex₂ (ModuleCat.{max lift ground algebra} k)
      (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
      ((U.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj R
  have hι : U.map i ≫ (HomologicalComplex₂.functorTotalIsoComponent U R n).hom =
      P.ιTotal (ComplexShape.down ℕ) p (r + p) n (by change p + (r + p) = n; omega) :=
    HomologicalComplex₂.map_ιTotal_functorTotalIsoComponent_hom U R p (r + p) n (by omega)
  change U.map (a ≫ i) ≫ (HomologicalComplex₂.functorTotalIsoComponent U R n).hom =
    U.map a ≫ P.ιTotal (ComplexShape.down ℕ) p (r + p) n (by change p + (r + p) = n; omega)
  exact (congrArg (fun f => f ≫ (HomologicalComplex₂.functorTotalIsoComponent U R n).hom)
    (U.map_comp a i)).trans
      ((Category.assoc _ _ _).trans (congrArg (fun f => U.map a ≫ f) hι))

/-- Let `k` be a commutative ring in height `u`, `A` a unital
ring in `v` with compatible central `k`-action, and `ℓ` an extra
carrier height. Write `L_ℓ` for carrier lifting to `max(u,v,ℓ)`;
`K_mix,K_cyc` are its mixed and cyclic bicomplexes. Transporting the lifted positive mixed-to-cyclic
chain map through the two total-lift comparisons gives
`i^ℓ : Tot(L_ℓ K_mix) → Tot(L_ℓ K_cyc)`. -/
def mixedToCyclicLift.{lift, ground, algebra}
    (k : Type ground) [CommRing k] (A : Type algebra) [Ring A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] :
    ((HomologicalComplex₂.total
        ((((ModuleCat.uliftFunctor.{lift, max ground algebra} k).mapHomologicalComplex
      (ComplexShape.down ℕ)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (connesMixedBicomplex k A))) (ComplexShape.down ℕ)) ⟶
      ((HomologicalComplex₂.total
          ((((ModuleCat.uliftFunctor.{lift, max ground algebra} k).mapHomologicalComplex
        (ComplexShape.down ℕ)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
          (cyclicBicomplex k A))) (ComplexShape.down ℕ)) :=
  (connesMixedTotalLiftIso.{lift} k A).inv ≫
    ((ModuleCat.uliftFunctor.{lift, max ground algebra} k).mapHomologicalComplex
      (ComplexShape.down ℕ)).map (mixedToCyclic k A) ≫
        (cyclicTotalLiftIso.{lift} k A).hom

/-- Let `k` be a commutative ring in height `u`, `A` a unital
ring in `v` with compatible central `k`-action, and `ℓ` an extra
carrier height. Write `L_ℓ` for carrier lifting to `max(u,v,ℓ)`;
`K_mix,K_cyc` are its mixed and cyclic bicomplexes. The lifted comparison satisfies
`L_ℓ(i) ≫ E_cyc = E_mix ≫ i^ℓ`, where `E` denotes the
total-lift isomorphism. -/
@[reassoc]
theorem map_mixedToCyclic_lift.{lift, ground, algebra}
    (k : Type ground) [CommRing k] (A : Type algebra) [Ring A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] :
    ((ModuleCat.uliftFunctor.{lift, max ground algebra} k).mapHomologicalComplex
        (ComplexShape.down ℕ)).map (mixedToCyclic k A) ≫
          (cyclicTotalLiftIso.{lift} k A).hom =
      (connesMixedTotalLiftIso.{lift} k A).hom ≫ mixedToCyclicLift.{lift} k A := by
  let U := ModuleCat.uliftFunctor.{lift, max ground algebra} k
  let eM := connesMixedTotalLiftIso.{lift} k A
  let eC := cyclicTotalLiftIso.{lift} k A
  let i := (U.mapHomologicalComplex (ComplexShape.down ℕ)).map (mixedToCyclic k A)
  change i ≫ eC.hom = eM.hom ≫ (eM.inv ≫ i ≫ eC.hom)
  exact (eM.hom_inv_id_assoc (i ≫ eC.hom)).symm

/-- Let `k` be a commutative ring in height `u`, `A` a unital
ring in `v` with compatible central `k`-action, and `ℓ` an extra
carrier height. Write `L_ℓ` for carrier lifting to `max(u,v,ℓ)`;
`K_mix,K_cyc` are its mixed and cyclic bicomplexes. The transported map `i^ℓ` is a
  quasi-isomorphism,
by exact carrier lifting of `i` and the two total comparisons. -/
instance mixedToCyclicLift_quasiIso.{lift, ground, algebra}
    (k : Type ground) [CommRing k] (A : Type algebra) [Ring A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] :
    _root_.QuasiIso (mixedToCyclicLift.{lift} k A) := by
  letI : _root_.QuasiIso (mixedToCyclic k A) := mixedToCyclic_quasiIso k A
  unfold mixedToCyclicLift
  infer_instance

/-- Let `k` be a commutative ring in height `u`, `A` a unital
ring in `v` with compatible central `k`-action, and `ℓ` an extra
carrier height. Write `L_ℓ` for carrier lifting to `max(u,v,ℓ)`;
`K_mix,K_cyc` are its mixed and cyclic bicomplexes. The lifted chain comparison induces
`H_n(Tot(L_ℓ K_mix)) ≅ H_n(Tot(L_ℓ K_cyc))`. -/
def mixedCyclicHomologyLiftIso.{lift, ground, algebra}
    (k : Type ground) [CommRing k] (A : Type algebra) [Ring A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] (n : ℕ) :
    ((HomologicalComplex₂.total
        ((((ModuleCat.uliftFunctor.{lift, max ground algebra} k).mapHomologicalComplex
      (ComplexShape.down ℕ)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (connesMixedBicomplex k A))) (ComplexShape.down ℕ)).homology n ≅
      ((HomologicalComplex₂.total
          ((((ModuleCat.uliftFunctor.{lift, max ground algebra} k).mapHomologicalComplex
        (ComplexShape.down ℕ)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
          (cyclicBicomplex k A))) (ComplexShape.down ℕ)).homology n :=
  asIso (HomologicalComplex.homologyMap (mixedToCyclicLift.{lift} k A) n)

/-- Let `k` be a commutative ring in height `u`, `A` a unital
ring in `v` with compatible central `k`-action, and `ℓ` an extra
carrier height. Write `L_ℓ` for carrier lifting to `max(u,v,ℓ)`;
`K_mix,K_cyc` are its mixed and cyclic bicomplexes. The forward lifted homology comparison is
`H_n(i^ℓ)`. -/
theorem mixedCyclicHomologyLiftIso_hom.{lift, ground, algebra}
    (k : Type ground) [CommRing k] (A : Type algebra) [Ring A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] (n : ℕ) :
    (mixedCyclicHomologyLiftIso.{lift} k A n).hom =
      HomologicalComplex.homologyMap (mixedToCyclicLift.{lift} k A) n := rfl

/-- Let `k` be a commutative ring in height `u`, `A` a unital
ring in `v` with compatible central `k`-action, and `ℓ` an extra
carrier height. Write `L_ℓ` for carrier lifting to `max(u,v,ℓ)`;
`K_mix,K_cyc` are its mixed and cyclic bicomplexes. Morphisms from degree `n` of the lifted
  mixed total
to any module at the common height are equal if they agree
after all supported injections `2p+r=n`. -/
theorem connesMixedTotalLift_hom_ext.{lift, ground, algebra}
    (k : Type ground) [CommRing k] (A : Type algebra) [Ring A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A]
    {X : ModuleCat.{max lift ground algebra} k} (n : ℕ)
    {f g : ((HomologicalComplex₂.total
        ((((ModuleCat.uliftFunctor.{lift, max ground algebra} k).mapHomologicalComplex
      (ComplexShape.down ℕ)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (connesMixedBicomplex k A))) (ComplexShape.down ℕ)).X n ⟶ X}
    (h : ∀ p r (hr : 2 * p + r = n),
      mixedLevelInclusionLift.{lift} k A p r n hr ≫ f =
        mixedLevelInclusionLift.{lift} k A p r n hr ≫ g) : f = g := by
  let U := ModuleCat.uliftFunctor.{lift, max ground algebra} k
  let P : HomologicalComplex₂ (ModuleCat.{max lift ground algebra} k)
      (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
      ((U.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj (connesMixedBicomplex k A)
  apply HomologicalComplex₂.total.hom_ext
  intro p q hn
  by_cases hpq : p ≤ q
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, q = r + p :=
      ⟨q - p, (Nat.sub_add_cancel hpq).symm⟩
    have hr : 2 * p + r = n := by
      change p + (r + p) = n at hn
      omega
    let e₀ := ChainComplex.mixedColumnIso (bComplex k A) p r (r + p) rfl
    let e : (P.X p).X (r + p) ≅ U.obj ((bComplex k A).X r) := U.mapIso e₀
    let ι : (P.X p).X (r + p) ⟶ (P.total (ComplexShape.down ℕ)).X n :=
      P.ιTotal (ComplexShape.down ℕ) p (r + p) n hn
    have he : e.inv = U.map e₀.inv := Functor.mapIso_inv U e₀
    apply (cancel_epi e.inv).1
    have hValue := h p r hr
    change (U.map e₀.inv ≫ ι) ≫ f = (U.map e₀.inv ≫ ι) ≫ g at hValue
    change e.inv ≫ ι ≫ f = e.inv ≫ ι ≫ g
    rw [he]
    exact (Category.assoc (U.map e₀.inv) ι f).symm.trans
      (hValue.trans (Category.assoc (U.map e₀.inv) ι g))
  · have hZero : IsZero ((P.X p).X q) :=
      Functor.map_isZero U
        (ChainComplex.mixedBicomplex_isZero_cell (bComplex k A) (connesBoundaryHomotopy k A)
          (fun j => by simpa only [connesBoundaryHomotopy_hom] using
            connesBoundary_square k A j) p q (by omega))
    exact hZero.eq_of_src _ _

/-- Let `k` be a commutative ring in height `u`, `A` a unital
ring in `v` with compatible central `k`-action, and `ℓ` an extra
carrier height. Write `L_ℓ` for carrier lifting to `max(u,v,ℓ)`;
`K_mix,K_cyc` are its mixed and cyclic bicomplexes. On supported coordinate `(p,r)` with
  `2p+r=n`, `i^ℓ`
has the lifted even cyclic injection plus the positive lifted
`s_rN_r` correction in the preceding odd column; at `p=0`
only the even coordinate remains. -/
theorem mixedToCyclicLift_inclusion.{lift, ground, algebra}
    (k : Type ground) [CommRing k] (A : Type algebra) [Ring A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A]
    (p r n : ℕ) (h : 2 * p + r = n) :
    let U := ModuleCat.uliftFunctor.{lift, max ground algebra} k
    let P : HomologicalComplex₂ (ModuleCat.{max lift ground algebra} k)
        (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
      ((U.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (cyclicBicomplex k A)
    let even : U.obj (chainLevel k A A r) ⟶ (P.total (ComplexShape.down ℕ)).X n :=
      P.ιTotalOrZero (ComplexShape.down ℕ) (2 * p) r n
    let odd : U.obj (chainLevel k A A (r + 1)) ⟶ (P.total (ComplexShape.down ℕ)).X n :=
      P.ιTotalOrZero (ComplexShape.down ℕ) (2 * p - 1) (r + 1) n
    mixedLevelInclusionLift.{lift} k A p r n h ≫ (mixedToCyclicLift.{lift} k A).f n =
      even + U.map (normMap k A r) ≫ U.map (extraDegeneracy k A r) ≫ odd := by
  let U := ModuleCat.uliftFunctor.{lift, max ground algebra} k
  let RM := connesMixedBicomplex k A
  let RC := cyclicBicomplex k A
  let PM : HomologicalComplex₂ (ModuleCat.{max lift ground algebra} k)
      (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
      ((U.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj RM
  let PC : HomologicalComplex₂ (ModuleCat.{max lift ground algebra} k)
      (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
      ((U.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj RC
  let eM := connesMixedTotalLiftIso.{lift} k A
  let eC := cyclicTotalLiftIso.{lift} k A
  let M := (HomologicalComplex.eval _ (ComplexShape.down ℕ) n).mapIso eM
  let C := (HomologicalComplex.eval _ (ComplexShape.down ℕ) n).mapIso eC
  let v := mixedLevelInclusion k A p r n h
  let i := (mixedToCyclic k A).f n
  let even : chainLevel k A A r ⟶ (RC.total (ComplexShape.down ℕ)).X n :=
    RC.ιTotalOrZero (ComplexShape.down ℕ) (2 * p) r n
  let odd : chainLevel k A A (r + 1) ⟶ (RC.total (ComplexShape.down ℕ)).X n :=
    RC.ιTotalOrZero (ComplexShape.down ℕ) (2 * p - 1) (r + 1) n
  let evenL : U.obj (chainLevel k A A r) ⟶ (PC.total (ComplexShape.down ℕ)).X n :=
    PC.ιTotalOrZero (ComplexShape.down ℕ) (2 * p) r n
  let oddL : U.obj (chainLevel k A A (r + 1)) ⟶ (PC.total (ComplexShape.down ℕ)).X n :=
    PC.ιTotalOrZero (ComplexShape.down ℕ) (2 * p - 1) (r + 1) n
  let N := normMap k A r
  let s := extraDegeneracy k A r
  have hI : v ≫ i = even + N ≫ s ≫ odd := by
    have hImage : v ≫ mixedToCyclicComponent k A n = even + N ≫ s ≫ odd :=
      mixedToCyclicComponent_inclusion k A p r n h
    have hi : i = mixedToCyclicComponent k A n := mixedToCyclic_f k A n
    exact (congrArg (fun a : (connesMixedTotal k A).X n ⟶ (cyclicTotal k A).X n =>
      v ≫ a) hi).trans hImage
  have hv : U.map v ≫ M.hom = mixedLevelInclusionLift.{lift} k A p r n h :=
    map_mixedLevelInclusion_lift k A p r n h
  have hField : (mixedToCyclicLift.{lift} k A).f n = M.inv ≫ U.map i ≫ C.hom := rfl
  have he : U.map even ≫ C.hom = evenL :=
    map_cyclicInclusionOrZero_lift k A (2 * p) r n
  have ho : U.map odd ≫ C.hom = oddL :=
    map_cyclicInclusionOrZero_lift k A (2 * p - 1) (r + 1) n
  change mixedLevelInclusionLift.{lift} k A p r n h ≫ (mixedToCyclicLift.{lift} k A).f n =
    evenL + U.map N ≫ U.map s ≫ oddL
  calc
    _ = (U.map v ≫ M.hom) ≫ (M.inv ≫ U.map i ≫ C.hom) :=
      congrArg₂ (fun a b => a ≫ b) hv.symm hField
    _ = U.map (v ≫ i) ≫ C.hom := by
      rw [U.map_comp]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = U.map (even + N ≫ s ≫ odd) ≫ C.hom :=
      congrArg (fun f => U.map f ≫ C.hom) hI
    _ = (U.map even ≫ C.hom) + U.map N ≫ U.map s ≫ (U.map odd ≫ C.hom) := by
      rw [U.map_add, U.map_comp, U.map_comp]
      simp only [Preadditive.add_comp, Category.assoc]
    _ = _ := congrArg₂ (fun a b => a + b) he
      (congrArg (fun f => U.map N ≫ U.map s ≫ f) ho)

/-- Let `k` be a commutative ring in height `u`, `A` a unital
ring in `v` with compatible central `k`-action, and `ℓ` an extra
carrier height. Write `L_ℓ` for carrier lifting to `max(u,v,ℓ)`;
`K_mix,K_cyc` are its mixed and cyclic bicomplexes. The degree-`n` to `n+1` and `n+1` to `n+2`
components of the lifted Connes homotopy have zero composite. -/
theorem connesBoundaryHomotopyLift_square.{ground, algebra, lift}
    (k : Type ground) [CommRing k] (A : Type algebra) [Ring A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] (n : ℕ) :
    (connesBoundaryHomotopyLift.{ground, algebra, lift} k A).hom n (n + 1) ≫
      (connesBoundaryHomotopyLift.{ground, algebra, lift} k A).hom (n + 1) (n + 2) = 0 := by
  rw [connesBoundaryHomotopyLift_hom, connesBoundaryHomotopyLift_hom,
    ← Functor.map_comp, connesBoundary_square, Functor.map_zero]

/-- Let `k` be a commutative ring in height `u`, `A` a unital
ring in `v` with compatible central `k`-action, and `ℓ` an extra
carrier height. Write `L_ℓ` for carrier lifting to `max(u,v,ℓ)`;
`K_mix,K_cyc` are its mixed and cyclic bicomplexes. The lifted regular `b`-complex and lifted Connes
components form a mixed complex at height `max(u,v,ℓ)`. -/
def connesMixedComplexModelLift.{ground, algebra, lift}
    (k : Type ground) [CommRing k] (A : Type algebra) [Ring A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] : MixedComplex (ModuleCat.{max ground algebra
      lift} k) :=
  MixedComplex.ofBoundaryHomotopy
    (((ModuleCat.uliftFunctor.{lift, max ground algebra} k).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (bComplex k A))
    (connesBoundaryHomotopyLift.{ground, algebra, lift} k A)
    (connesBoundaryHomotopyLift_square.{ground, algebra, lift} k A)

/-- Let `k` be a commutative ring in height `u`, `A` a unital
ring in `v` with compatible central `k`-action, and `ℓ` an extra
carrier height. Write `L_ℓ` for carrier lifting to `max(u,v,ℓ)`;
`K_mix,K_cyc` are its mixed and cyclic bicomplexes. The underlying chain complex of the lifted mixed
object is `L_ℓ(bComplex(k,A))`. -/
@[simp]
theorem connesMixedComplexModelLift_underlying.{ground, algebra, lift}
    (k : Type ground) [CommRing k] (A : Type algebra) [Ring A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] :
    (connesMixedComplexModelLift.{ground, algebra, lift} k A).underlying =
      ((ModuleCat.uliftFunctor.{lift, max ground algebra} k).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (bComplex k A) := rfl

/-- Let `k` be a commutative ring in height `u`, `A` a unital
ring in `v` with compatible central `k`-action, and `ℓ` an extra
carrier height. Write `L_ℓ` for carrier lifting to `max(u,v,ℓ)`;
`K_mix,K_cyc` are its mixed and cyclic bicomplexes. Its degree-`n` mixed operator is `L_ℓ(B_n)`. -/
@[simp]
theorem connesMixedComplexModelLift_B.{ground, algebra, lift}
    (k : Type ground) [CommRing k] (A : Type algebra) [Ring A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] (n : ℕ) :
    (connesMixedComplexModelLift.{ground, algebra, lift} k A).B n =
      (ModuleCat.uliftFunctor.{lift, max ground algebra} k).map (connesBoundary k A n) :=
  connesBoundaryHomotopyLift_hom k A n

section MixedNaturality

variable {k A} {B : Type w} [Ring B] [Module k B]
  [IsScalarTower k B B] [SMulCommClass k B B]

/-- Let `k` be a commutative ring, `A,B` unital rings with compatible
central `k`-actions, and `f : A →ₙₐ[k] B` satisfy `f(1_A)=1_B`.
Lift the two models to the common height `max(u,v,w)`.
Write `Φ_n` for the degree-`n` full Hochschild word map of `f`. The full Hochschild chain map
  with its Connes
compatibility is a morphism between the lifted mixed complexes. -/
def connesMixedComplexMapLift (f : A →ₙₐ[k] B) (hOne : f 1 = 1) :
    connesMixedComplexModelLift.{u, v, w} k A ⟶ connesMixedComplexModelLift.{u, w, v} k B :=
  MixedComplex.ofBoundaryHomotopyMap (connesBoundaryHomotopyLift.{u, v, w} k A)
    (connesBoundaryHomotopyLift_square.{u, v, w} k A)
    (connesBoundaryHomotopyLift.{u, w, v} k B)
    (connesBoundaryHomotopyLift_square.{u, w, v} k B)
    (bComplexMapLift f) (bComplexMapLift_boundary f hOne)

/-- Let `k` be a commutative ring, `A,B` unital rings with compatible
central `k`-actions, and `f : A →ₙₐ[k] B` satisfy `f(1_A)=1_B`.
Lift the two models to the common height `max(u,v,w)`.
Write `Φ_n` for the degree-`n` full Hochschild word map of `f`. The underlying chain map of
  the lifted mixed morphism
is the full boundary map `bComplexMapLift(f)`. -/
@[simp]
theorem connesMixedComplexMapLift_underlying (f : A →ₙₐ[k] B) (hOne : f 1 = 1) :
    (connesMixedComplexMapLift f hOne).underlying = bComplexMapLift f := rfl

/-- Let `k` be a commutative ring, `A,B` unital rings with compatible
central `k`-actions, and `f : A →ₙₐ[k] B` satisfy `f(1_A)=1_B`.
Lift the two models to the common height `max(u,v,w)`.
Write `Φ_n` for the degree-`n` full Hochschild word map of `f`. The mixed-complex morphism
  induces a map between
the lifted mixed bicomplexes by their translated-column coordinates. -/
def connesMixedBicomplexMapLift (f : A →ₙₐ[k] B) (hOne : f 1 = 1) :
    (((ModuleCat.uliftFunctor.{w, max u v} k).mapHomologicalComplex
        (ComplexShape.down ℕ)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
          (connesMixedBicomplex k A) ⟶
      (((ModuleCat.uliftFunctor.{v, max u w} k).mapHomologicalComplex
        (ComplexShape.down ℕ)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
          (connesMixedBicomplex k B) := by
  let UA := ModuleCat.uliftFunctor.{w, max u v} k
  let UB := ModuleCat.uliftFunctor.{v, max u w} k
  let K := bComplex k A
  let L := bComplex k B
  let H₀A := connesBoundaryHomotopy k A
  let H₀B := connesBoundaryHomotopy k B
  let HA := connesBoundaryHomotopyLift.{u, v, w} k A
  let HB := connesBoundaryHomotopyLift.{u, w, v} k B
  let hA : ∀ n, H₀A.hom n (n + 1) ≫ H₀A.hom (n + 1) (n + 2) = 0 := fun n => by
    dsimp only [H₀A]
    simpa only [connesBoundaryHomotopy_hom] using connesBoundary_square k A n
  let hB : ∀ n, H₀B.hom n (n + 1) ≫ H₀B.hom (n + 1) (n + 2) = 0 := fun n => by
    dsimp only [H₀B]
    simpa only [connesBoundaryHomotopy_hom] using connesBoundary_square k B n
  let hcA : ∀ n, HA.hom n (n + 1) = UA.map (H₀A.hom n (n + 1)) := fun n =>
    (connesBoundaryHomotopyLift_hom k A n).trans
      (congrArg (fun a => UA.map a) (connesBoundaryHomotopy_hom k A n).symm)
  let hcB : ∀ n, HB.hom n (n + 1) = UB.map (H₀B.hom n (n + 1)) := fun n =>
    (connesBoundaryHomotopyLift_hom k B n).trans
      (congrArg (fun a => UB.map a) (connesBoundaryHomotopy_hom k B n).symm)
  exact ChainComplex.mixedBicomplexFunctorMap UA UB K L H₀A H₀B hA hB HA HB hcA hcB
    (connesMixedComplexMapLift f hOne).underlying
    (fun n => (connesMixedComplexMapLift f hOne).comm_B n)

/-- Let `k` be a commutative ring, `A,B` unital rings with compatible
central `k`-actions, and `f : A →ₙₐ[k] B` satisfy `f(1_A)=1_B`.
Lift the two models to the common height `max(u,v,w)`.
Write `Φ_n` for the degree-`n` full Hochschild word map of `f`. For a supported cell with
  `n+p=q`, the bicomplex-map
component, under the lifted cell identifications, is `Φ_n`
on the regular Hochschild degree `n`. -/
theorem connesMixedBicomplexMapLift_component (f : A →ₙₐ[k] B) (hOne : f 1 = 1)
    (p n q : ℕ) (h : n + p = q) :
    ((connesMixedBicomplexMapLift f hOne).f p).f q =
      (ModuleCat.uliftFunctor.{w, max u v} k).map
          (ChainComplex.mixedColumnIso (bComplex k A) p n q h).hom ≫
        (bComplexMapLift f).f n ≫
          (ModuleCat.uliftFunctor.{v, max u w} k).map
            (ChainComplex.mixedColumnIso (bComplex k B) p n q h).inv := by
  let UA := ModuleCat.uliftFunctor.{w, max u v} k
  let UB := ModuleCat.uliftFunctor.{v, max u w} k
  let K := bComplex k A
  let L := bComplex k B
  let H₀A := connesBoundaryHomotopy k A
  let H₀B := connesBoundaryHomotopy k B
  let HA := connesBoundaryHomotopyLift.{u, v, w} k A
  let HB := connesBoundaryHomotopyLift.{u, w, v} k B
  let hA : ∀ j, H₀A.hom j (j + 1) ≫ H₀A.hom (j + 1) (j + 2) = 0 := fun j => by
    dsimp only [H₀A]
    simpa only [connesBoundaryHomotopy_hom] using connesBoundary_square k A j
  let hB : ∀ j, H₀B.hom j (j + 1) ≫ H₀B.hom (j + 1) (j + 2) = 0 := fun j => by
    dsimp only [H₀B]
    simpa only [connesBoundaryHomotopy_hom] using connesBoundary_square k B j
  let hcA : ∀ j, HA.hom j (j + 1) = UA.map (H₀A.hom j (j + 1)) := fun j =>
    (connesBoundaryHomotopyLift_hom k A j).trans
      (congrArg (fun a => UA.map a) (connesBoundaryHomotopy_hom k A j).symm)
  let hcB : ∀ j, HB.hom j (j + 1) = UB.map (H₀B.hom j (j + 1)) := fun j =>
    (connesBoundaryHomotopyLift_hom k B j).trans
      (congrArg (fun a => UB.map a) (connesBoundaryHomotopy_hom k B j).symm)
  change ((ChainComplex.mixedBicomplexFunctorMap UA UB K L H₀A H₀B hA hB HA HB hcA hcB
    (bComplexMapLift f) (bComplexMapLift_boundary f hOne)).f p).f q = _
  exact ChainComplex.mixedBicomplexFunctorMap_component UA UB K L H₀A H₀B hA hB HA HB hcA hcB
    (bComplexMapLift f) (bComplexMapLift_boundary f hOne) p n q h

/-- Let `k` be a commutative ring, `A,B` unital rings with compatible
central `k`-actions, and `f : A →ₙₐ[k] B` satisfy `f(1_A)=1_B`.
Lift the two models to the common height `max(u,v,w)`.
Write `Φ_n` for the degree-`n` full Hochschild word map of `f`. Totalization and the
  carrier-lift comparisons give
a chain map between the two lifted mixed totals. -/
def connesMixedTotalMapLift (f : A →ₙₐ[k] B) (hOne : f 1 = 1) :
    ((ModuleCat.uliftFunctor.{w, max u v} k).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (connesMixedTotal k A) ⟶
        ((ModuleCat.uliftFunctor.{v, max u w} k).mapHomologicalComplex
          (ComplexShape.down ℕ)).obj (connesMixedTotal k B) := by
  let UA := ModuleCat.uliftFunctor.{w, max u v} k
  let UB := ModuleCat.uliftFunctor.{v, max u w} k
  let RA := connesMixedBicomplex k A
  let RB := connesMixedBicomplex k B
  let PA : HomologicalComplex₂ (ModuleCat.{max u v w} k)
      (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
      ((UA.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj RA
  let PB : HomologicalComplex₂ (ModuleCat.{max u v w} k)
      (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
      ((UB.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj RB
  letI : ∀ m, PreservesColimit (Discrete.functor
      (RA.toGradedObject.mapObjFun (fun pq : ℕ × ℕ => pq.1 + pq.2) m)) UA := fun m => by
    letI : Fintype ((fun pq : ℕ × ℕ => pq.1 + pq.2) ⁻¹' {m}) :=
      Fintype.ofFinset (Finset.antidiagonal m) (fun pq => by
        simp only [Finset.mem_antidiagonal, Set.mem_preimage, Set.mem_singleton_iff])
    infer_instance
  letI : ∀ m, PreservesColimit (Discrete.functor
      (RB.toGradedObject.mapObjFun (fun pq : ℕ × ℕ => pq.1 + pq.2) m)) UB := fun m => by
    letI : Fintype ((fun pq : ℕ × ℕ => pq.1 + pq.2) ⁻¹' {m}) :=
      Fintype.ofFinset (Finset.antidiagonal m) (fun pq => by
        simp only [Finset.mem_antidiagonal, Set.mem_preimage, Set.mem_singleton_iff])
    infer_instance
  let eA : (UA.mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (connesMixedTotal k A) ≅ PA.total (ComplexShape.down ℕ) :=
    HomologicalComplex₂.functorTotalIso UA RA
  let eB : (UB.mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (connesMixedTotal k B) ≅ PB.total (ComplexShape.down ℕ) :=
    HomologicalComplex₂.functorTotalIso UB RB
  let φ : PA ⟶ PB := connesMixedBicomplexMapLift f hOne
  let m : PA.total (ComplexShape.down ℕ) ⟶ PB.total (ComplexShape.down ℕ) :=
    HomologicalComplex₂.total.map φ (ComplexShape.down ℕ)
  exact eA.hom ≫ m ≫ eB.inv

/-- Let `k` be a commutative ring, `A,B` unital rings with compatible
central `k`-actions, and `f : A →ₙₐ[k] B` satisfy `f(1_A)=1_B`.
Lift the two models to the common height `max(u,v,w)`.
Write `Φ_n` for the degree-`n` full Hochschild word map of `f`. For `2p+r=n`, the lifted
  supported injection followed
by the total bicomplex map equals `Φ_r` followed by the
corresponding target injection. -/
theorem connesMixedBicomplexMapLift_inclusion (f : A →ₙₐ[k] B) (hOne : f 1 = 1)
    (p r n : ℕ) (h : 2 * p + r = n) :
    mixedLevelInclusionLift.{w} k A p r n h ≫
        (HomologicalComplex₂.total.map (connesMixedBicomplexMapLift f hOne)
          (ComplexShape.down ℕ)).f n =
      (bComplexMapLift f).f r ≫ mixedLevelInclusionLift.{v} k B p r n h := by
  let UA := ModuleCat.uliftFunctor.{w, max u v} k
  let UB := ModuleCat.uliftFunctor.{v, max u w} k
  let PA : HomologicalComplex₂ (ModuleCat.{max u v w} k)
      (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
      ((UA.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj (connesMixedBicomplex k A)
  let PB : HomologicalComplex₂ (ModuleCat.{max u v w} k)
      (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
      ((UB.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj (connesMixedBicomplex k B)
  let φ : PA ⟶ PB := connesMixedBicomplexMapLift f hOne
  let m := HomologicalComplex₂.total.map φ (ComplexShape.down ℕ)
  let a : (PA.X p).X (r + p) ≅ UA.obj ((bComplex k A).X r) :=
    UA.mapIso (ChainComplex.mixedColumnIso (bComplex k A) p r (r + p) rfl)
  let b : (PB.X p).X (r + p) ≅ UB.obj ((bComplex k B).X r) :=
    UB.mapIso (ChainComplex.mixedColumnIso (bComplex k B) p r (r + p) rfl)
  let v : UA.obj ((bComplex k A).X r) ⟶ UB.obj ((bComplex k B).X r) :=
    (bComplexMapLift f).f r
  let ιA : (PA.X p).X (r + p) ⟶ (PA.total (ComplexShape.down ℕ)).X n :=
    PA.ιTotal (ComplexShape.down ℕ) p (r + p) n (by change p + (r + p) = n; omega)
  let ιB : (PB.X p).X (r + p) ⟶ (PB.total (ComplexShape.down ℕ)).X n :=
    PB.ιTotal (ComplexShape.down ℕ) p (r + p) n (by change p + (r + p) = n; omega)
  have hι : ιA ≫ m.f n = (φ.f p).f (r + p) ≫ ιB :=
    HomologicalComplex₂.ιTotal_map PA PB φ (ComplexShape.down ℕ)
      p (r + p) n (by change p + (r + p) = n; omega)
  have hφ : (φ.f p).f (r + p) = a.hom ≫ v ≫ b.inv :=
    connesMixedBicomplexMapLift_component f hOne p r (r + p) rfl
  change (a.inv ≫ ιA) ≫ m.f n = v ≫ (b.inv ≫ ιB)
  calc
    (a.inv ≫ ιA) ≫ m.f n = a.inv ≫ (ιA ≫ m.f n) := Category.assoc _ _ _
    _ = a.inv ≫ ((φ.f p).f (r + p) ≫ ιB) :=
      congrArg (fun x : (PA.X p).X (r + p) ⟶ (PB.total (ComplexShape.down ℕ)).X n =>
        a.inv ≫ x) hι
    _ = a.inv ≫ ((a.hom ≫ v ≫ b.inv) ≫ ιB) :=
      congrArg (fun x : (PA.X p).X (r + p) ⟶ (PB.X p).X (r + p) =>
        a.inv ≫ (x ≫ ιB)) hφ
    _ = a.inv ≫ (a.hom ≫ v ≫ b.inv ≫ ιB) :=
      congrArg (fun x : (PA.X p).X (r + p) ⟶ (PB.total (ComplexShape.down ℕ)).X n =>
        a.inv ≫ x)
        ((Category.assoc a.hom (v ≫ b.inv) ιB).trans
          (congrArg (fun x : UA.obj ((bComplex k A).X r) ⟶
              (PB.total (ComplexShape.down ℕ)).X n => a.hom ≫ x)
            (Category.assoc v b.inv ιB)))
    _ = v ≫ b.inv ≫ ιB := a.inv_hom_id_assoc (v ≫ b.inv ≫ ιB)


omit [IsScalarTower k A A] [SMulCommClass k A A]
  [IsScalarTower k B B] [SMulCommClass k B B] in
/-- Let `k` be a commutative ring, `A,B` unital rings with compatible
central `k`-actions, and `f : A →ₙₐ[k] B` satisfy `f(1_A)=1_B`.
Lift the two models to the common height `max(u,v,w)`.
Write `Φ_n` for the degree-`n` full Hochschild word map of `f`. The lifted norm and insertion
  satisfy
`Φ_n ≫ N_B,n ≫ s_B,n = N_A,n ≫ s_A,n ≫ Φ_(n+1)`;
unit preservation identifies the transported insertion vector
with `1_B`. -/
theorem normInsertMapLift_naturality (f : A →ₙₐ[k] B) (hOne : f 1 = 1) (n : ℕ) :
    levelMapLift (f : A →ₗ[k] B) n ≫
        (ModuleCat.uliftFunctor.{v, max u w} k).map (normMap k B n) ≫
          (ModuleCat.uliftFunctor.{v, max u w} k).map (extraDegeneracy k B n) =
      (ModuleCat.uliftFunctor.{w, max u v} k).map (normMap k A n) ≫
        (ModuleCat.uliftFunctor.{w, max u v} k).map (extraDegeneracy k A n) ≫
          levelMapLift (f : A →ₗ[k] B) (n + 1) := by
  have hVector : (f : A →ₗ[k] B) (1 : A) = (1 : B) := hOne
  simpa only [extraDegeneracy, hVector, Functor.map_comp, Category.assoc] using
    normInsertWithMapLift_naturality (f : A →ₗ[k] B) (1 : A) n

/-- Let `k` be a commutative ring, `A,B` unital rings with compatible
central `k`-actions, and `f : A →ₙₐ[k] B` satisfy `f(1_A)=1_B`.
Lift the two models to the common height `max(u,v,w)`.
Write `Φ_n` for the degree-`n` full Hochschild word map of `f`. The comparison maps satisfy
  the chain square
`Tot(f_mix) ≫ i_B = i_A ≫ Tot(f_cyc)` in the common carrier
height, with the two positive mixed-to-cyclic comparisons. -/
theorem mixedToCyclicLift_naturality (f : A →ₙₐ[k] B) (hOne : f 1 = 1) :
    HomologicalComplex₂.total.map (connesMixedBicomplexMapLift f hOne)
        (ComplexShape.down ℕ) ≫ mixedToCyclicLift.{v} k B =
      mixedToCyclicLift.{w} k A ≫
        HomologicalComplex₂.total.map (cyclicBicomplexMap f) (ComplexShape.down ℕ) := by
  let UA := ModuleCat.uliftFunctor.{w, max u v} k
  let UB := ModuleCat.uliftFunctor.{v, max u w} k
  let CA : HomologicalComplex₂ (ModuleCat.{max u v w} k)
      (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
      ((UA.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj (cyclicBicomplex k A)
  let CB : HomologicalComplex₂ (ModuleCat.{max u v w} k)
      (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
      ((UB.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj (cyclicBicomplex k B)
  let m := HomologicalComplex₂.total.map (connesMixedBicomplexMapLift f hOne)
    (ComplexShape.down ℕ)
  let c := HomologicalComplex₂.total.map (cyclicBicomplexMap f) (ComplexShape.down ℕ)
  let I := mixedToCyclicLift.{w} k A
  let I' := mixedToCyclicLift.{v} k B
  apply HomologicalComplex.hom_ext
  intro n
  apply connesMixedTotalLift_hom_ext.{w} k A n
  intro p r h
  let ιA := mixedLevelInclusionLift.{w} k A p r n h
  let ιB := mixedLevelInclusionLift.{v} k B p r n h
  let evenA : UA.obj (chainLevel k A A r) ⟶
      (CA.total (ComplexShape.down ℕ)).X n :=
    CA.ιTotalOrZero (ComplexShape.down ℕ) (2 * p) r n
  let oddA : UA.obj (chainLevel k A A (r + 1)) ⟶
      (CA.total (ComplexShape.down ℕ)).X n :=
    CA.ιTotalOrZero (ComplexShape.down ℕ) (2 * p - 1) (r + 1) n
  let evenB : UB.obj (chainLevel k B B r) ⟶
      (CB.total (ComplexShape.down ℕ)).X n :=
    CB.ιTotalOrZero (ComplexShape.down ℕ) (2 * p) r n
  let oddB : UB.obj (chainLevel k B B (r + 1)) ⟶
      (CB.total (ComplexShape.down ℕ)).X n :=
    CB.ιTotalOrZero (ComplexShape.down ℕ) (2 * p - 1) (r + 1) n
  let a := levelMapLift (f : A →ₗ[k] B) r
  let a' := levelMapLift (f : A →ₗ[k] B) (r + 1)
  let NA := UA.map (normMap k A r)
  let NB := UB.map (normMap k B r)
  let sA := UA.map (extraDegeneracy k A r)
  let sB := UB.map (extraDegeneracy k B r)
  have hI : ιA ≫ I.f n = evenA + NA ≫ sA ≫ oddA :=
    mixedToCyclicLift_inclusion k A p r n h
  have hI' : ιB ≫ I'.f n = evenB + NB ≫ sB ≫ oddB :=
    mixedToCyclicLift_inclusion k B p r n h
  have hm : ιA ≫ m.f n = a ≫ ιB :=
    (connesMixedBicomplexMapLift_inclusion f hOne p r n h).trans
      (congrArg (fun x => x ≫ ιB) (bComplexMapLift_f f r))
  have he : evenA ≫ c.f n = a ≫ evenB := cyclicBicomplexMap_ιTotalOrZero f (2 * p) r n
  have ho : oddA ≫ c.f n = a' ≫ oddB :=
    cyclicBicomplexMap_ιTotalOrZero f (2 * p - 1) (r + 1) n
  have hSN : a ≫ NB ≫ sB = NA ≫ sA ≫ a' := normInsertMapLift_naturality f hOne r
  have hPost : NA ≫ sA ≫ (a' ≫ oddB) = a ≫ NB ≫ sB ≫ oddB := by
    calc
      NA ≫ sA ≫ (a' ≫ oddB) = (NA ≫ sA ≫ a') ≫ oddB := by
        simp only [Category.assoc]
      _ = (a ≫ NB ≫ sB) ≫ oddB :=
        congrArg (fun x : UA.obj (chainLevel k A A r) ⟶
          UB.obj (chainLevel k B B (r + 1)) => x ≫ oddB) hSN.symm
      _ = a ≫ NB ≫ sB ≫ oddB := by
        simp only [Category.assoc]
  have hLeft : ιA ≫ (m.f n ≫ I'.f n) =
      a ≫ evenB + a ≫ NB ≫ sB ≫ oddB := by
    calc
      _ = (a ≫ ιB) ≫ I'.f n :=
        (Category.assoc _ _ _).symm.trans (congrArg (fun x => x ≫ I'.f n) hm)
      _ = a ≫ (evenB + NB ≫ sB ≫ oddB) :=
        (Category.assoc _ _ _).trans (congrArg (fun x => a ≫ x) hI')
      _ = _ := by simp only [Preadditive.comp_add, Category.assoc]
  have hRight : ιA ≫ (I.f n ≫ c.f n) =
      a ≫ evenB + a ≫ NB ≫ sB ≫ oddB := by
    calc
      _ = (evenA + NA ≫ sA ≫ oddA) ≫ c.f n :=
        (Category.assoc _ _ _).symm.trans (congrArg (fun x => x ≫ c.f n) hI)
      _ = evenA ≫ c.f n + NA ≫ sA ≫ (oddA ≫ c.f n) := by
        simp only [Preadditive.add_comp, Category.assoc]
      _ = a ≫ evenB + NA ≫ sA ≫ (a' ≫ oddB) :=
        congrArg₂ (fun x y => x + y) he (congrArg (fun x => NA ≫ sA ≫ x) ho)
      _ = _ := congrArg (fun x => a ≫ evenB + x) hPost
  change ιA ≫ (m.f n ≫ I'.f n) = ιA ≫ (I.f n ≫ c.f n)
  exact hLeft.trans hRight.symm

end MixedNaturality

end ModuleCat.Algebra.Hochschild.NonUnital
