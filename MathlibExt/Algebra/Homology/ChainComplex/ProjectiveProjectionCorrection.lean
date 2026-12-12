/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyLifting
public import MathlibExt.Algebra.Homology.ChainComplex.ProjectiveAugmentationHomotopy

/-!
# Projective corrections of a prescribed projection

Let `P,Q,T` be nonnegative chain complexes in an abelian category, with all
terms of `P` projective. Let `e : Q ⟶ T` be epic and
`ρ : T ⟶ Y[0]` a quasi-isomorphism. If the maps `a ≫ e` and
`b : P ⟶ T` agree after `ρ`, the existing projective comparison theorem
produces a homotopy between them. Lift its null-homotopic difference through
`e` using `Homotopy.projectiveLift`, and subtract the lift from `a`.

The resulting map `a′ : P ⟶ Q` satisfies `a′ ≫ e = b` and is homotopic to
`a`. It also preserves every augmentation `q : Q ⟶ Z[0]`: homotopic maps
from a nonnegative chain complex into a degree-zero singleton are equal as
actual chain maps. Both the equality and the correction are provided here.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Let `P` be a nonnegative chain complex in an abelian category and let
`f,g : P → Y[0]`. Any chain homotopy from `f` to `g` gives equality of these
actual chain maps: in degree zero the homotopy boundary vanishes, and all
positive target terms are zero. -/
theorem eq_of_homotopy_toSingleZero {P : ChainComplex C ℕ} {Y : C}
    {f g : P ⟶ (single₀ C).obj Y} (h : Homotopy f g) : f = g := by
  apply HomologicalComplex.hom_ext
  intro n
  cases n with
  | zero =>
      have hl : dNext 0 h.hom = 0 :=
        dNext_eq_zero h.hom 0 (by simp)
      have hr : prevD 0 h.hom = 0 := by
        change h.hom 0 ((ComplexShape.down ℕ).prev 0) ≫
          ((single₀ C).obj Y).d ((ComplexShape.down ℕ).prev 0) 0 = 0
        rw [HomologicalComplex.single_obj_d, comp_zero]
      simpa only [hl, hr, zero_add, add_zero] using h.comm 0
  | succ n =>
      exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 Y
        (n + 1) (by omega)).eq_of_tgt _ _

/-- Let `a : P → Q` be a map from a projective-term nonnegative chain complex,
let `e : Q → T` be epic, and let `ρ : T → Y[0]` be a quasi-isomorphism.
If `a ≫ e` and a specified `b : P → T` agree after `ρ`, there is an actual
map `a′ : P → Q` whose projection is `b` and which is homotopic to `a`.
The same map preserves every augmentation `q : Q → Z[0]`.

The correction is the native projective lift of the null homotopy of
`a ≫ e - b`, subtracted from `a`; no target injectivity or projectivity is
assumed. -/
theorem exists_projection_correction
    {P Q T : ChainComplex C ℕ} {Y Z : C}
    [∀ n, Projective (P.X n)] (a : P ⟶ Q) (b : P ⟶ T)
    (e : Q ⟶ T) [Epi e] (ρ : T ⟶ (single₀ C).obj Y) [QuasiIso ρ]
    (h : (a ≫ e) ≫ ρ = b ≫ ρ) (q : Q ⟶ (single₀ C).obj Z) :
    ∃ a' : P ⟶ Q, a' ≫ e = b ∧ Nonempty (Homotopy a a') ∧ a' ≫ q = a ≫ q := by
  let hproj : Homotopy (a ≫ e) b :=
    projectiveHomotopyOfCompQuasiIso ρ inferInstance (a ≫ e) b h
  let hzero : Homotopy ((a ≫ e) - b) 0 := Homotopy.equivSubZero hproj
  let c : P ⟶ Q := hzero.projectiveLift e
  have hc : c ≫ e = (a ≫ e) - b := hzero.projectiveLift_comp e
  let a' : P ⟶ Q := a - c
  have hprojection : a' ≫ e = b := by
    change (a - c) ≫ e = b
    rw [Preadditive.sub_comp, hc]
    abel
  let hc0 : Homotopy c 0 := hzero.projectiveLiftNullHomotopy e
  have hdifference : a - a' = c := by
    dsimp only [a']
    abel
  let hdiff : Homotopy (a - a') 0 := (Homotopy.ofEq hdifference).trans hc0
  let ha : Homotopy a a' := Homotopy.equivSubZero.symm hdiff
  have haugmentation : a' ≫ q = a ≫ q :=
    eq_of_homotopy_toSingleZero (ha.compRight q).symm
  exact ⟨a', hprojection, ⟨ha⟩, haugmentation⟩

end ChainComplex
