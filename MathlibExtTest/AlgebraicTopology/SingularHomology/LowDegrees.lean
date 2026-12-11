/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.LowDegrees
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Category.Grp.Zero

/-! # Separating the low-degree relative homology obstructions -/

open CategoryTheory Limits AlgebraicTopology

noncomputable section

private abbrev G := AddCommGrpCat.of (ZMod 4)
local instance : Nontrivial G := ⟨0, 1, by decide⟩

private lemma eq_of_joined_discrete {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    {x y : X} (h : Joined x y) : x = y := by
  obtain ⟨p⟩ := h
  exact p.source.symm.trans (((isPreconnected_range p.continuous).subsingleton
    (Set.mem_range_self (0 : unitInterval)) (Set.mem_range_self (1 : unitInterval))).trans p.target)

-- The coordinate is killed on the entire component meeting A, not just at the point of A.
-- On a different component the relative point class retains its coefficient.
example :
    let X := TopCat.of (Bool × ℝ)
    let A : Set X := {(false, 0)}
    let P := TopPair.ofSubset A
    let v := fun x : X => pointHomologyClass G X x ≫ singularHomologyPairQuotientMap _ G P 0
    v (false, 1) 3 = 0 ∧ v (true, 0) 3 ≠ 0 := by
  classical
  intro X A P v
  let π := TopCat.zerothHomotopyMap P.map
  let a : A := ⟨(false, 0), rfl⟩
  have hhit : ZerothHomotopy.mk ((false, 1) : X) ∈ Set.range π :=
    ⟨.mk a, Quotient.sound ((Joined.refl false).prod (PathConnectedSpace.joined (0 : ℝ) 1))⟩
  have hmiss : ZerothHomotopy.mk ((true, 0) : X) ∉ Set.range π := by
    rintro ⟨z, hz⟩
    obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective z
    have hb : b.val = (false, 0) := b.property
    have hpath : Joined b.val ((true, 0) : X) := Quotient.exact hz
    have he : b.val.1 = true := eq_of_joined_discrete (hpath.map continuous_fst)
    rw [hb] at he
    contradiction
  let e := relativeH0ComponentsIso G A
  have h₀ := relativeH0ComponentsIso_point G A ((false, 1) : X)
  have h₁ := relativeH0ComponentsIso_point G A ((true, 0) : X)
  have z := h₀.trans (dite_eq_left hhit)
  have s := h₁.trans (dite_eq_right hmiss)
  constructor
  · apply (ConcreteCategory.bijective_of_isIso e.hom).injective
    exact (ConcreteCategory.congr_hom z (3 : G)).trans e.hom.hom.map_zero.symm
  · intro hz
    let M := {k : ZerothHomotopy X // k ∉ Set.range π}
    let j : M := ⟨.mk (true, 0), hmiss⟩
    let u := Sigma.ι (fun _ : M => G) j
    have he := ConcreteCategory.congr_hom s (3 : G)
    change e.hom (v (true, 0) 3) = u 3 at he
    rw [hz, map_zero] at he
    exact (by decide : (3 : ZMod 4) ≠ 0) ((AddCommGrpCat.mono_iff_injective u).mp
      inferInstance (he.symm.trans u.hom.map_zero.symm))

-- Two points in the line: H₀ vanishes and the absolute H₁ map is onto, but H₁ of the pair
-- does not vanish because the two components of the subspace merge in the line.
example :
    let X := TopCat.of ℝ
    let A : Set X := {0, 1}
    let P := TopPair.ofSubset A
    IsZero ((relativeSingularHomologyFunctor _ G 0).obj P) ∧
      Function.Surjective (((singularHomologyFunctor _ 1).obj G).map P.map) ∧
      ¬ IsZero ((relativeSingularHomologyFunctor _ G 1).obj P) := by
  intro X A P
  have hs := isZero_singularHomology_of_contractible AddCommGrpCat.{0} G 1 (by decide) ℝ
  have ht : Subsingleton (((singularHomologyFunctor _ 1).obj G).obj P.fst) :=
    AddCommGrpCat.subsingleton_of_isZero hs
  let a : A := ⟨0, by simp [A]⟩
  let b : A := ⟨1, by simp [A]⟩
  refine ⟨(isZero_relativeH0_iff G A).2 (fun x => ⟨a, PathConnectedSpace.joined _ _⟩), ?_, ?_⟩
  · exact fun y => ⟨0, Subsingleton.elim _ y⟩
  · intro hz
    have : Finite A := ((Set.finite_singleton (1 : ℝ)).insert 0).to_subtype
    have hab := ((isZero_relativeH1_iff G A).1 hz).2 a b (PathConnectedSpace.joined _ _)
    exact zero_ne_one (congrArg Subtype.val (eq_of_joined_discrete hab))

-- The other obstruction is independent: a point in the circle cannot generate its first
-- homology. For coefficients mod four, use the class with circle coordinate one.
example (b : TopCat.sphere.{0} 1) :
    let X := TopCat.sphere.{0} 1
    let A : Set X := {b}
    let P := TopPair.ofSubset A
    (∀ a a' : A, Joined (a : X) (a' : X) → Joined a a') ∧
      ¬ IsZero ((relativeSingularHomologyFunctor _ G 1).obj P) := by
  intro X A P
  have hsub : Subsingleton A := inferInstanceAs (Subsingleton ({b} : Set X))
  refine ⟨fun a a' _ => Subsingleton.elim a a' ▸ Joined.refl a, ?_⟩
  intro hz
  have honto := ((isZero_relativeH1_iff G A).1 hz).1
  let e := sphereHomologyDiagonalIso G 1 (by decide)
  obtain ⟨z, h⟩ := honto (e.inv 1)
  have : Nonempty A := ⟨⟨b, rfl⟩⟩
  have : Subsingleton (((singularHomologyFunctor _ 1).obj G).obj P.snd) :=
    AddCommGrpCat.subsingleton_of_isZero
      (isZero_singularHomology_of_contractible AddCommGrpCat.{0} G 1 (by decide) A)
  rw [Subsingleton.elim z 0, map_zero] at h
  have hh := congrArg (fun x => e.hom x) h
  have h01 : (0 : G) = 1 :=
    (e.hom.hom.map_zero).symm.trans (hh.trans (ConcreteCategory.congr_hom e.inv_hom_id (1 : G)))
  exact (by decide : (0 : ZMod 4) ≠ 1) h01

-- With the subspace empty the zeroth group of a point is a copy of the coefficient group,
-- not zero. The first relative group nevertheless vanishes.
example :
    let X := TopCat.of Unit
    let A : Set X := ∅
    let P := TopPair.ofSubset A
    ¬ IsZero ((relativeSingularHomologyFunctor _ G 0).obj P) ∧
      IsZero ((relativeSingularHomologyFunctor _ G 1).obj P) := by
  intro X A P
  constructor
  · intro h
    obtain ⟨a, _⟩ := (isZero_relativeH0_iff G A).1 h ()
    exact a.property
  · apply (isZero_relativeH1_iff G A).2
    have : Subsingleton (((singularHomologyFunctor _ 1).obj G).obj P.fst) :=
      AddCommGrpCat.subsingleton_of_isZero
        (isZero_singularHomology_of_contractible AddCommGrpCat.{0} G 1 (by decide) Unit)
    exact ⟨fun x => ⟨0, Subsingleton.elim _ x⟩, fun a => False.elim a.property⟩
