/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-
Author : @toskua, Avocado
-/

module
import MathlibExt.CategoryTheory.Tricategory.Duality.HEqSplit
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.EqToHom

/-!
# Tests for heterogeneous equality splitters

Arbitrary categories and bicategories exercising the eight projection adapters and
compositional splitters. No terminal fixtures, no self-equalities as sole witness.
-/

namespace CategoryTheory.HEqSplitTests

open CategoryTheory Bicategory
open scoped CategoryTheory.Bicategory

universe u v w

section CategoryAdapters

variable {C : Type u} [Category.{v} C]
variable {X Y X' Y' : C} (hX : X = X') (hY : Y = Y')
variable {I : X ≅ Y} {J : X' ≅ Y'} (hIJ : HEq I J)
variable {hIJinv : HEq I.inv J.inv}

/-- `heq_iso_hom` lifts HEq of isos to HEq of homs over equal endpoints. -/
example : HEq I.hom J.hom :=
  heq_iso_hom hX hY hIJ

/-- `heq_iso_inv` lifts HEq of isos to HEq of invs. -/
example : HEq I.inv J.inv :=
  heq_iso_inv hX hY hIJ

/-- `heq_iso_symm` lifts HEq of isos to HEq of symms over swapped endpoints. -/
example : HEq I.symm J.symm :=
  heq_iso_symm hX hY hIJ

/-- Inverse equality determines hom equality without `Classical.choice`. -/
example {X Y : C} {I J : X ≅ Y} (h : I.inv = J.inv) : I.hom = J.hom :=
  hom_eq_hom_of_inv_eq_inv h

/-- `heq_iso_hom_of_inv` recovers hom HEq from inv HEq. -/
example : HEq I.hom J.hom :=
  heq_iso_hom_of_inv hX hY hIJinv

/-- `heq_iso_of_hom` lifts hom HEq to Iso HEq over equal endpoints. -/
example {hHom : HEq I.hom J.hom} : HEq I J :=
  heq_iso_of_hom hX hY hHom

/-- Refusal: swapping endpoint equalities changes type; the following would not typecheck
    if `hX` and `hY` were reversed in a non-symmetric situation. This example typechecks
    only because we supply them in correct order. -/
example (hX' : X = X') (hY' : Y = Y') (h : HEq I J) : HEq I.hom J.hom :=
  heq_iso_hom hX' hY' h

end CategoryAdapters

section IsoTrans

variable {C : Type u} [Category.{v} C]
variable {X Y Z X' Y' Z' : C} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
variable {I : X ≅ Y} {K : X' ≅ Y'} (hIK : HEq I K)
variable {J : Y ≅ Z} {L : Y' ≅ Z'} (hJL : HEq J L)

/-- `heq_iso_trans` transports `≪≫` along three endpoint equalities plus
first- and second-factor `HEq`s in order. -/
example : HEq (I ≪≫ J) (K ≪≫ L) :=
  heq_iso_trans hX hY hZ hIK hJL

end IsoTrans

section CompositionSplitter

variable {C : Type u} [Category.{v} C]

/-- Mathlib `heq_comp` handles bare composition; we exercise it as baseline. -/
example {X Y Z X' Y' Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ g) (f' ≫ g') :=
  heq_comp hX hY hZ hf hg

end CompositionSplitter

section BicategoryWhiskers

variable {H : Type u} [Bicategory.{w, v} H]
variable {X Y Z : H}
variable {α α' : X ⟶ Y} (hα : α = α')
variable {M M' : Y ⟶ Z} (hM : M = M') {N N' : Y ⟶ Z} (hN : N = N')
variable {W W' : X ⟶ Z} (hW : W = W')
variable {c : M ⟶ N} {c' : M' ⟶ N'} (hc : HEq c c')
variable {u : α ≫ N ⟶ W} {u' : α' ≫ N' ⟶ W'} (hu : HEq u u')

/-- `heq_whiskerLeft_comp` transports pasting `α ◁ c ≫ u`. -/
example : HEq (α ◁ c ≫ u) (α' ◁ c' ≫ u') :=
  heq_whiskerLeft_comp hα hM hN hW hc hu

variable {X' Y' Z' : H} -- reuse for other splitter with fresh names in new section
end BicategoryWhiskers

section BicategoryWhiskerRight

variable {H : Type u} [Bicategory.{w, v} H]
variable {X Y Z : H}
variable {M M' N N' : X ⟶ Y} (hM : M = M') (hN : N = N')
variable {α α' : Y ⟶ Z} (hα : α = α')
variable {W W' : X ⟶ Z} (hW : W = W')
variable {u : W ⟶ M ≫ α} {u' : W' ⟶ M' ≫ α'} (hu : HEq u u')
variable {c : M ⟶ N} {c' : M' ⟶ N'} (hc : HEq c c')

/-- `heq_comp_whiskerRight` transports pasting `u ≫ c ▷ α`. -/
example : HEq (u ≫ c ▷ α) (u' ≫ c' ▷ α') :=
  heq_comp_whiskerRight hM hN hα hW hu hc

end BicategoryWhiskerRight

section BicategoryVerticalComp

variable {H : Type u} [Bicategory.{w, v} H]

/-- `heq_bicat_comp` transports bare bicategorical 1-cell composition `f ≫ g`
over equal endpoints. -/
example {X Y Z X' Y' Z' : H} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ g) (f' ≫ g') :=
  heq_bicat_comp hX hY hZ hf hg

end BicategoryVerticalComp

section BicategoryBareWhiskers

variable {H : Type u} [Bicategory.{w, v} H]

/-- `heq_whiskerLeft` transports a bare left whisker `χ ◁ Γ`. -/
example {A B C : H} {χ χ' : A ⟶ B} (hχ : χ = χ')
    {M M' : B ⟶ C} (hM : M = M') {N N' : B ⟶ C} (hN : N = N')
    {Γ : M ⟶ N} {Γ' : M' ⟶ N'} (hΓ : HEq Γ Γ') :
    HEq (χ ◁ Γ) (χ' ◁ Γ') :=
  heq_whiskerLeft hχ hM hN hΓ

/-- `heq_whiskerRight` transports a bare right whisker `Γ ▷ α`, and the
reversed-orientation lemma cannot close the goal: the refusal is
machine-checked by `fail_if_success` over the same hypotheses. -/
example {A B C : H} {M M' : A ⟶ B} (hM : M = M') {N N' : A ⟶ B} (hN : N = N')
    {α α' : B ⟶ C} (hα : α = α')
    {Γ : M ⟶ N} {Γ' : M' ⟶ N'} (hΓ : HEq Γ Γ') :
    HEq (Γ ▷ α) (Γ' ▷ α') := by
  fail_if_success exact heq_whiskerLeft hM hN hα hΓ
  exact heq_whiskerRight hM hN hα hΓ

end BicategoryBareWhiskers

section BicategoricalCompCongruence

variable {H : Type u} [Bicategory.{w, v} H]
variable {A B : H}
variable {f f' g g' h h' i i' : A ⟶ B}
variable [BicategoricalCoherence g h] [BicategoricalCoherence g' h']
variable {η : f ⟶ g} {η' : f' ⟶ g'} (hη : HEq η η')
variable {θ : h ⟶ i} {θ' : h' ⟶ i'} (hθ : HEq θ θ')

/-- Generic `heq_bicategoricalComp`: genuine `⊗≫` (not bare `≫`) transported
along 1-cell endpoint equalities plus outer-factor and middle-tensorator `HEq`s. -/
example (hf : f = f') (hg : g = g') (hh : h = h') (hi : i = i')
    (hmid : HEq (bicategoricalIso g h).hom (bicategoricalIso g' h').hom) :
    HEq (η ⊗≫ θ) (η' ⊗≫ θ') :=
  heq_bicategoricalComp hf hg hh hi hη hmid hθ

/-- Nontrivial middle: `hmid` built from an `Iso`-level `HEq` via the existing
`heq_iso_hom` adapter, showing the congruence composes with the projection family
rather than hiding the coherence middle. -/
example (hf : f = f') (hg : g = g') (hh : h = h') (hi : i = i')
    {I : g ≅ h} {J : g' ≅ h'} (hIJ : HEq I J)
    (hI : (bicategoricalIso g h) = I) (hJ : (bicategoricalIso g' h') = J) :
    HEq (η ⊗≫ θ) (η' ⊗≫ θ') := by
  have h1 : HEq (bicategoricalIso g h).hom I.hom := heq_of_eq (congrArg Iso.hom hI)
  have h2 : HEq I.hom J.hom := heq_iso_hom hg hh hIJ
  have h3 : HEq J.hom (bicategoricalIso g' h').hom := heq_of_eq (congrArg Iso.hom hJ.symm)
  exact heq_bicategoricalComp hf hg hh hi hη (h1.trans (h2.trans h3)) hθ

end BicategoricalCompCongruence

section AssociatorCongruence

variable {H : Type u} [Bicategory.{w, v} H]

/-- Generic `heq_associator_iso`: four object equalities plus three 1-cell
`HEq`s transport the associator `Iso`. -/
example {a a' b b' c c' d d' : H}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {f : a ⟶ b} {f' : a' ⟶ b'} (hf : HEq f f')
    {g : b ⟶ c} {g' : b' ⟶ c'} (hg : HEq g g')
    {h : c ⟶ d} {h' : c' ⟶ d'} (hh : HEq h h') :
    HEq (α_ f g h) (α_ f' g' h') :=
  Bicategory.heq_associator_iso ha hb hc hd hf hg hh

/-- Hom-level consumption: the `Iso`-level congruence feeds the existing
`heq_iso_hom` adapter, with endpoint equalities derived from the same
1-cell equations. No `hom`-level twin is needed. -/
example {a a' b b' c c' d d' : H}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {f : a ⟶ b} {f' : a' ⟶ b'} (hf : HEq f f')
    {g : b ⟶ c} {g' : b' ⟶ c'} (hg : HEq g g')
    {h : c ⟶ d} {h' : c' ⟶ d'} (hh : HEq h h') :
    HEq (α_ f g h).hom (α_ f' g' h').hom := by
  have hIso := Bicategory.heq_associator_iso ha hb hc hd hf hg hh
  subst ha; subst hb; subst hc; subst hd
  have hf' : f = f' := eq_of_heq hf
  have hg' : g = g' := eq_of_heq hg
  have hh' : h = h' := eq_of_heq hh
  have hSrc : (f ≫ g) ≫ h = (f' ≫ g') ≫ h' := by rw [hf', hg', hh']
  have hTgt : f ≫ (g ≫ h) = f' ≫ (g' ≫ h') := by rw [hf', hg', hh']
  exact heq_iso_hom hSrc hTgt hIso

end AssociatorCongruence

section EqToIsoSplitters

variable {C : Type u} [Category.{v} C]

/-- `heq_eqToIso_trans` eliminates a leading `eqToIso` up to heterogeneous equality. -/
example {X Y Z : C} (p : X = Y) (I : Y ≅ Z) :
    HEq (eqToIso p ≪≫ I) I :=
  heq_eqToIso_trans p I

/-- `heq_eqToIso_sandwich` eliminates surrounding `eqToIso`s up to heterogeneous equality. -/
example {X Y Z W : C} (p : X = Y) (I : Y ≅ Z) (q : Z = W) :
    HEq (eqToIso p ≪≫ I ≪≫ eqToIso q) I :=
  heq_eqToIso_sandwich p I q

end EqToIsoSplitters

section BicategoricalCoherenceCongruence

variable {B : Type u} [Bicategory.{w, v} B]

/-- Chained constructor congruence `refl → whiskerRight → assoc'`: each link's
output feeds the next link's `HEq` premise, with schematic (non-`rfl`) `Eq`
legs for both 1-cells and composites. -/
example {a b c d : B}
    {f f' : a ⟶ b} (hf : f = f')
    {g g' : b ⟶ c} (hg : g = g')
    {h h' : c ⟶ d} (hh : h = h')
    (hgh : g ≫ h = g' ≫ h')
    (hi : f ≫ (g ≫ h) = f' ≫ (g' ≫ h')) :
    HEq (BicategoricalCoherence.assoc' f g h (f ≫ (g ≫ h)))
      (BicategoricalCoherence.assoc' f' g' h' (f' ≫ (g' ≫ h'))) := by
  have h10 : HEq (BicategoricalCoherence.refl f)
      (BicategoricalCoherence.refl f') :=
    BicategoricalCoherence.heq_refl_of hf
  have h9 : HEq (BicategoricalCoherence.whiskerRight f f (g ≫ h))
      (BicategoricalCoherence.whiskerRight f' f' (g' ≫ h')) :=
    BicategoricalCoherence.heq_whiskerRight_of hf hf hgh h10
  exact BicategoricalCoherence.heq_assoc'_of hf hg hh hi h9

/-- `heq_whiskerLeft_of` transports a `whiskerLeft` record along `Eq` legs
and a whole-record `HEq` premise. -/
example {a b c : B}
    {f f' : a ⟶ b} (hf : f = f')
    {g g' : b ⟶ c} (hg : g = g')
    {h h' : b ⟶ c} (hh : h = h')
    {p : BicategoricalCoherence g h} {p' : BicategoricalCoherence g' h'}
    (hp : HEq p p') :
    HEq (BicategoricalCoherence.whiskerLeft f g h)
      (BicategoricalCoherence.whiskerLeft f' g' h') :=
  BicategoricalCoherence.heq_whiskerLeft_of hf hg hh hp

/-- `heq_assoc_of` transports an `assoc` record along `Eq` legs and a
whole-record `HEq` premise. -/
example {a b c d : B}
    {f f' : a ⟶ b} (hf : f = f')
    {g g' : b ⟶ c} (hg : g = g')
    {h h' : c ⟶ d} (hh : h = h')
    {i i' : a ⟶ d} (hi : i = i')
    {p : BicategoricalCoherence (f ≫ g ≫ h) i}
    {p' : BicategoricalCoherence (f' ≫ g' ≫ h') i'}
    (hp : HEq p p') :
    HEq (BicategoricalCoherence.assoc f g h i)
      (BicategoricalCoherence.assoc f' g' h' i') :=
  BicategoricalCoherence.heq_assoc_of hf hg hh hi hp

/-- Record→iso→hom bridge: `heq_iso_of` feeds the existing `heq_iso_hom`
adapter, the projection pattern used by duality bridges. -/
example {a b : B} {X X' Y Y' : a ⟶ b} (hX : X = X') (hY : Y = Y')
    {I : BicategoricalCoherence X Y} {J : BicategoricalCoherence X' Y'}
    (h : HEq I J) : HEq I.iso.hom J.iso.hom :=
  heq_iso_hom hX hY (BicategoricalCoherence.heq_iso_of hX hY h)

/-- Directionality refusal: an `assoc` conclusion cannot be fed where `assoc'`
is expected; the refusal is machine-checked by `fail_if_success` over the
same hypotheses. -/
example {a b c d : B}
    {f f' : a ⟶ b} (hf : f = f')
    {g g' : b ⟶ c} (hg : g = g')
    {h h' : c ⟶ d} (hh : h = h')
    {i i' : a ⟶ d} (hi : i = i')
    {p : BicategoricalCoherence i (f ≫ g ≫ h)}
    {p' : BicategoricalCoherence i' (f' ≫ g' ≫ h')}
    (hp : HEq p p') :
    HEq (BicategoricalCoherence.assoc' f g h i)
      (BicategoricalCoherence.assoc' f' g' h' i') := by
  fail_if_success exact BicategoricalCoherence.heq_assoc_of hf hg hh hi hp
  exact BicategoricalCoherence.heq_assoc'_of hf hg hh hi hp

end BicategoricalCoherenceCongruence

/-! ## Axiom regression -/

/--
info: 'CategoryTheory.heq_iso_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CategoryTheory.heq_iso_symm

/--
info: 'CategoryTheory.heq_iso_trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CategoryTheory.heq_iso_trans

/--
info: 'CategoryTheory.Bicategory.heq_bicat_comp' does not depend on any axioms
-/
#guard_msgs in
#print axioms Bicategory.heq_bicat_comp

/--
info: 'CategoryTheory.Bicategory.heq_whiskerLeft' does not depend on any axioms
-/
#guard_msgs in
#print axioms Bicategory.heq_whiskerLeft

/--
info: 'CategoryTheory.Bicategory.heq_whiskerRight' does not depend on any axioms
-/
#guard_msgs in
#print axioms Bicategory.heq_whiskerRight

/--
info: 'CategoryTheory.Bicategory.heq_bicategoricalComp' does not depend on any axioms
-/
#guard_msgs in
#print axioms Bicategory.heq_bicategoricalComp

/--
info: 'CategoryTheory.Bicategory.heq_associator_iso' does not depend on any axioms
-/
#guard_msgs in
#print axioms Bicategory.heq_associator_iso

/--
info: 'CategoryTheory.BicategoricalCoherence.heq_assoc_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BicategoricalCoherence.heq_assoc_of

/--
info: 'CategoryTheory.BicategoricalCoherence.heq_assoc'_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BicategoricalCoherence.heq_assoc'_of

/--
info: 'CategoryTheory.BicategoricalCoherence.heq_whiskerLeft_of' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms BicategoricalCoherence.heq_whiskerLeft_of

/--
info: 'CategoryTheory.BicategoricalCoherence.heq_whiskerRight_of' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms BicategoricalCoherence.heq_whiskerRight_of

/--
info: 'CategoryTheory.BicategoricalCoherence.heq_refl_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BicategoricalCoherence.heq_refl_of

/--
info: 'CategoryTheory.BicategoricalCoherence.heq_iso_of' does not depend on any axioms
-/
#guard_msgs in
#print axioms BicategoricalCoherence.heq_iso_of

end CategoryTheory.HEqSplitTests
