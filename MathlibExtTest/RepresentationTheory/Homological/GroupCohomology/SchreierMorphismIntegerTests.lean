/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierCorestrictionInjective
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierSurjectivePullback
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierTransferNorm
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-!
# Transfer through an inclusion and a surjective projection

The second-factor inclusion C₂ → C₂ × C₂ has image equal to the kernel of the first
projection. That image has index two. On trivial integer coefficients, restriction followed
by corestriction through the actual injective homomorphism sends the native H⁰ basis class
to a class with coordinate two, which is nonzero.

The two coefficient comparisons retain the integer three. The final square specializes
canonical transfer under the surjective first projection and its actual preimage subgroup.

A second fixture uses `(C2 × C3) × C2 → C2 × C3` and the proper nontrivial C3 subgroup.
Its kernel contains a proved nonidentity element. Two unequal nonidentity subgroup factors
are recovered individually by the public lifted-transversal comparison. A nonconstant
integer cochain weighs the ordered factors by one and four: the lifted transfer evaluates
to 18, swapping gives 12, and dropping either factor gives 16 or 2.
-/

open CategoryTheory groupCohomology
noncomputable section
set_option autoImplicit false

namespace SchreierMorphismIntegerTests

private abbrev C := Multiplicative (ZMod 2)
private abbrev G := C × C
private abbrev inclusion : C →* G := MonoidHom.inr C C
private abbrev projection : G →* C := MonoidHom.fst C C
private abbrev s : C := Multiplicative.ofAdd (1 : ZMod 2)

private lemma inclusion_injective : Function.Injective inclusion := by
  intro x y h
  exact congrArg Prod.snd h

private lemma projection_surjective : Function.Surjective projection :=
  fun x => ⟨(x, 1), rfl⟩

private lemma range_eq_ker : inclusion.range = projection.ker := by
  apply Subgroup.ext
  intro g
  change (∃ x : C, (1, x) = g) ↔ g.1 = 1
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro h
    exact ⟨g.2, Prod.ext h.symm rfl⟩

private lemma index_two : inclusion.range.index = 2 := by
  rw [range_eq_ker, Subgroup.index_ker projection]
  have hr : projection.range = ⊤ := MonoidHom.range_eq_top.mpr projection_surjective
  rw [hr]
  let topCoordinate : (⊤ : Subgroup C) ≃ C :=
    ⟨Subtype.val, fun x => ⟨x, trivial⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr topCoordinate, Nat.card_eq_fintype_card]
  decide

private abbrev A : Rep ℤ G := Rep.trivial ℤ G ℤ
private abbrev B : Rep ℤ C := Rep.trivial ℤ C ℤ
private abbrev e := H0IsoOfIsTrivial A
private abbrev basis : H0 A := e.inv.hom (1 : ℤ)
private abbrev restriction : H0 A ⟶ H0 (Rep.res inclusion A) :=
  map inclusion (𝟙 (Rep.res inclusion A)) 0
private abbrev restrictedBasis : H0 (Rep.res inclusion A) := restriction.hom basis
private abbrev cor := schreierCorestrictionOfInjective inclusion inclusion_injective A 0

private lemma basis_coord : e.hom.hom basis = (1 : ℤ) := by
  change (e.inv ≫ e.hom).hom (1 : ℤ) = 1
  rw [e.inv_hom_id]
  rfl

private lemma cor_basis : cor.hom restrictedBasis = (2 : ℕ) • basis := by
  have h := congrArg (fun f : H0 A ⟶ H0 A => f.hom basis)
    (schreierCorestrictionOfInjective_restriction inclusion inclusion_injective A 0)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_nsmul,
    LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply, index_two] using h

private lemma cor_coord : e.hom.hom (cor.hom restrictedBasis) = (2 : ℤ) := by
  rw [cor_basis, map_nsmul, basis_coord]
  rfl

example : inclusion s ≠ 1 := by
  intro h
  have hs : s = 1 := congrArg Prod.snd h
  exact (by decide : s ≠ 1) hs

example : projection (inclusion s) = 1 := rfl
example : projection (s, 1) = s := rfl
example : inclusion.range = projection.ker := range_eq_ker
example : inclusion.range.index = 2 := index_two
example : e.hom.hom basis = (1 : ℤ) := basis_coord
example : e.hom.hom (cor.hom restrictedBasis) = (2 : ℤ) := cor_coord

example : cor.hom restrictedBasis ≠ 0 := by
  intro h
  have he := congrArg e.hom.hom h
  rw [cor_coord, map_zero] at he
  exact (by decide : (2 : ℤ) ≠ 0) he

example : (injectiveRangeResIso inclusion inclusion_injective A).hom (3 : ℤ) = 3 :=
  injectiveRangeResIso_hom_apply inclusion inclusion_injective A 3

example : (comapSubgroupResIso projection (⊥ : Subgroup C) B).hom (3 : ℤ) = 3 :=
  comapSubgroupResIso_hom_apply projection (⊥ : Subgroup C) B 3

example :
    schreierCorestriction (⊥ : Subgroup C) B 0 ≫
        map projection (𝟙 (Rep.res projection B)) 0 =
      map (projection.subgroupComap (⊥ : Subgroup C))
          (comapSubgroupResIso projection (⊥ : Subgroup C) B).hom 0 ≫
        schreierCorestriction ((⊥ : Subgroup C).comap projection) (Rep.res projection B) 0 :=
  schreierCorestriction_comapSurjective projection projection_surjective B 0

end SchreierMorphismIntegerTests


namespace SchreierOrderedSurjectivePullbackTests

open Subgroup.RightTransversal
open scoped BigOperators

private abbrev C₂ := Multiplicative (ZMod 2)
private abbrev C₃ := Multiplicative (ZMod 3)
private abbrev G := C₂ × C₃
private abbrev G' := G × C₂
private abbrev projection : G →* C₂ := MonoidHom.fst C₂ C₃
private abbrev pi : G' →* G := MonoidHom.fst G C₂
private abbrev H : Subgroup G := projection.ker
private abbrev s : C₂ := Multiplicative.ofAdd (1 : ZMod 2)
private abbrev a : H := ⟨(1, Multiplicative.ofAdd (1 : ZMod 3)), rfl⟩
private abbrev b : H := ⟨(1, Multiplicative.ofAdd (2 : ZMod 3)), rfl⟩

private theorem projection_surjective : Function.Surjective projection :=
  fun x => ⟨(x, 1), rfl⟩
private theorem pi_surjective : Function.Surjective pi := fun x => ⟨(x, 1), rfl⟩

private def T : H.RightTransversal := default
private instance instTargetTransversalFintype : Fintype (T : Set G) :=
  @Fintype.ofFinite (T : Set G) T.2.finite_right

private theorem T_card : Fintype.card (T : Set G) = 2 :=
  (Fintype.card_congr (rightTransversalEquivCodomain projection projection_surjective T)).trans
    (by decide)

private theorem decompose_subgroup (t : (T : Set G)) (h : H) :
    T.schreierFactor t (h : G) = h ∧ T.schreierRep t (h : G) = t := by
  have he : T.2.equiv ((h : G) * (t : G)) = (h, t) :=
    T.2.equiv.apply_symm_apply (h, t)
  constructor
  · change (T.2.equiv ((t : G) * (h : G))).1 = h
    rw [mul_comm (t : G) (h : G)]
    exact congrArg Prod.fst he
  · change (T.2.equiv ((t : G) * (h : G))).2 = t
    rw [mul_comm (t : G) (h : G)]
    exact congrArg Prod.snd he

private theorem factor_tuple (t : (T : Set G)) (h₀ h₁ : H) :
    T.schreierFactorTuple t ![(h₀ : G), (h₁ : G)] = ![h₀, h₁] := by
  funext i
  fin_cases i
  · change T.schreierFactorTuple t ![(h₀ : G), (h₁ : G)] (0 : Fin 2) = h₀
    rw [schreierFactorTuple_zero]
    exact (decompose_subgroup t h₀).1
  · change T.schreierFactorTuple t ![(h₀ : G), (h₁ : G)] (1 : Fin 2) = h₁
    rw [schreierFactorTuple_one, (decompose_subgroup t h₀).2]
    exact (decompose_subgroup t h₁).1

private def word (h₀ h₁ : H) : Fin 2 → G' := ![((h₀ : G), s), ((h₁ : G), s)]

private theorem projected_word (h₀ h₁ : H) :
    (fun i : Fin 2 => pi (word h₀ h₁ i)) = ![(h₀ : G), (h₁ : G)] := by
  funext i
  fin_cases i <;> rfl

private abbrev liftedT := T.comapSurjective pi pi_surjective

private theorem projected_factors (t : (liftedT : Set G')) (h₀ h₁ : H) :
    (fun i : Fin 2 => pi.subgroupComap H (liftedT.schreierFactorTuple t (word h₀ h₁) i)) =
      ![h₀, h₁] := by
  funext i
  apply Subtype.ext
  have hi := map_comapSurjective_schreierFactorTuple pi pi_surjective T t (word h₀ h₁) i
  rw [projected_word, factor_tuple] at hi
  exact hi

private abbrev A : Rep ℤ G := Rep.trivial ℤ G ℤ

-- A genuine nonconstant cochain distinguishes factor positions by unequal integer weights.
private def orderedCochain (h : Fin 2 → H) : A :=
  ((h 0).1.2.toAdd.val : ℤ) + 4 * ((h 1).1.2.toAdd.val : ℤ)

private theorem ordered_value : orderedCochain ![a, b] = 9 := by decide
private theorem swapped_value : orderedCochain ![b, a] = 6 := by decide
private theorem drop_first_value : orderedCochain ![1, b] = 8 := by decide
private theorem drop_last_value : orderedCochain ![a, 1] = 1 := by decide

private theorem target_transfer (h₀ h₁ : H) :
    corestrictionCochain A T 2 orderedCochain ![(h₀ : G), (h₁ : G)] =
      2 * orderedCochain ![h₀, h₁] := by
  rw [corestrictionCochain_apply]
  change (∑ t : (T : Set G),
    orderedCochain (T.schreierFactorTuple t ![(h₀ : G), (h₁ : G)])) = _
  simp only [factor_tuple]
  rw [Finset.sum_const, Finset.card_univ, T_card]
  change (2 : ℕ) • orderedCochain ![h₀, h₁] = 2 * orderedCochain ![h₀, h₁]
  simp [nsmul_eq_mul]

private def pulledCochain : (Fin 2 → H.comap pi) → Rep.res pi A :=
  fun h => orderedCochain (fun i => pi.subgroupComap H (h i))

private theorem pulled_transfer (h₀ h₁ : H) :
    corestrictionCochain (Rep.res pi A) liftedT 2 pulledCochain (word h₀ h₁) =
      2 * orderedCochain ![h₀, h₁] := by
  have hp := congrFun (corestrictionCochain_comapSurjective pi pi_surjective A T 2
    orderedCochain) (word h₀ h₁)
  rw [projected_word] at hp
  exact hp.symm.trans (target_transfer h₀ h₁)

example : Function.Surjective pi := pi_surjective

example : ∃ k : G', k ≠ 1 ∧ pi k = 1 := by
  refine ⟨(1, s), ?_, rfl⟩
  intro h
  have hs : s = 1 := congrArg Prod.snd h
  exact (by decide : s ≠ 1) hs

example : H ≠ ⊤ ∧ H ≠ ⊥ := by
  constructor
  · intro hh
    have hs : (s, (1 : C₃)) ∈ H := by rw [hh]; trivial
    change s = 1 at hs
    exact (by decide : s ≠ 1) hs
  · intro hh
    have ha : (a : G) ∈ (⊥ : Subgroup G) := hh ▸ a.property
    have hz : (a : G) = 1 := ha
    have hv := congrArg (fun x : G => x.2.toAdd) hz
    exact (by decide : (1 : ZMod 3) ≠ 0) hv

example : a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b := by decide

example : word a b 0 ≠ 1 ∧ word a b 1 ≠ 1 := by
  constructor <;> intro h
  · have ha : (a : G) = 1 := congrArg Prod.fst h
    have hv := congrArg (fun x : G => x.2.toAdd) ha
    exact (by decide : (1 : ZMod 3) ≠ 0) hv
  · have hb : (b : G) = 1 := congrArg Prod.fst h
    have hv := congrArg (fun x : G => x.2.toAdd) hb
    exact (by decide : (2 : ZMod 3) ≠ 0) hv

example (t : (liftedT : Set G')) :
    pi.subgroupComap H (liftedT.schreierFactorTuple t (word a b) 0) = a ∧
      pi.subgroupComap H (liftedT.schreierFactorTuple t (word a b) 1) = b :=
  ⟨congrFun (projected_factors t a b) 0, congrFun (projected_factors t a b) 1⟩

example : orderedCochain ![a, b] = 9 ∧ orderedCochain ![b, a] = 6 :=
  ⟨ordered_value, swapped_value⟩

example : corestrictionCochain (Rep.res pi A) liftedT 2 pulledCochain (word a b) = 18 := by
  rw [pulled_transfer, ordered_value]
  norm_num

example : corestrictionCochain (Rep.res pi A) liftedT 2 pulledCochain (word b a) = 12 := by
  rw [pulled_transfer, swapped_value]
  norm_num

example : corestrictionCochain (Rep.res pi A) liftedT 2 pulledCochain (word 1 b) = 16 := by
  rw [pulled_transfer, drop_first_value]
  norm_num

example : corestrictionCochain (Rep.res pi A) liftedT 2 pulledCochain (word a 1) = 2 := by
  rw [pulled_transfer, drop_last_value]
  norm_num

example : corestrictionCochain (Rep.res pi A) liftedT 2 pulledCochain (word a b) ≠ 0 := by
  rw [pulled_transfer, ordered_value]
  norm_num

end SchreierOrderedSurjectivePullbackTests
