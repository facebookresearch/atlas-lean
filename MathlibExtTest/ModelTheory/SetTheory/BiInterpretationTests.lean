/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.SetTheory.BiInterpretation

/-! Clients for the Zermelo bi-interpretation results and finite tuple codings. -/

open FirstOrder FirstOrder.Language FirstOrder.Language.SetMembership

set_option maxHeartbeats 50000

example (M : MembershipStructure) : setMembershipLanguage.Structure M := inferInstance

private def twoPoints : MembershipStructure :=
  ⟨Bool, membershipStructure (fun x y => x = false ∧ y = true)⟩

example : twoPoints.mem false true := ⟨rfl, rfl⟩

example : ¬twoPoints.IsTransitiveClass {true} := by
  intro h
  exact Bool.noConfusion (h false true ⟨rfl, rfl⟩ rfl)

example : twoPoints.IsInternalOrdinal true := by
  constructor
  · intro x y hxy hy
    exact False.elim (Bool.noConfusion (hxy.2.symm.trans hy.1))
  · intro y hy x z hxz hz
    exact False.elim (Bool.noConfusion (hz.2.symm.trans hy.1))

private abbrev onePoint : Set twoPoints := {true}

example :
    (twoPoints.restrict onePoint).str = Substructure.inducedStructure
      (S := { carrier := onePoint, fun_mem := fun f => Empty.elim f }) :=
  twoPoints.restrict_str_eq_inducedStructure onePoint

example : (inclusionCoding twoPoints onePoint).arity = 1 := rfl

example : (inclusionCoding twoPoints onePoint).domain (fun _ => true) := rfl

example :
    ((inclusionCoding twoPoints onePoint).decode ⟨fun _ => true, rfl⟩).val = true :=
  rfl

example : (inclusionCoding twoPoints onePoint).Equality (fun _ => true) :=
  ⟨rfl, rfl, rfl⟩

example : ¬(inclusionCoding twoPoints onePoint).Membership (fun _ => true) := by
  rintro ⟨_, _, h⟩
  exact Bool.noConfusion h.1

private abbrev allPoints : Set twoPoints := Set.univ

example : (inclusionCoding twoPoints allPoints).IsInterpretation := by
  apply inclusionCoding_isInterpretation
  simpa only [allPoints, Set.mem_univ, Set.ofPred_true] using
    (Set.definable_univ (A := (Set.univ : Set twoPoints)) (L := setMembershipLanguage))

private def constantCoding : ModelCoding twoPoints twoPoints where
  arity := 0
  domain _ := True
  decode _ := false

example : ¬constantCoding.IsInterpretation := by
  intro h
  obtain ⟨_, he⟩ := h.1 true
  exact Bool.noConfusion he

example : constantCoding.RoundTrip constantCoding (fun _ => false) :=
  ⟨fun _ => trivial, trivial, rfl⟩

example : ¬constantCoding.RoundTrip constantCoding (fun _ => true) := by
  rintro ⟨_, _, h⟩
  exact Bool.noConfusion h

private def oneElement : MembershipStructure :=
  ⟨Unit, membershipStructure (fun _ _ => False)⟩

/-- The carrier of the one-element structure is a subsingleton (its `Unit` carrier,
seen through the bundled coercion). -/
private instance : Subsingleton (↑oneElement) := inferInstanceAs (Subsingleton Unit)

private abbrev singletonCoding : ModelCoding oneElement oneElement where
  arity := 0
  domain _ := True
  decode _ := ()

private abbrev singletonScheme : InterpretationScheme where
  arity := 0
  domain := ⊤
  equality := ⊤
  membership := ⊥

private theorem singletonScheme_realizes : singletonScheme.Realizes singletonCoding := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro x
    exact Formula.realize_top.symm
  · intro x
    rw [Formula.realize_top]
    exact ⟨fun _ => trivial, fun _ => ⟨trivial, trivial, rfl⟩⟩
  · intro x
    rw [Formula.realize_bot]
    exact ⟨fun ⟨_, _, h⟩ => h, False.elim⟩

private theorem singleton_roundTrip :
    UniformRoundTrip singletonScheme singletonScheme ⊤ singletonCoding singletonCoding := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [Formula.realize_top]
  exact ⟨fun _ => trivial, fun _ => ⟨fun _ => trivial, trivial, Subsingleton.elim _ _⟩⟩

example : ¬UniformRoundTrip singletonScheme singletonScheme ⊥ singletonCoding singletonCoding := by
  rintro ⟨_, _, h⟩
  exact Formula.realize_bot.mp ((h (fun _ => ())).mp ⟨fun _ => trivial, trivial, rfl⟩)

example : ¬LogicallyDistinct.{0} zermeloTheory zermeloTheory :=
  fun h => h (fun _ => Iff.rfl)

example :
    ∃ D : Set zfSetMembershipStructure.{0},
      (inclusionCoding zfSetMembershipStructure D).IsInterpretation ∧
        ¬@Theory.Model _ D (zfSetMembershipStructure.restrict D).str replacementTheory := by
  obtain ⟨D, hD, _, _, _, _, hR, _⟩ :=
    exists_biInterpretable_innerModel zfSetMembershipStructure.{0} zfSet_model_zfTheory
  exact ⟨D, inclusionCoding_isInterpretation zfSetMembershipStructure D hD, hR⟩

example :
    ∃ M N : MembershipStructure.{0}, WellFounded M.mem ∧ WellFounded N.mem ∧
      M.BiInterpretable N ∧ ¬Nonempty (M ≃[setMembershipLanguage] N) := by
  obtain ⟨M, N, _, _, _, _, hM, hN, hbi, hne⟩ :=
    exists_wellFounded_biInterpretable_zermelo_models.{0}
  exact ⟨M, N, hM, hN, hbi, hne⟩

example : ¬SemanticallyTight.{0} zermeloTheory := zermelo_not_semanticallyTight.1

example : ¬SemanticallySolid.{0} zermeloTheory := zermelo_not_semanticallyTight.2

example : ¬Tight.{0} zermeloTheory := zermelo_not_tight.1

example :
    ∃ T U : MembershipTheory, LogicallyDistinct.{0} T U ∧
      ∃ (S R : InterpretationScheme)
        (φ : MembershipFormula (Unit ⊕ (Fin R.arity × Fin S.arity)))
        (ψ : MembershipFormula (Unit ⊕ (Fin S.arity × Fin R.arity))),
        UniformBiInterpretation.{0} T U S R φ ψ := by
  obtain ⟨T, U, _, _, hne, ⟨S, R, φ, ψ, h⟩⟩ := zermelo_not_tight.{0}.2
  exact ⟨T, U, hne, S, R, φ, ψ, h⟩

example :
    @Theory.Model setMembershipLanguage ZFSet.{0} zfSetMembershipStructure.str zermeloTheory := by
  let := zfSetMembershipStructure.{0}.str
  exact ((model_zfTheory_iff ZFSet.{0}).mp zfSet_model_zfTheory).1

example : zfSetMembershipStructure.IsTransitiveClass {y | y ∈ (∅ : ZFSet.{0})} :=
  (isTransitiveClass_zfSet_iff _).mpr ZFSet.isTransitive_empty

example : zfSetMembershipStructure.IsInternalOrdinal (∅ : ZFSet.{0}) :=
  (isInternalOrdinal_zfSet_iff _).mpr ZFSet.isOrdinal_empty

private theorem singleton_decode_surjective : Function.Surjective singletonCoding.decode :=
  fun x => ⟨⟨Fin.elim0, trivial⟩, Subsingleton.elim _ x⟩

example : singletonCoding.IsInterpretation :=
  singletonScheme_realizes.isInterpretation singleton_decode_surjective

example :
    Set.univ.Definable setMembershipLanguage {v | singletonCoding.RoundTrip singletonCoding v} :=
  singleton_roundTrip.definable

example : oneElement.BiInterpretable oneElement :=
  (biInterpretable_of_uniformWitness singletonScheme singletonScheme ⊤ ⊤ _ _
    singleton_decode_surjective singleton_decode_surjective singletonScheme_realizes
    singletonScheme_realizes singleton_roundTrip singleton_roundTrip).symm

example (h : SemanticallySolid.{0} zermeloTheory) : SemanticallyTight.{0} zermeloTheory :=
  h.semanticallyTight

example (x : ZFSet.{0}) : ¬zfSetMembershipStructure.mem x (∅ : ZFSet.{0}) :=
  fun h => ZFSet.notMem_empty x ((zfSetMembershipStructure_mem _ _).mp h)
