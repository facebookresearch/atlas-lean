/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.Topology.Irreducible
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Sober

/-!
# Irreducible components through a point and minimal primes of the local ring

* `AlgebraicGeometry.Scheme.exists_equiv_minimalPrimes_stalk_and_existsUnique_iff`: for a scheme
  `X` and a point `x`, the irreducible components of `X` through `x` correspond bijectively to the
  minimal primes of the local ring `𝒪_{X,x}`, a component going to the prime of its generic point;
  in particular exactly one component passes through `x` if and only if `𝒪_{X,x}` has a unique
  minimal prime.

The map `Spec 𝒪_{X,x} ⟶ X` is an embedding onto the generalizations of `x`. A closed irreducible
subset of the sober space `X` is the closure of its generic point, and it is a component exactly
when that point has no proper generalization; through the embedding, these points through `x` are
the primes of `𝒪_{X,x}` with no proper generalization in `Spec 𝒪_{X,x}`, which are its minimal
primes.

Reference: the Stacks project, Schemes, Lemmas 26.11.1 (Tag 01IS) and 26.13.2 (Tag 01J7), as used
in Groupoid Schemes, Lemma 39.7.4 (Tag 047M).
-/

@[expose] public section

universe u

open AlgebraicGeometry Topology

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) (x : X)

-- A prime is minimal exactly when it has no proper generalization in the spectrum.
private theorem mem_minimalPrimes_iff_forall_specializes {R : Type u} [CommRing R]
    (p : PrimeSpectrum R) : p.asIdeal ∈ minimalPrimes R ↔ ∀ q : PrimeSpectrum R, q ⤳ p → q = p := by
  constructor
  · intro h q hq
    have hle : q.asIdeal ≤ p.asIdeal := (PrimeSpectrum.le_iff_specializes q p).2 hq
    exact PrimeSpectrum.ext (le_antisymm hle (h.2 ⟨q.2, bot_le⟩ hle))
  · intro h
    refine ⟨⟨p.2, bot_le⟩, fun q hq hle => ?_⟩
    have := h ⟨q, hq.1⟩ ((PrimeSpectrum.le_iff_specializes ⟨q, hq.1⟩ p).1 hle)
    exact (congrArg PrimeSpectrum.asIdeal this).ge

-- The closure of the image of a point of `Spec 𝒪_{X,x}` is an irreducible component of `X` exactly
-- when that point is a minimal prime.
private theorem closure_fromSpecStalk_mem_irreducibleComponents_iff
    (p : PrimeSpectrum (X.presheaf.stalk x)) :
    closure {X.fromSpecStalk x p} ∈ irreducibleComponents X ↔
      p.asIdeal ∈ minimalPrimes (X.presheaf.stalk x) := by
  have hemb := (X.fromSpecStalk x).isEmbedding
  have hrange : ∀ y, y ⤳ x → y ∈ Set.range (X.fromSpecStalk x) := fun y hy => by
    rw [Scheme.range_fromSpecStalk]; exact hy
  have hpx : X.fromSpecStalk x p ⤳ x := by
    have := Set.mem_range_self (f := X.fromSpecStalk x) p
    rw [Scheme.range_fromSpecStalk] at this
    exact this
  rw [mem_minimalPrimes_iff_forall_specializes]
  constructor
  · intro hZ q hq
    have hq' : X.fromSpecStalk x q ⤳ X.fromSpecStalk x p := hq.map (X.fromSpecStalk x).continuous
    have hsub : closure {X.fromSpecStalk x p} ⊆ closure {X.fromSpecStalk x q} :=
      hq'.closure_subset
    have heq : closure {X.fromSpecStalk x q} = closure {X.fromSpecStalk x p} :=
      (hZ.2 isIrreducible_singleton.closure hsub).antisymm hsub
    exact hemb.injective (inseparable_iff_closure_eq.2 heq).eq
  · intro hmin
    refine ⟨isIrreducible_singleton.closure, fun T hT hle => ?_⟩
    have hη := hT.isGenericPoint_genericPoint_closure
    have hpT : X.fromSpecStalk x p ∈ closure T := subset_closure (hle (subset_closure rfl))
    have h1 : hT.genericPoint ⤳ X.fromSpecStalk x p := hη.specializes hpT
    obtain ⟨q, hq⟩ := hrange _ (h1.trans hpx)
    rw [← hq] at h1
    have h2 : q ⤳ (p : Spec (X.presheaf.stalk x)) := hemb.isInducing.specializes_iff.1 h1
    have hqp := hmin q h2
    subst hqp
    rw [hq, hη.def]
    exact subset_closure

-- The bijection, from minimal primes of the stalk to irreducible components through `x`.
private noncomputable def componentOfMinimalPrime :
    minimalPrimes (X.presheaf.stalk x) → {Z : Set X // Z ∈ irreducibleComponents X ∧ x ∈ Z} :=
  fun p => ⟨closure {X.fromSpecStalk x ⟨p.1, Ideal.IsMinimalPrime.isPrime p.2⟩},
    (closure_fromSpecStalk_mem_irreducibleComponents_iff X x _).2 p.2, by
      have := Set.mem_range_self (f := X.fromSpecStalk x) ⟨p.1, Ideal.IsMinimalPrime.isPrime p.2⟩
      rw [Scheme.range_fromSpecStalk] at this
      exact specializes_iff_mem_closure.1 this⟩

-- The map `componentOfMinimalPrime` is bijective.
private theorem bijective_componentOfMinimalPrime :
    Function.Bijective (componentOfMinimalPrime X x) := by
  have hemb := (X.fromSpecStalk x).isEmbedding
  constructor
  · intro p q h
    have h' := congrArg Subtype.val h
    have := hemb.injective (inseparable_iff_closure_eq.2 h').eq
    exact Subtype.ext (congrArg PrimeSpectrum.asIdeal this)
  · rintro ⟨Z, hZ, hxZ⟩
    have hirr := hZ.1
    have hξ := hirr.isGenericPoint_genericPoint_closure
    rw [(isClosed_of_mem_irreducibleComponents Z hZ).closure_eq] at hξ
    have hξx : hirr.genericPoint ⤳ x := hξ.specializes hxZ
    have hmem : hirr.genericPoint ∈ Set.range (X.fromSpecStalk x) := by
      rw [Scheme.range_fromSpecStalk]; exact hξx
    obtain ⟨q, hq⟩ := hmem
    have hcl : closure {X.fromSpecStalk x q} = Z := by rw [hq]; exact hξ.def
    have hmin : q.asIdeal ∈ minimalPrimes (X.presheaf.stalk x) :=
      (closure_fromSpecStalk_mem_irreducibleComponents_iff X x q).1 (hcl ▸ hZ)
    exact ⟨⟨q.asIdeal, hmin⟩, Subtype.ext hcl⟩

-- Unique existence transfers along a bijection of subtypes.
private theorem existsUnique_of_equiv {α β : Type*} {P : α → Prop} {Q : β → Prop}
    (e : {a // P a} ≃ {b // Q b}) : (∃! a, P a) → ∃! b, Q b := by
  rintro ⟨a, ha, hu⟩
  refine ⟨(e ⟨a, ha⟩).1, (e ⟨a, ha⟩).2, fun b hb => ?_⟩
  have h2 : e.symm ⟨b, hb⟩ = ⟨a, ha⟩ := Subtype.ext (hu _ (e.symm ⟨b, hb⟩).2)
  rw [← h2, Equiv.apply_symm_apply]

/-- **Irreducible components through a point and minimal primes.** Let `X` be a scheme and `x` a
point of `X`. Sending an irreducible component `Z` of `X` with `x ∈ Z` to the prime ideal of the
local ring `𝒪_{X,x}` that corresponds to the generic point of `Z` is a bijection from the
irreducible components of `X` through `x` onto the minimal prime ideals of `𝒪_{X,x}`: under the map
`Spec 𝒪_{X,x} ⟶ X`, the prime `e Z` goes to a point whose closure is `Z`. In particular, exactly
one irreducible component of `X` passes through `x` if and only if `𝒪_{X,x}` has exactly one
minimal prime ideal. -/
theorem exists_equiv_minimalPrimes_stalk_and_existsUnique_iff :
    (∃ e : {Z : Set X // Z ∈ irreducibleComponents X ∧ x ∈ Z} ≃ minimalPrimes (X.presheaf.stalk x),
      ∀ Z, closure {X.fromSpecStalk x ⟨(e Z).1, Ideal.IsMinimalPrime.isPrime (e Z).2⟩} = Z.1) ∧
    ((∃! Z, Z ∈ irreducibleComponents X ∧ x ∈ Z) ↔
      ∃! p, p ∈ minimalPrimes (X.presheaf.stalk x)) := by
  let e := (Equiv.ofBijective _ (bijective_componentOfMinimalPrime X x)).symm
  refine ⟨⟨e, fun Z => ?_⟩, existsUnique_of_equiv e, existsUnique_of_equiv e.symm⟩
  exact congrArg Subtype.val (Equiv.ofBijective_apply_symm_apply (componentOfMinimalPrime X x)
    (bijective_componentOfMinimalPrime X x) Z)

end AlgebraicGeometry.Scheme
