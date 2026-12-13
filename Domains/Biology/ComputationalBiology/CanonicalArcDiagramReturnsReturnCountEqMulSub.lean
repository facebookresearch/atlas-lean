/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TopologicalRNAStructures

/-!
# Counting canonical arc diagrams with a return

`WantedExt.Biology.ComputationalBiology.CanonicalArcDiagramReturnsWanted.HasCrossing` and
`WantedExt.Biology.ComputationalBiology.CanonicalArcDiagramReturnsWanted.IsCanonical`
describe canonical arc diagrams.
`WantedExt.Biology.ComputationalBiology.CanonicalArcDiagramReturnsWanted.HasReturn`
requires an arc endpoint and a closed cut.
`WantedExt.Biology.ComputationalBiology.CanonicalArcDiagramReturnsWanted.diagramCount` and
`WantedExt.Biology.ComputationalBiology.CanonicalArcDiagramReturnsWanted.returnCount`
count these finite collections.

## Main results

`WantedExt.Biology.ComputationalBiology.CanonicalArcDiagramReturnsWanted.returnCount_eq_mul_sub`
splits a diagram at its return into a canonical prefix and suffix. Partitioning prefixes
according to whether their final vertex is isolated gives the subtraction in the formula.

## References

E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
proof of Proposition 2 (the count in the numerator of equation (7.7)).
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.CanonicalArcDiagramReturnsWanted

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures (IsStructure)
open MetaMathlibExt (PartialChordDiagram)

variable {n : ℕ}

/-- A `k`-crossing has distinct increasing left endpoints followed by distinct increasing
right endpoints, paired in the same order.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§1 (definition of a `k`-crossing). -/
def HasCrossing (D : PartialChordDiagram n) (k : ℕ) : Prop :=
  ∃ l r : Fin k → Fin n, StrictMono l ∧ StrictMono r ∧
    (∀ s t, l s < r t) ∧ ∀ t, D.val (l t) = r t

/-- A `k`-noncrossing diagram with minimum arc length four and minimum stack length `σ`.
The arc and stack requirements are those of `TopologicalRNAStructures.IsStructure`.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§1 (definition of a `k`-noncrossing, `σ`-canonical structure). -/
def IsCanonical (D : PartialChordDiagram n) (k σ : ℕ) : Prop :=
  ¬ HasCrossing D k ∧ IsStructure 4 σ D

/-- The one-based position `i` is a return when it is the right endpoint of an arc and
no arc crosses the cut immediately after it. The endpoint condition excludes gaps.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§1 and §4 (irreducible subdiagrams and their right endpoints). -/
def HasReturn (D : PartialChordDiagram n) (i : ℕ) : Prop :=
  (∃ j : Fin n, j.val + 1 = i ∧ D.val j < j) ∧
    ∀ j : Fin n, j.val < i → (D.val j).val < i

/-- The number `Tₖ,σ(n)` of canonical diagrams at length `n`.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§4 (the coefficients of the total generating function). -/
noncomputable def diagramCount (k σ n : ℕ) : ℕ :=
  Nat.card {D : PartialChordDiagram n // IsCanonical D k σ}

/-- The number of canonical diagrams at length `n` with a return at one-based position `i`.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§4 (the count `aᵢ(n)`). -/
noncomputable def returnCount (k σ n i : ℕ) : ℕ :=
  Nat.card {D : PartialChordDiagram n // IsCanonical D k σ ∧ HasReturn D i}

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures

private theorem partner_partner (n : ℕ) (D : PartialChordDiagram n) (j : Fin n) :
    D.val (D.val j) = j := by
  exact congrArg (fun p : Equiv.Perm (Fin n) => p j) D.property

private theorem suffix_closed (n i : ℕ) (D : PartialChordDiagram n)
    (h : ∀ j : Fin n, j.val < i → (D.val j).val < i)
    (j : Fin n) (hj : i ≤ j.val) : i ≤ (D.val j).val := by
  by_contra hn
  have hc := h (D.val j) (by omega)
  rw [partner_partner] at hc
  omega

private def prefixVertex (n i : ℕ) (hi : i ≤ n) (j : Fin i) : Fin n :=
  ⟨j.val, lt_of_lt_of_le j.isLt hi⟩

private def prefixDiagram (n i : ℕ) (D : PartialChordDiagram n) (hi : i ≤ n)
    (hc : ∀ j : Fin n, j.val < i → (D.val j).val < i) : PartialChordDiagram i := by
  let f : Fin i → Fin i := fun j =>
    ⟨(D.val (prefixVertex n i hi j)).val, hc _ j.isLt⟩
  have hf : Function.Involutive f := by
    intro j
    apply Fin.ext
    change (D.val (prefixVertex n i hi (f j))).val = j.val
    have he : prefixVertex n i hi (f j) = D.val (prefixVertex n i hi j) := by
      apply Fin.ext
      rfl
    rw [he, partner_partner]
    rfl
  exact ⟨hf.toPerm f, by ext j; exact congrArg Fin.val (hf j)⟩

private theorem prefixDiagram_apply (n i : ℕ) (D : PartialChordDiagram n) (hi : i ≤ n)
    (hc : ∀ j : Fin n, j.val < i → (D.val j).val < i) (j : Fin i) :
    prefixVertex n i hi ((prefixDiagram n i D hi hc).val j) =
      D.val (prefixVertex n i hi j) := by
  rfl

private theorem prefix_arc_iff (n i : ℕ) (D : PartialChordDiagram n) (hi : i ≤ n)
    (hc : ∀ j : Fin n, j.val < i → (D.val j).val < i) (a b : ℕ) (hb : b < i) :
    IsArcAt (prefixDiagram n i D hi hc) a b ↔ IsArcAt D a b := by
  constructor
  · rintro ⟨ha, hb, hab, he⟩
    refine ⟨lt_of_lt_of_le ha hi, lt_of_lt_of_le hb hi, hab, ?_⟩
    exact congrArg (prefixVertex n i hi) he
  · rintro ⟨ha, _, hab, he⟩
    have hai : a < i := lt_trans hab hb
    refine ⟨hai, hb, hab, ?_⟩
    apply Fin.ext
    change (D.val ⟨a, ha⟩).val = b
    exact congrArg Fin.val he

private theorem canonical_prefix (n i k σ : ℕ) (D : PartialChordDiagram n) (hi : i ≤ n)
    (hc : ∀ j : Fin n, j.val < i → (D.val j).val < i)
    (hD : IsCanonical D k σ) : IsCanonical (prefixDiagram n i D hi hc) k σ := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨l, r, hl, hr, hlr, he⟩
    apply hD.1
    refine ⟨fun t => prefixVertex n i hi (l t), fun t => prefixVertex n i hi (r t),
      hl, hr, hlr, ?_⟩
    intro t
    exact congrArg (prefixVertex n i hi) (he t)
  · intro j hj
    exact hD.2.1 (prefixVertex n i hi j) hj
  · intro j hj houter t ht
    have houterD : ¬ (1 ≤ (prefixVertex n i hi j : ℕ) ∧
        IsArcAt D ((prefixVertex n i hi j : ℕ) - 1)
          ((D.val (prefixVertex n i hi j) : ℕ) + 1)) := by
      rintro ⟨hjpos, ha, hb, hab, he⟩
      have hleft : (j : ℕ) - 1 < i := by omega
      have hright := hc ⟨(j : ℕ) - 1, ha⟩ hleft
      change D.val ⟨j.val - 1, ha⟩ = ⟨(D.val (prefixVertex n i hi j) : ℕ) + 1, hb⟩ at he
      rw [he] at hright
      apply houter
      refine ⟨hjpos, (prefix_arc_iff n i D hi hc _ _ hright).mpr ?_⟩
      exact ⟨ha, hb, hab, he⟩
    obtain ⟨ha, hb, hab, he⟩ := hD.2.2 (prefixVertex n i hi j) hj houterD t ht
    have hb' : (D.val (prefixVertex n i hi j) : ℕ) - t < i := by
      have hp := ((prefixDiagram n i D hi hc).val j).isLt
      change (D.val (prefixVertex n i hi j) : ℕ) < i at hp
      omega
    exact (prefix_arc_iff n i D hi hc _ _ hb').mpr ⟨ha, hb, hab, he⟩

private theorem return_last_iff (n : ℕ) (D : PartialChordDiagram n) (hn : 1 ≤ n) :
    HasReturn D n ↔ D.val ⟨n - 1, by omega⟩ ≠ ⟨n - 1, by omega⟩ := by
  constructor
  · rintro ⟨⟨j, hj, hp⟩, _⟩ he
    have hj' : j = ⟨n - 1, by omega⟩ := by apply Fin.ext; change j.val = n - 1; omega
    rw [hj'] at hp
    exact (ne_of_lt hp) he
  · intro he
    refine ⟨⟨⟨n - 1, by omega⟩, by simp; omega, ?_⟩, fun j _ => (D.val j).isLt⟩
    have hp := (D.val ⟨n - 1, by omega⟩).isLt
    have hne : (D.val ⟨n - 1, by omega⟩).val ≠ n - 1 := fun h => he (Fin.ext h)
    change (D.val ⟨n - 1, by omega⟩).val < n - 1
    omega

private def suffixVertex (n i : ℕ) (hi : i ≤ n) (j : Fin (n - i)) : Fin n :=
  ⟨i + j.val, by omega⟩

private def suffixDiagram (n i : ℕ) (D : PartialChordDiagram n) (hi : i ≤ n)
    (hc : ∀ j : Fin n, j.val < i → (D.val j).val < i) : PartialChordDiagram (n - i) := by
  let f : Fin (n - i) → Fin (n - i) := fun j =>
    ⟨(D.val (suffixVertex n i hi j)).val - i, by
      have hp := (D.val (suffixVertex n i hi j)).isLt
      have hp2 := suffix_closed n i D hc (suffixVertex n i hi j) (by dsimp [suffixVertex]; omega)
      omega⟩
  have hf : Function.Involutive f := by
    intro j
    apply Fin.ext
    have he : suffixVertex n i hi (f j) = D.val (suffixVertex n i hi j) := by
      apply Fin.ext
      change i + ((D.val (suffixVertex n i hi j)).val - i) =
        (D.val (suffixVertex n i hi j)).val
      have hp := suffix_closed n i D hc (suffixVertex n i hi j) (by dsimp [suffixVertex]; omega)
      omega
    change (D.val (suffixVertex n i hi (f j))).val - i = j.val
    rw [he, partner_partner]
    dsimp [suffixVertex]
    omega
  exact ⟨hf.toPerm f, by ext j; exact congrArg Fin.val (hf j)⟩

private theorem suffixDiagram_apply (n i : ℕ) (D : PartialChordDiagram n) (hi : i ≤ n)
    (hc : ∀ j : Fin n, j.val < i → (D.val j).val < i) (j : Fin (n - i)) :
    suffixVertex n i hi ((suffixDiagram n i D hi hc).val j) =
      D.val (suffixVertex n i hi j) := by
  apply Fin.ext
  change i + ((D.val (suffixVertex n i hi j)).val - i) =
    (D.val (suffixVertex n i hi j)).val
  have hp := suffix_closed n i D hc (suffixVertex n i hi j) (by dsimp [suffixVertex]; omega)
  omega

private def gluePartner (i m : ℕ) (D : PartialChordDiagram i) (E : PartialChordDiagram m)
    (j : Fin (i + m)) : Fin (i + m) :=
  if hj : j.val < i then
    ⟨(D.val ⟨j.val, hj⟩).val, by have hp := (D.val ⟨j.val, hj⟩).isLt; omega⟩
  else
    ⟨i + (E.val ⟨j.val - i, by omega⟩).val, by
      have hp := (E.val ⟨j.val - i, by omega⟩).isLt
      omega⟩

private theorem gluePartner_left (i m : ℕ) (D : PartialChordDiagram i)
    (E : PartialChordDiagram m) (j : Fin i) :
    gluePartner i m D E (j.castAdd m) = (D.val j).castAdd m := by
  apply Fin.ext
  simp [gluePartner, j.isLt]

private theorem gluePartner_right (i m : ℕ) (D : PartialChordDiagram i)
    (E : PartialChordDiagram m) (j : Fin m) :
    gluePartner i m D E (j.natAdd i) = (E.val j).natAdd i := by
  apply Fin.ext
  simp [gluePartner]

private def glueDiagram (i m : ℕ) (D : PartialChordDiagram i)
    (E : PartialChordDiagram m) : PartialChordDiagram (i + m) := by
  have hf : Function.Involutive (gluePartner i m D E) := by
    intro j
    by_cases hj : j.val < i
    · have he : j = (⟨j.val, hj⟩ : Fin i).castAdd m := rfl
      rw [he, gluePartner_left, gluePartner_left, partner_partner]
    · have he : j = (⟨j.val - i, by omega⟩ : Fin m).natAdd i := by
        apply Fin.ext
        dsimp
        omega
      rw [he, gluePartner_right, gluePartner_right, partner_partner]
  exact ⟨hf.toPerm (gluePartner i m D E), by ext j; exact congrArg Fin.val (hf j)⟩

private theorem glueDiagram_left (i m : ℕ) (D : PartialChordDiagram i)
    (E : PartialChordDiagram m) (j : Fin i) :
    (glueDiagram i m D E).val (j.castAdd m) = (D.val j).castAdd m :=
  gluePartner_left i m D E j

private theorem glueDiagram_right (i m : ℕ) (D : PartialChordDiagram i)
    (E : PartialChordDiagram m) (j : Fin m) :
    (glueDiagram i m D E).val (j.natAdd i) = (E.val j).natAdd i :=
  gluePartner_right i m D E j

private theorem glueDiagram_closed (i m : ℕ) (D : PartialChordDiagram i)
    (E : PartialChordDiagram m) :
    ∀ j : Fin (i + m), j.val < i → ((glueDiagram i m D E).val j).val < i := by
  intro j hj
  have he : j = (⟨j.val, hj⟩ : Fin i).castAdd m := rfl
  rw [he, glueDiagram_left]
  exact (D.val ⟨j.val, hj⟩).isLt

private theorem suffix_arc_iff (n i : ℕ) (D : PartialChordDiagram n) (hi : i ≤ n)
    (hc : ∀ j : Fin n, j.val < i → (D.val j).val < i) (a b : ℕ) (hb : b < n - i) :
    IsArcAt (suffixDiagram n i D hi hc) a b ↔ IsArcAt D (i + a) (i + b) := by
  constructor
  · rintro ⟨ha, hb, hab, he⟩
    refine ⟨by omega, by omega, by omega, ?_⟩
    have hh := congrArg (suffixVertex n i hi) he
    rw [suffixDiagram_apply] at hh
    exact hh
  · rintro ⟨ha, hb', hab, he⟩
    have hai : a < n - i := by omega
    refine ⟨hai, hb, by omega, ?_⟩
    apply Fin.ext
    change (D.val ⟨i + a, ha⟩).val - i = b
    have hv := congrArg Fin.val he
    dsimp at hv
    omega

private theorem canonical_suffix (n i k σ : ℕ) (D : PartialChordDiagram n) (hi : i ≤ n)
    (hc : ∀ j : Fin n, j.val < i → (D.val j).val < i)
    (hD : IsCanonical D k σ) : IsCanonical (suffixDiagram n i D hi hc) k σ := by
  let S := suffixDiagram n i D hi hc
  have hmono : StrictMono (suffixVertex n i hi) := by
    intro a b hab
    change i + a.val < i + b.val
    exact Nat.add_lt_add_left hab i
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨l, r, hl, hr, hlr, he⟩
    apply hD.1
    refine ⟨fun t => suffixVertex n i hi (l t), fun t => suffixVertex n i hi (r t),
      hmono.comp hl, hmono.comp hr, fun s t => hmono (hlr s t), ?_⟩
    intro t
    have hh := congrArg (suffixVertex n i hi) (he t)
    rw [suffixDiagram_apply] at hh
    exact hh
  · intro j hj
    have hj' : suffixVertex n i hi j < D.val (suffixVertex n i hi j) := by
      rw [← suffixDiagram_apply n i D hi hc j]
      exact hmono hj
    have hh := hD.2.1 _ hj'
    rw [← suffixDiagram_apply n i D hi hc j] at hh
    simpa only [suffixVertex, Nat.add_sub_add_left] using hh
  · intro j hj houter t ht
    have hj' : suffixVertex n i hi j < D.val (suffixVertex n i hi j) := by
      rw [← suffixDiagram_apply n i D hi hc j]
      exact hmono hj
    have houterD : ¬ (1 ≤ (suffixVertex n i hi j : ℕ) ∧
        IsArcAt D ((suffixVertex n i hi j : ℕ) - 1)
          ((D.val (suffixVertex n i hi j) : ℕ) + 1)) := by
      rintro ⟨hjpos, ha, hb, hab, he⟩
      have hv := congrArg Fin.val he
      dsimp only [Fin.val_mk] at hv
      rw [← suffixDiagram_apply n i D hi hc j] at hb hab hv
      change i + j.val - 1 < n at ha
      change i + (S.val j).val + 1 < n at hb
      change i + j.val - 1 < i + (S.val j).val + 1 at hab
      change (D.val ⟨i + j.val - 1, ha⟩).val = i + (S.val j).val + 1 at hv
      have he' : D.val ⟨i + j.val - 1, ha⟩ = ⟨i + (S.val j).val + 1, hb⟩ := Fin.ext hv
      by_cases hjzero : j.val = 0
      · have hleft : i + j.val - 1 < i := by dsimp [suffixVertex] at hjpos; omega
        have hh := hc ⟨i + j.val - 1, ha⟩ hleft
        rw [he'] at hh
        dsimp at hh
        omega
      · apply houter
        have hbi : (S.val j).val + 1 < n - i := by omega
        refine ⟨by omega, (suffix_arc_iff n i D hi hc (j.val - 1) ((S.val j).val + 1) hbi).mpr ?_⟩
        have hp : i + (j.val - 1) = i + j.val - 1 := by omega
        rw [hp]
        exact ⟨ha, hb, hab, he'⟩
    obtain ⟨ha, hb, hab, he⟩ := hD.2.2 _ hj' houterD t ht
    have hv := congrArg Fin.val he
    dsimp only [Fin.val_mk] at hv
    rw [← suffixDiagram_apply n i D hi hc j] at hb hab hv
    change i + j.val + t < n at ha
    change i + (S.val j).val - t < n at hb
    change i + j.val + t < i + (S.val j).val - t at hab
    change (D.val ⟨i + j.val + t, ha⟩).val = i + (S.val j).val - t at hv
    have he' : D.val ⟨i + j.val + t, ha⟩ = ⟨i + (S.val j).val - t, hb⟩ := Fin.ext hv
    have hs := suffix_closed n i D hc ⟨i + j.val + t, ha⟩ (by dsimp; omega)
    rw [he'] at hs
    change i ≤ i + (S.val j).val - t at hs
    have hjlt : j.val < (S.val j).val := hj
    have ht' : t ≤ (S.val j).val := by omega
    have hp : i + (S.val j).val - t = i + ((S.val j).val - t) := by omega
    refine (suffix_arc_iff n i D hi hc _ _ (by have hh := (S.val j).isLt; omega)).mpr ?_
    change IsArcAt D (i + (j.val + t)) (i + ((S.val j).val - t))
    rw [← Nat.add_assoc, ← hp]
    exact ⟨ha, hb, hab, he'⟩

private theorem glue_arc_left (i m : ℕ) (D : PartialChordDiagram i)
    (E : PartialChordDiagram m) (a b : ℕ) (h : IsArcAt D a b) :
    IsArcAt (glueDiagram i m D E) a b := by
  obtain ⟨ha, hb, hab, he⟩ := h
  refine ⟨by omega, by omega, hab, ?_⟩
  have hh := congrArg (Fin.castAdd m) he
  rw [← glueDiagram_left] at hh
  exact hh

private theorem glue_arc_right (i m : ℕ) (D : PartialChordDiagram i)
    (E : PartialChordDiagram m) (a b : ℕ) (h : IsArcAt E a b) :
    IsArcAt (glueDiagram i m D E) (i + a) (i + b) := by
  obtain ⟨ha, hb, hab, he⟩ := h
  refine ⟨by omega, by omega, by omega, ?_⟩
  have hh := congrArg (Fin.natAdd i) he
  rw [← glueDiagram_right] at hh
  exact hh

private theorem canonical_glue (i m k σ : ℕ) (hk : 2 ≤ k)
    (D : PartialChordDiagram i) (E : PartialChordDiagram m)
    (hD : IsCanonical D k σ) (hE : IsCanonical E k σ) :
    IsCanonical (glueDiagram i m D E) k σ := by
  let G := glueDiagram i m D E
  have hc := glueDiagram_closed i m D E
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨l, r, hl, hr, hlr, he⟩
    let z : Fin k := ⟨0, by omega⟩
    by_cases hz : (l z).val < i
    · have hrz : (r z).val < i := by simpa only [he z] using hc (l z) hz
      have hleft (t : Fin k) : (l t).val < i := by
        have hh := hlr t z
        change (l t).val < (r z).val at hh
        omega
      have hright (t : Fin k) : (r t).val < i := by
        simpa only [he t] using hc (l t) (hleft t)
      apply hD.1
      refine ⟨fun t => ⟨(l t).val, hleft t⟩, fun t => ⟨(r t).val, hright t⟩,
        hl, hr, hlr, ?_⟩
      intro t
      have ht := he t
      have hl' : l t = (⟨(l t).val, hleft t⟩ : Fin i).castAdd m := rfl
      rw [hl', glueDiagram_left] at ht
      apply Fin.ext
      change (D.val ⟨(l t).val, hleft t⟩).val = (r t).val
      exact congrArg Fin.val ht
    · have hrz : i ≤ (r z).val := by
        have hh := hlr z z
        change (l z).val < (r z).val at hh
        omega
      have hright (t : Fin k) : i ≤ (r t).val := by
        have hh := hlr z t
        change (l z).val < (r t).val at hh
        omega
      have hleft (t : Fin k) : i ≤ (l t).val := by
        by_contra hn
        have hh := hc (l t) (by omega)
        rw [he t] at hh
        change (r t).val < i at hh
        have hrt := hright t
        omega
      apply hE.1
      refine ⟨fun t => ⟨(l t).val - i, by have hh := (l t).isLt; omega⟩,
        fun t => ⟨(r t).val - i, by have hh := (r t).isLt; omega⟩, ?_, ?_, ?_, ?_⟩
      · intro s t hst
        have hh := hl hst
        have hs := hleft s
        have ht := hleft t
        change (l s).val < (l t).val at hh
        change (l s).val - i < (l t).val - i
        omega
      · intro s t hst
        have hh := hr hst
        have hs := hright s
        have ht := hright t
        change (r s).val < (r t).val at hh
        change (r s).val - i < (r t).val - i
        omega
      · intro s t
        have hh := hlr s t
        have hs := hleft s
        have ht := hright t
        change (l s).val < (r t).val at hh
        change (l s).val - i < (r t).val - i
        omega
      · intro t
        have hl' : l t = (⟨(l t).val - i, by have hh := (l t).isLt; omega⟩ : Fin m).natAdd i := by
          apply Fin.ext
          have hh := hleft t
          dsimp
          omega
        have ht := he t
        rw [hl', glueDiagram_right] at ht
        apply Fin.ext
        have hv := congrArg Fin.val ht
        dsimp only [Fin.val_natAdd] at hv
        change (E.val ⟨(l t).val - i, _⟩).val = (r t).val - i
        omega
  · intro j hj
    by_cases hjl : j.val < i
    · let a : Fin i := ⟨j.val, hjl⟩
      have he : j = a.castAdd m := rfl
      rw [he, glueDiagram_left] at hj ⊢
      exact hD.2.1 a hj
    · let a : Fin m := ⟨j.val - i, by have hh := j.isLt; omega⟩
      have he : j = a.natAdd i := by apply Fin.ext; dsimp [a]; omega
      rw [he, glueDiagram_right] at hj ⊢
      have ha : a < E.val a := by change i + a.val < i + (E.val a).val at hj; omega
      simpa only [Fin.val_natAdd, Nat.add_sub_add_left] using hE.2.1 a ha
  · intro j hj houter t ht
    by_cases hjl : j.val < i
    · let a : Fin i := ⟨j.val, hjl⟩
      have he : j = a.castAdd m := rfl
      rw [he, glueDiagram_left] at hj houter ⊢
      have hoa : ¬ (1 ≤ a.val ∧ IsArcAt D (a.val - 1) ((D.val a).val + 1)) := by
        rintro ⟨hpos, hArc⟩
        exact houter ⟨hpos, glue_arc_left i m D E _ _ hArc⟩
      exact glue_arc_left i m D E _ _ (hD.2.2 a hj hoa t ht)
    · let a : Fin m := ⟨j.val - i, by have hh := j.isLt; omega⟩
      have he : j = a.natAdd i := by apply Fin.ext; dsimp [a]; omega
      rw [he, glueDiagram_right] at hj houter ⊢
      have ha : a < E.val a := by change i + a.val < i + (E.val a).val at hj; omega
      have hoa : ¬ (1 ≤ a.val ∧ IsArcAt E (a.val - 1) ((E.val a).val + 1)) := by
        rintro ⟨hpos, hArc⟩
        apply houter
        refine ⟨by change 1 ≤ i + a.val; omega, ?_⟩
        have hp : i + (a.val - 1) = i + a.val - 1 := by omega
        have hh := glue_arc_right i m D E _ _ hArc
        rw [hp, ← Nat.add_assoc] at hh
        exact hh
      have hArc := hE.2.2 a ha hoa t ht
      have ht' : t ≤ (E.val a).val := by
        obtain ⟨_, _, hab, _⟩ := hArc
        omega
      have hp : i + (E.val a).val - t = i + ((E.val a).val - t) := by omega
      change IsArcAt G (i + a.val + t) (i + (E.val a).val - t)
      rw [hp, Nat.add_assoc]
      exact glue_arc_right i m D E _ _ hArc

private def diagramCast (a b : ℕ) (h : a = b) (D : PartialChordDiagram a) :
    PartialChordDiagram b := h ▸ D

private theorem diagramCast_apply (a b : ℕ) (h : a = b) (D : PartialChordDiagram a)
    (j : Fin b) : ((diagramCast a b h D).val j).val =
      (D.val ⟨j.val, by omega⟩).val := by
  subst b
  rfl

private theorem canonical_cast (a b k σ : ℕ) (h : a = b) (D : PartialChordDiagram a)
    (hD : IsCanonical D k σ) : IsCanonical (diagramCast a b h D) k σ := by
  subst b
  exact hD

private def joinAt (n i : ℕ) (hi : i ≤ n) (D : PartialChordDiagram i)
    (E : PartialChordDiagram (n - i)) : PartialChordDiagram n :=
  diagramCast (i + (n - i)) n (by omega) (glueDiagram i (n - i) D E)

private theorem joinAt_left (n i : ℕ) (hi : i ≤ n) (D : PartialChordDiagram i)
    (E : PartialChordDiagram (n - i)) (j : Fin i) :
    (joinAt n i hi D E).val (prefixVertex n i hi j) = prefixVertex n i hi (D.val j) := by
  apply Fin.ext
  rw [joinAt, diagramCast_apply]
  change ((glueDiagram i (n - i) D E).val (j.castAdd (n - i))).val = (D.val j).val
  rw [glueDiagram_left]
  rfl

private theorem joinAt_right (n i : ℕ) (hi : i ≤ n) (D : PartialChordDiagram i)
    (E : PartialChordDiagram (n - i)) (j : Fin (n - i)) :
    (joinAt n i hi D E).val (suffixVertex n i hi j) = suffixVertex n i hi (E.val j) := by
  apply Fin.ext
  rw [joinAt, diagramCast_apply]
  change ((glueDiagram i (n - i) D E).val (j.natAdd i)).val = i + (E.val j).val
  rw [glueDiagram_right]
  rfl

private theorem joinAt_closed (n i : ℕ) (hi : i ≤ n) (D : PartialChordDiagram i)
    (E : PartialChordDiagram (n - i)) :
    ∀ j : Fin n, j.val < i → ((joinAt n i hi D E).val j).val < i := by
  intro j hj
  have he : j = prefixVertex n i hi ⟨j.val, hj⟩ := rfl
  rw [he, joinAt_left]
  exact (D.val ⟨j.val, hj⟩).isLt

private theorem canonical_joinAt (n i k σ : ℕ) (hi : i ≤ n) (hk : 2 ≤ k)
    (D : PartialChordDiagram i) (E : PartialChordDiagram (n - i))
    (hD : IsCanonical D k σ) (hE : IsCanonical E k σ) : IsCanonical (joinAt n i hi D E) k σ :=
  canonical_cast _ _ k σ _ _ (canonical_glue i (n - i) k σ hk D E hD hE)

private theorem prefix_joinAt (n i : ℕ) (hi : i ≤ n) (D : PartialChordDiagram i)
    (E : PartialChordDiagram (n - i)) :
    prefixDiagram n i (joinAt n i hi D E) hi (joinAt_closed n i hi D E) = D := by
  apply Subtype.ext
  ext j
  have hh := prefixDiagram_apply n i (joinAt n i hi D E) hi (joinAt_closed n i hi D E) j
  rw [joinAt_left] at hh
  change ((prefixDiagram n i (joinAt n i hi D E) hi (joinAt_closed n i hi D E)).val j).val =
    (D.val j).val
  exact congrArg (fun x : Fin n => x.val) hh

private theorem suffix_joinAt (n i : ℕ) (hi : i ≤ n) (D : PartialChordDiagram i)
    (E : PartialChordDiagram (n - i)) :
    suffixDiagram n i (joinAt n i hi D E) hi (joinAt_closed n i hi D E) = E := by
  apply Subtype.ext
  ext j
  have hh := suffixDiagram_apply n i (joinAt n i hi D E) hi (joinAt_closed n i hi D E) j
  rw [joinAt_right] at hh
  have hv := congrArg Fin.val hh
  dsimp only [suffixVertex, Fin.val_mk] at hv
  omega

private theorem joinAt_split (n i : ℕ) (D : PartialChordDiagram n) (hi : i ≤ n)
    (hc : ∀ j : Fin n, j.val < i → (D.val j).val < i) :
    joinAt n i hi (prefixDiagram n i D hi hc) (suffixDiagram n i D hi hc) = D := by
  apply Subtype.ext
  ext j
  by_cases hj : j.val < i
  · have he : j = prefixVertex n i hi ⟨j.val, hj⟩ := rfl
    rw [he, joinAt_left, prefixDiagram_apply]
  · have he : j = suffixVertex n i hi ⟨j.val - i, by have hh := j.isLt; omega⟩ := by
      apply Fin.ext
      dsimp [suffixVertex]
      omega
    rw [he, joinAt_right, suffixDiagram_apply]

private theorem return_prefix_iff (n i : ℕ) (D : PartialChordDiagram n) (hi : i ≤ n)
    (hc : ∀ j : Fin n, j.val < i → (D.val j).val < i) :
    HasReturn D i ↔ HasReturn (prefixDiagram n i D hi hc) i := by
  constructor
  · rintro ⟨⟨j, hj, hp⟩, _⟩
    have hji : j.val < i := by omega
    refine ⟨⟨⟨j.val, hji⟩, hj, hp⟩, ?_⟩
    intro j _
    exact ((prefixDiagram n i D hi hc).val j).isLt
  · rintro ⟨⟨j, hj, hp⟩, _⟩
    exact ⟨⟨prefixVertex n i hi j, hj, hp⟩, hc⟩

private noncomputable def splitEquiv (n i k σ : ℕ) (hi : i ≤ n) (hk : 2 ≤ k) :
    {D : PartialChordDiagram n // IsCanonical D k σ ∧ HasReturn D i} ≃
      {D : PartialChordDiagram i // IsCanonical D k σ ∧ HasReturn D i} ×
        {E : PartialChordDiagram (n - i) // IsCanonical E k σ} where
  toFun D :=
    (⟨prefixDiagram n i D.val hi D.property.2.2,
      canonical_prefix n i k σ D.val hi D.property.2.2 D.property.1,
      (return_prefix_iff n i D.val hi D.property.2.2).mp D.property.2⟩,
    ⟨suffixDiagram n i D.val hi D.property.2.2,
      canonical_suffix n i k σ D.val hi D.property.2.2 D.property.1⟩)
  invFun p := ⟨joinAt n i hi p.1.val p.2.val,
    canonical_joinAt n i k σ hi hk p.1.val p.2.val p.1.property.1 p.2.property,
    (return_prefix_iff n i _ hi (joinAt_closed n i hi p.1.val p.2.val)).mpr
      (by rw [prefix_joinAt]; exact p.1.property.2)⟩
  left_inv D := Subtype.ext (joinAt_split n i D.val hi D.property.2.2)
  right_inv p := by
    apply Prod.ext
    · exact Subtype.ext (prefix_joinAt n i hi p.1.val p.2.val)
    · exact Subtype.ext (suffix_joinAt n i hi p.1.val p.2.val)

private theorem returnCount_split (n i k σ : ℕ) (hi : i ≤ n) (hk : 2 ≤ k) :
    returnCount k σ n i = returnCount k σ i i * diagramCount k σ (n - i) := by
  rw [returnCount, Nat.card_congr (splitEquiv n i k σ hi hk), Nat.card_prod]
  rfl

private def identityDiagram (n : ℕ) : PartialChordDiagram n := ⟨1, by simp⟩

private theorem canonical_identity (n k σ : ℕ) (hk : 2 ≤ k) :
    IsCanonical (identityDiagram n) k σ := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨l, r, _, _, hlr, he⟩
    let z : Fin k := ⟨0, by omega⟩
    have hh := hlr z z
    have hz : l z = r z := he z
    rw [hz] at hh
    exact (lt_irrefl _ hh)
  · intro j hj
    exact (lt_irrefl _ hj).elim
  · intro j hj
    exact (lt_irrefl _ hj).elim

private theorem closed_of_isolated_last (n : ℕ) (D : PartialChordDiagram n) (hn : 1 ≤ n)
    (hd : D.val ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩) :
    ∀ j : Fin n, j.val < n - 1 → (D.val j).val < n - 1 := by
  intro j hj
  by_contra hp
  have hpbound := (D.val j).isLt
  have he : D.val j = ⟨n - 1, by omega⟩ := by
    apply Fin.ext
    change (D.val j).val = n - 1
    omega
  have hh := congrArg D.val he
  rw [partner_partner, hd] at hh
  have hv := congrArg Fin.val hh
  dsimp only [Fin.val_mk] at hv
  omega

private theorem closed_of_no_return (n : ℕ) (D : PartialChordDiagram n) (hn : 1 ≤ n)
    (h : ¬ HasReturn D n) : ∀ j : Fin n, j.val < n - 1 → (D.val j).val < n - 1 := by
  have hd : D.val ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
    by_contra he
    exact h ((return_last_iff n D hn).mpr he)
  exact closed_of_isolated_last n D hn hd

private theorem joinAt_isolated_last (n : ℕ) (hn : 1 ≤ n)
    (D : PartialChordDiagram (n - 1)) :
    ¬ HasReturn (joinAt n (n - 1) (by omega) D (identityDiagram (n - (n - 1)))) n := by
  rw [return_last_iff n _ hn]
  apply not_not.mpr
  let j : Fin (n - (n - 1)) := ⟨0, by omega⟩
  have he : (⟨n - 1, by omega⟩ : Fin n) = suffixVertex n (n - 1) (by omega) j := by
    rfl
  rw [he, joinAt_right]
  rfl

private theorem suffix_one_identity (n : ℕ) (hn : 1 ≤ n) (D : PartialChordDiagram n)
    (hc : ∀ j : Fin n, j.val < n - 1 → (D.val j).val < n - 1) :
    suffixDiagram n (n - 1) D (by omega) hc = identityDiagram (n - (n - 1)) := by
  apply Subtype.ext
  ext j
  change ((suffixDiagram n (n - 1) D (by omega) hc).val j).val = j.val
  have hj := j.isLt
  have hp := ((suffixDiagram n (n - 1) D (by omega) hc).val j).isLt
  have hh : n - (n - 1) = 1 := by omega
  omega

private noncomputable def isolatedEquiv (n k σ : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k) :
    {D : PartialChordDiagram n // IsCanonical D k σ ∧ ¬ HasReturn D n} ≃
      {D : PartialChordDiagram (n - 1) // IsCanonical D k σ} where
  toFun D := ⟨prefixDiagram n (n - 1) D.val (by omega)
    (closed_of_no_return n D.val hn D.property.2),
    canonical_prefix n (n - 1) k σ D.val (by omega)
      (closed_of_no_return n D.val hn D.property.2) D.property.1⟩
  invFun D := ⟨joinAt n (n - 1) (by omega) D.val (identityDiagram (n - (n - 1))),
    canonical_joinAt n (n - 1) k σ (by omega) hk D.val _ D.property
      (canonical_identity _ k σ hk), joinAt_isolated_last n hn D.val⟩
  left_inv D := by
    apply Subtype.ext
    have hh := joinAt_split n (n - 1) D.val (by omega)
      (closed_of_no_return n D.val hn D.property.2)
    rw [suffix_one_identity n hn] at hh
    exact hh
  right_inv D := Subtype.ext (prefix_joinAt n (n - 1) (by omega) D.val _)

private theorem returnCount_last (n k σ : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k) :
    returnCount k σ n n = diagramCount k σ n - diagramCount k σ (n - 1) := by
  classical
  let C := {D : PartialChordDiagram n // IsCanonical D k σ}
  let P : C → Prop := fun D => HasReturn D.val n
  let ep : {D : C // P D} ≃ {D : PartialChordDiagram n // IsCanonical D k σ ∧ HasReturn D n} :=
    { toFun := fun D => ⟨D.val.val, D.val.property, D.property⟩
      invFun := fun D => ⟨⟨D.val, D.property.1⟩, D.property.2⟩
      left_inv := fun D => rfl
      right_inv := fun D => rfl }
  let en : {D : C // ¬ P D} ≃ {D : PartialChordDiagram n // IsCanonical D k σ ∧ ¬ HasReturn D n} :=
    { toFun := fun D => ⟨D.val.val, D.val.property, D.property⟩
      invFun := fun D => ⟨⟨D.val, D.property.1⟩, D.property.2⟩
      left_inv := fun D => rfl
      right_inv := fun D => rfl }
  have hcard := Nat.card_congr (Equiv.sumCompl P)
  rw [Nat.card_sum, Nat.card_congr ep, Nat.card_congr en,
    Nat.card_congr (isolatedEquiv n k σ hn hk)] at hcard
  change returnCount k σ n n + diagramCount k σ (n - 1) = diagramCount k σ n at hcard
  omega

/-- For `2 ≤ k`, `1 ≤ σ`, and `1 ≤ i ≤ n`, the number of canonical diagrams of length `n`
with a return at position `i` is `Tₖ,σ(n - i) * (Tₖ,σ(i) - Tₖ,σ(i - 1))`.

The prefix ending at `i` must not be obtained from a length-`i-1` diagram by appending an
isolated vertex. The suffix is an arbitrary length-`n-i` diagram.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
proof of Proposition 2 (the count in the numerator of equation (7.7)). -/
public theorem returnCount_eq_mul_sub (k σ n i : ℕ) :
    2 ≤ k → 1 ≤ σ → 1 ≤ i → i ≤ n →
    returnCount k σ n i =
      diagramCount k σ (n - i) * (diagramCount k σ i - diagramCount k σ (i - 1))
    := by
  intro hk _ hi hin
  rw [returnCount_split n i k σ hin hk, returnCount_last i k σ hi hk, Nat.mul_comm]

end WantedExt.Biology.ComputationalBiology.CanonicalArcDiagramReturnsWanted
