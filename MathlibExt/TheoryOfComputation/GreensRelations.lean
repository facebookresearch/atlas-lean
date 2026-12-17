/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Group.WithOne.Defs
public import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# Green's relations and the group of an idempotent

Green's relations `𝓛`, `𝓡` and `𝓗` on a semigroup and the `𝓗`-class of an
idempotent. In a finite semigroup, this class carries a group structure with
the idempotent as identity and the original multiplication. The proof constructs
inverses from divisibility witnesses and does not use finiteness.

Source: J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa
(eds.), _Handbook of Formal Languages_, vol. 1, Springer, 1997, pp. 679–746,
§2.8 (Green's relations).
-/

@[expose] public section

namespace MetaMathlibExt

/-- **Green's relation $\mathcal{L}$.**
Green's L-relation on a semigroup `S`: `s` and `t` are L-related when
each is a left multiple of the other over `S¹` (here `WithOne S`, which
induces the same relations as the classical `S¹`).
Source: J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa
(eds.), _Handbook of Formal Languages_, vol. 1, Springer, 1997, pp. 679–746,
§2.8 (Green's relations). -/
public def greensL (S : Type*) [Semigroup S] (s t : S) : Prop :=
  ∃ x y : WithOne S, (s : WithOne S) = x * (t : WithOne S) ∧
    (t : WithOne S) = y * (s : WithOne S)

/-- **Green's relation $\mathcal{R}$.**
Green's R-relation on a semigroup `S`: `s` and `t` are R-related when
each is a right multiple of the other over `S¹` (here `WithOne S`).
Source: J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa
(eds.), _Handbook of Formal Languages_, vol. 1, Springer, 1997, pp. 679–746,
§2.8 (Green's relations). -/
public def greensR (S : Type*) [Semigroup S] (s t : S) : Prop :=
  ∃ x y : WithOne S, (s : WithOne S) = (t : WithOne S) * x ∧
    (t : WithOne S) = (s : WithOne S) * y

/-- **Green's relation $\mathcal{H}$.**
Green's H-relation on a semigroup `S`: `s` and `t` are H-related when
they are both R-related and L-related.
Source: J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa
(eds.), _Handbook of Formal Languages_, vol. 1, Springer, 1997, pp. 679–746,
§2.8 (Green's relations). -/
public def greensH (S : Type*) [Semigroup S] (s t : S) : Prop :=
  greensR S s t ∧ greensL S s t

/-- **$\mathcal{H}$-class of an element.**
The H-class of `e` in a semigroup `S`: the set of elements H-related
to `e`.
Source: J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa
(eds.), _Handbook of Formal Languages_, vol. 1, Springer, 1997, pp. 679–746,
§2.8 (Green's relations). -/
public def greensHClass (S : Type*) [Semigroup S] (e : S) : Set S :=
  { s | greensH S s e }

private theorem hclass_identities (S : Type*) [Semigroup S] (e a : S)
    (he : IsIdempotentElem e) (ha : a ∈ greensHClass S e) :
    e * a = a ∧ a * e = a := by
  rcases ha with ⟨⟨x, _, hx, _⟩, ⟨y, _, hy, _⟩⟩
  constructor
  · apply WithOne.coe_injective
    change (e : WithOne S) * a = (a : WithOne S)
    rw [hx, ← mul_assoc, ← WithOne.coe_mul, he.eq]
  · apply WithOne.coe_injective
    change (a : WithOne S) * e = (a : WithOne S)
    rw [hy, mul_assoc, ← WithOne.coe_mul, he.eq]

private theorem hclass_of_inverse (S : Type*) [Semigroup S] (e a b : S)
    (hea : e * a = a) (hae : a * e = a) (hab : a * b = e) (hba : b * a = e) :
    a ∈ greensHClass S e := by
  refine ⟨⟨a, b, ?_, ?_⟩, ⟨a, b, ?_, ?_⟩⟩
  · simpa only [← WithOne.coe_mul, WithOne.coe_inj] using hea.symm
  · simpa only [← WithOne.coe_mul, WithOne.coe_inj] using hab.symm
  · simpa only [← WithOne.coe_mul, WithOne.coe_inj] using hae.symm
  · simpa only [← WithOne.coe_mul, WithOne.coe_inj] using hba.symm

private theorem hclass_inverse (S : Type*) [Semigroup S] (e a : S)
    (he : IsIdempotentElem e) (ha : a ∈ greensHClass S e) :
    ∃ b : S, b ∈ greensHClass S e ∧ b * a = e ∧ a * b = e := by
  obtain ⟨hea, hae⟩ := hclass_identities S e a he ha
  rcases ha with ⟨⟨_, y, _, hy⟩, ⟨_, x, _, hx⟩⟩
  have he' : (e : WithOne S) * e = e := by
    simpa only [← WithOne.coe_mul, WithOne.coe_inj] using he.eq
  have hea' : (e : WithOne S) * a = a := by
    simpa only [← WithOne.coe_mul, WithOne.coe_inj] using hea
  have hae' : (a : WithOne S) * e = a := by
    simpa only [← WithOne.coe_mul, WithOne.coe_inj] using hae
  obtain ⟨b, hb⟩ : ∃ b : S, (b : WithOne S) = (e : WithOne S) * x * e := by
    cases x using WithOne.recOneCoe with
    | one => exact ⟨e, by simp only [mul_one, he']⟩
    | coe t => exact ⟨e * t * e, by simp only [WithOne.coe_mul]⟩
  have heb' : (e : WithOne S) * b = b := by
    rw [hb, ← mul_assoc, ← mul_assoc, he']
  have hbe' : (b : WithOne S) * e = b := by
    rw [hb, mul_assoc, he']
  have hba' : (b : WithOne S) * a = e := by
    rw [hb, mul_assoc, hea', mul_assoc, ← hx, he']
  have hab' : (a : WithOne S) * b = e := by
    calc
      (a : WithOne S) * b = (a : WithOne S) * b * e := by
        rw [mul_assoc, hbe']
      _ = (a : WithOne S) * b * ((a : WithOne S) * y) := by rw [← hy]
      _ = (a : WithOne S) * ((b : WithOne S) * a) * y := by
        simp only [mul_assoc]
      _ = (e : WithOne S) := by rw [hba', hae', ← hy]
  have heb : e * b = b := WithOne.coe_injective heb'
  have hbe : b * e = b := WithOne.coe_injective hbe'
  have hba : b * a = e := WithOne.coe_injective hba'
  have hab : a * b = e := WithOne.coe_injective hab'
  exact ⟨b, hclass_of_inverse S e b a heb hbe hba hab, hba, hab⟩

private theorem hclass_mul (S : Type*) [Semigroup S] (e a b : S)
    (he : IsIdempotentElem e) (ha : a ∈ greensHClass S e)
    (hb : b ∈ greensHClass S e) : a * b ∈ greensHClass S e := by
  obtain ⟨hea, _⟩ := hclass_identities S e a he ha
  obtain ⟨heb, hbe⟩ := hclass_identities S e b he hb
  obtain ⟨a', ha', ha'a, haa'⟩ := hclass_inverse S e a he ha
  obtain ⟨b', _, hb'b, hbb'⟩ := hclass_inverse S e b he hb
  obtain ⟨hea', _⟩ := hclass_identities S e a' he ha'
  apply hclass_of_inverse S e (a * b) (b' * a')
  · rw [← mul_assoc, hea]
  · rw [mul_assoc, hbe]
  · calc
      (a * b) * (b' * a') = a * ((b * b') * a') := by simp only [mul_assoc]
      _ = e := by rw [hbb', hea', haa']
  · calc
      (b' * a') * (a * b) = b' * ((a' * a) * b) := by simp only [mul_assoc]
      _ = e := by rw [ha'a, heb, hb'b]

/-- **The $\mathcal{H}$-class of an idempotent of a finite semigroup is a group.**
In a finite semigroup, the H-class of an idempotent `e` is a group with
identity `e`: its subtype carries a `Group` structure whose identity element
is `e` and whose multiplication agrees with the semigroup multiplication.
Source: J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa
(eds.), _Handbook of Formal Languages_, vol. 1, Springer, 1997, pp. 679–746,
§2.8 (Green's relations). -/
public theorem greens_h_class_idempotent_is_group
    (S : Type*) [Semigroup S] [Finite S] (e : S) (he : IsIdempotentElem e) :
    ∃ (_ : Group ↥(greensHClass S e)) (hmem : e ∈ greensHClass S e),
      (1 : ↥(greensHClass S e)) = ⟨e, hmem⟩ ∧
      ∀ a b : ↥(greensHClass S e),
        ((a * b : ↥(greensHClass S e)).1 = a.1 * b.1)
    := by
  classical
  have hmem : e ∈ greensHClass S e :=
    hclass_of_inverse S e e e he.eq he.eq he.eq he.eq
  let : Mul ↥(greensHClass S e) :=
    ⟨fun a b => ⟨a.1 * b.1, hclass_mul S e a.1 b.1 he a.2 b.2⟩⟩
  let : One ↥(greensHClass S e) := ⟨⟨e, hmem⟩⟩
  have hinv : ∀ a : ↥(greensHClass S e), ∃ b : ↥(greensHClass S e), b.1 * a.1 = e := by
    intro a
    obtain ⟨b, hb, hba, _⟩ := hclass_inverse S e a.1 he a.2
    exact ⟨⟨b, hb⟩, hba⟩
  let : Inv ↥(greensHClass S e) := ⟨fun a => Classical.choose (hinv a)⟩
  let : Group ↥(greensHClass S e) := Group.ofLeftAxioms
    (fun a b c => Subtype.ext (mul_assoc a.1 b.1 c.1))
    (fun a => Subtype.ext (hclass_identities S e a.1 he a.2).1)
    (fun a => Subtype.ext (Classical.choose_spec (hinv a)))
  exact ⟨inferInstance, hmem, rfl, fun _ _ => rfl⟩

end MetaMathlibExt

namespace Cslib.GreensRelationsWanted

@[deprecated (since := "2026-12-06")] alias greensL := MetaMathlibExt.greensL
@[deprecated (since := "2026-12-06")] alias greensR := MetaMathlibExt.greensR
@[deprecated (since := "2026-12-06")] alias greensH := MetaMathlibExt.greensH
@[deprecated (since := "2026-12-06")] alias greensHClass := MetaMathlibExt.greensHClass
@[deprecated (since := "2026-12-06")] alias greens_h_class_idempotent_is_group :=
  MetaMathlibExt.greens_h_class_idempotent_is_group

end Cslib.GreensRelationsWanted
