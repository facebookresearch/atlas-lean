/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Group.WithOne.Defs
public import Mathlib.Basic.Finite.Defs

/-!
# Green's relations and `𝒥`-trivial monoids

Green's relations `𝓛`, `𝓡`, `𝓙` and `𝓗` on a semigroup, the corresponding
triviality predicates, and the theorem that in a finite semigroup the
`𝓗`-class of an idempotent is a group with that idempotent as identity.
-/

@[expose] public section

namespace Cslib.GreensRelationsWanted

/-- Green's L-relation on a semigroup `S`: `s` and `t` are L-related when
each is a left multiple of the other over `S¹` (here `WithOne S`, which
induces the same relations as the classical `S¹`).
Source: J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa
(eds.), _Handbook of Formal Languages_, vol. 1, Springer, 1997, pp. 679–746,
§2.8 (Green's relations). -/
public def greensL (S : Type*) [Semigroup S] (s t : S) : Prop :=
  ∃ x y : WithOne S, (s : WithOne S) = x * (t : WithOne S) ∧
    (t : WithOne S) = y * (s : WithOne S)

/-- Green's R-relation on a semigroup `S`: `s` and `t` are R-related when
each is a right multiple of the other over `S¹` (here `WithOne S`).
Source: J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa
(eds.), _Handbook of Formal Languages_, vol. 1, Springer, 1997, pp. 679–746,
§2.8 (Green's relations). -/
public def greensR (S : Type*) [Semigroup S] (s t : S) : Prop :=
  ∃ x y : WithOne S, (s : WithOne S) = (t : WithOne S) * x ∧
    (t : WithOne S) = (s : WithOne S) * y

/-- Green's J-relation on a semigroup `S`: `s` and `t` are J-related when
each is a two-sided multiple of the other over `S¹` (here `WithOne S`).
Source: J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa
(eds.), _Handbook of Formal Languages_, vol. 1, Springer, 1997, pp. 679–746,
§2.8 (Green's relations). -/
public def greensJ (S : Type*) [Semigroup S] (s t : S) : Prop :=
  ∃ x y u v : WithOne S, (s : WithOne S) = x * (t : WithOne S) * y ∧
    (t : WithOne S) = u * (s : WithOne S) * v

/-- Green's H-relation on a semigroup `S`: `s` and `t` are H-related when
they are both R-related and L-related.
Source: J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa
(eds.), _Handbook of Formal Languages_, vol. 1, Springer, 1997, pp. 679–746,
§2.8 (Green's relations). -/
public def greensH (S : Type*) [Semigroup S] (s t : S) : Prop :=
  greensR S s t ∧ greensL S s t

/-- The H-class of `e` in a semigroup `S`: the set of elements H-related
to `e`.
Source: J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa
(eds.), _Handbook of Formal Languages_, vol. 1, Springer, 1997, pp. 679–746,
§2.8 (Green's relations). -/
public def greensHClass (S : Type*) [Semigroup S] (e : S) : Set S :=
  { s | greensH S s e }

/-- A semigroup is L-trivial when Green's L-relation is the identity relation.
Source: J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa
(eds.), _Handbook of Formal Languages_, vol. 1, Springer, 1997, pp. 679–746,
§2.8. -/
public def IsLTrivial (S : Type*) [Semigroup S] : Prop :=
  ∀ s t : S, greensL S s t ↔ s = t

/-- A semigroup is R-trivial when Green's R-relation is the identity relation.
Source: J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa
(eds.), _Handbook of Formal Languages_, vol. 1, Springer, 1997, pp. 679–746,
§2.8. -/
public def IsRTrivial (S : Type*) [Semigroup S] : Prop :=
  ∀ s t : S, greensR S s t ↔ s = t

/-- A semigroup (in particular a monoid) is J-trivial when Green's J-relation
is the identity relation.
Source: J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa
(eds.), _Handbook of Formal Languages_, vol. 1, Springer, 1997, pp. 679–746,
§2.8. -/
public def IsJTrivial (S : Type*) [Semigroup S] : Prop :=
  ∀ s t : S, greensJ S s t ↔ s = t

/-- A semigroup is H-trivial when Green's H-relation is the identity relation.
Source: J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa
(eds.), _Handbook of Formal Languages_, vol. 1, Springer, 1997, pp. 679–746,
§2.8. -/
public def IsHTrivial (S : Type*) [Semigroup S] : Prop :=
  ∀ s t : S, greensH S s t ↔ s = t

/-- In a finite semigroup, the H-class of an idempotent `e` is a group with
identity `e`: its subtype carries a `Group` structure whose identity element
is `e` and whose multiplication agrees with the semigroup multiplication.
Source: J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa
(eds.), _Handbook of Formal Languages_, vol. 1, Springer, 1997, pp. 679–746,
§2.8 (Green's relations). -/
public theorem_wanted greens_h_class_idempotent_is_group
    (S : Type*) [Semigroup S] [Finite S] (e : S) (he : IsIdempotentElem e) :
    ∃ (_ : Group ↥(greensHClass S e)) (hmem : e ∈ greensHClass S e),
      (1 : ↥(greensHClass S e)) = ⟨e, hmem⟩ ∧
      ∀ a b : ↥(greensHClass S e),
        ((a * b : ↥(greensHClass S e)).1 = a.1 * b.1)

end Cslib.GreensRelationsWanted
