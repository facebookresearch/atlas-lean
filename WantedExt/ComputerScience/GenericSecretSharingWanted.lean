/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Protocols.SecretSharing.Additive
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

open scoped BigOperators

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Probability.PMF (uniformOfFintype)

/-- Enumerate a nonempty coalition for its additive sharing. -/
noncomputable def genericCoalitionIndex {P : Type*} (J : Finset P) (hJ : J.Nonempty) :
    J ≃ Fin (J.card - 1 + 1) := by
  have hcard : 1 ≤ J.card := Finset.card_pos.mpr hJ
  exact (Fintype.equivFin J).trans
    (finCongr (by simpa only [Fintype.card_coe] using (Nat.sub_add_cancel hcard).symm))

/-- One seed bit for each of the first `|J| - 1` members of every authorized coalition. -/
abbrev GenericSeed {P : Type*} (A : Finset (Finset P)) :=
  (J : A) → Fin (J.1.card - 1) → ZMod 2

/-- A coalition observes exactly the incidences of its members with authorized coalitions. -/
abbrev GenericObservedPieces {P : Type*} (A : Finset (Finset P)) (S : Finset P) :=
  (J : A) × {i : J.1 // (i : P) ∈ S}

/-- The piece assigned to member `i` in the independent additive sharing for `J`. -/
noncomputable def genericPiece {P : Type*} (A : Finset (Finset P))
    (hEmpty : (∅ : Finset P) ∉ A) (r : GenericSeed A) (z : ZMod 2) (J : A) (i : J.1) :
    ZMod 2 :=
  Fin.snoc (α := fun _ => ZMod 2) (r J) (z - ∑ k, r J k)
    (genericCoalitionIndex J.1
      (Finset.nonempty_iff_ne_empty.mpr (fun h => hEmpty (h ▸ J.2))) i)

/-- All pieces held by members of `S`, indexed without padding. -/
noncomputable def genericView {P : Type*} (A : Finset (Finset P))
    (hEmpty : (∅ : Finset P) ∉ A) (S : Finset P) (r : GenericSeed A) (z : ZMod 2) :
    GenericObservedPieces A S → ZMod 2 :=
  fun x => genericPiece A hEmpty r z x.1 x.2.1

open scoped Classical in
/-- **Secret sharing for every monotone access structure.** For a finite party type `P`,
let `A` be an upward-closed family of authorized coalitions excluding the empty coalition.
The Ito–Saito–Nishizeki construction independently additively shares a bit secret over
`ZMod 2` among the members of every `J ∈ A`, giving each party all its incident pieces.
Uniform sampling on `GenericSeed A` means all seed bits, across all coalitions, are independent
and uniform. The local algorithm is the `Fin.snoc` construction of `additive_sharing_spec`;
an authorized singleton has no seed bits and receives the secret itself.

Every authorized coalition reconstructs by summing the pieces of any authorized subcoalition,
for every seed and secret. Every unauthorized coalition's complete observed-piece vector is
uniform, so its law is independent of the secret. A party receives one bit for each authorized
coalition containing it, at most `2 ^ (|P| - 1)` bits. This bound is attained when all nonempty
coalitions are authorized, so this construction's share size can be exponential.
Empty party types and empty authorization families are permitted.

Source: Amos Beimel, “Secret-Sharing Schemes: A Survey”, Coding and Cryptology,
Lecture Notes in Computer Science, Springer, 2011, pp. 11–46, Section 3.3
(the construction of Ito, Saito and Nishizeki). -/
theorem_wanted genericSecretSharing {P : Type*} [Fintype P] (A : Finset (Finset P))
    (hMono : Monotone (fun S : Finset P => S ∈ A)) (hEmpty : (∅ : Finset P) ∉ A) :
    (∀ (S : Finset P), S ∈ A → ∀ (J : A) (hJS : J.1 ⊆ S)
      (r : GenericSeed A) (z : ZMod 2),
      ∑ i : J.1, genericView A hEmpty S r z ⟨J, i, hJS i.2⟩ = z) ∧
    (∀ (S : Finset P), S ∉ A → ∀ z : ZMod 2,
      (uniformOfFintype (GenericSeed A)).map (fun r => genericView A hEmpty S r z) =
        uniformOfFintype (GenericObservedPieces A S → ZMod 2)) ∧
    (∀ p : P,
      Fintype.card {J : A // p ∈ J.1} = (A.filter (fun J => p ∈ J)).card ∧
      Fintype.card {J : A // p ∈ J.1} ≤ 2 ^ (Fintype.card P - 1)) ∧
    (∀ p : P,
      Fintype.card {J : ((Finset.univ : Finset (Finset P)).erase ∅) // p ∈ J.1} =
        2 ^ (Fintype.card P - 1))

end Cslib.Crypto.Protocols.SecretSharing

end
