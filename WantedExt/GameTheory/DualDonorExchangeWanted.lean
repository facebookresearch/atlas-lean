/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Sym.Sym2

/-!
# Dual-donor exchange pools and exchanges
-/

namespace MetaMathlibExt

@[expose] public section

inductive DualDonorBloodType
  | O | A | B | AB
  deriving DecidableEq

def dualDonorBloodTypeCompatible (donor patient : DualDonorBloodType) : Prop :=
  donor = patient ∨ donor = .O ∨ patient = .AB

instance instPartialOrderDualDonorBloodType : PartialOrder DualDonorBloodType where
  le patient donor := dualDonorBloodTypeCompatible donor patient
  le_refl X := Or.inl rfl
  le_trans X Y Z := by
    cases X <;> cases Y <;> cases Z <;> simp_all [dualDonorBloodTypeCompatible]
  le_antisymm X Y := by
    cases X <;> cases Y <;> simp_all [dualDonorBloodTypeCompatible]

def dualDonorTripleCompatible (X Y Z : DualDonorBloodType) : Prop :=
  dualDonorBloodTypeCompatible Y X ∧ dualDonorBloodTypeCompatible Z X

def DualDonorExchangePool : Type :=
  {n : DualDonorBloodType → DualDonorBloodType → DualDonorBloodType → ℕ //
    (∀ X Y Z, n X Y Z = n X Z Y) ∧
      ∀ X Y Z, dualDonorTripleCompatible X Y Z → n X Y Z = 0}

structure DualDonorExchangeData (K : ℕ) where
  patient : Fin K → DualDonorBloodType
  donor : Fin K × Fin 2 → DualDonorBloodType
  assignment : (Fin K × Fin 2) ≃ (Fin K × Fin 2)

def dualDonorTripleType (K : ℕ) (e : DualDonorExchangeData K) (i : Fin K) :
    DualDonorBloodType × Sym2 DualDonorBloodType :=
  (e.patient i, Sym2.mk (e.donor (i, 0)) (e.donor (i, 1)))

/-- **Dual-donor exchanges in an exchange pool.** Blood types are exactly `O`, `A`, `B`,
and `AB`; a donor can donate to a patient exactly when their types agree, the donor has
type `O`, or the patient has type `AB`. A triple is compatible when both its donors can
donate to its patient. Pools have natural-number multiplicities, symmetric in the two
donors, and zero on compatible triples.

For `K ≥ 2`, this defines the set of `K`-way exchanges in `E`. Participants are indexed
by `Fin K`, and their unordered triple types must respect the pool's multiplicities.
The assignment bijects the `2K` donor identities with the two recipient slots of each
patient, and every assigned donor must be compatible with that patient. The set may be
empty. Donor positions and recipient slots are labels; they impose no restriction on
retaining an own donor.

Source: Haluk Ergin, Tayfun Sönmez and M. Utku Ünver, "Dual-donor organ exchange",
Econometrica 85 (2017), 1645–1671, Section 4, Definition 1 and Figure 3, and Sections 3–5.
https://doi.org/10.3982/ECTA13971 -/
def_wanted dual_donor_exchanges (E : DualDonorExchangePool) (K : ℕ) (hK : 2 ≤ K) :
  {exchanges : Set (DualDonorExchangeData K) //
    ∀ e, e ∈ exchanges ↔
      (∀ X Y Z, (Finset.univ.filter fun i =>
        dualDonorTripleType K e i = (X, Sym2.mk Y Z)).card ≤ E.val X Y Z) ∧
      ∀ d : Fin K × Fin 2,
        dualDonorBloodTypeCompatible (e.donor d) (e.patient (e.assignment d).1)}

end

end MetaMathlibExt
