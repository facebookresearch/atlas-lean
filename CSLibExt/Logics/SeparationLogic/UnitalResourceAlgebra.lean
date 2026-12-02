/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.SeparationLogic.ResourceAlgebra

/-!
# Unital resource algebras

A resource algebra is unital when it has a valid left identity fixed by its core.
A partial commutative monoid gives a unital resource algebra by adjoining an
absorbing invalid element to totalize its composition.

## References

* Ralf Jung, Robbert Krebbers, Jacques-Henri Jourdan, Aleš Bizjak, Lars Birkedal, and Derek Dreyer,
  *Iris from the ground up: a modular foundation for higher-order concurrent separation logic*,
  Journal of Functional Programming **28**, e20 (2018), §2.1 and Figure 3.
  <https://doi.org/10.1017/S0956796818000151>
-/

public section

namespace Cslib.ResourceAlgebra

variable {M : Type*}

/-- **Unit of a resource algebra.** A resource `e` is a unit of `R` if it is valid, its
composition with every resource on its right leaves that resource unchanged, and its core is
`e` embedded into `WithOne M`. In particular, an absent core does not qualify.

Source: Jung, Krebbers, Jourdan, Bizjak, Birkedal, and Dreyer (2018), §2.1 and Figure 3. -/
def IsUnit (R : ResourceAlgebra M) (e : M) : Prop :=
  R.Valid e ∧ (∀ a, R.mul e a = a) ∧ R.pcore e = ↑e

/-- **Characterization of a resource-algebra unit.** A resource is a unit exactly when it is
valid, acts as a left identity, and has itself as its core. -/
theorem isUnit_iff {R : ResourceAlgebra M} {e : M} :
    R.IsUnit e ↔ R.Valid e ∧ (∀ a, R.mul e a = a) ∧ R.pcore e = ↑e := Iff.rfl

/-- **Total core for a unital resource algebra.** Given a unit `e` of a resource algebra,
each resource has a core in the carrier that extends `e`. -/
theorem exists_pcore_of_unit [R : ResourceAlgebra M] {e : M} (he : R.IsUnit e) (a : M) :
    ∃ c : M, pcore a = ↑c ∧ e ∣ c :=
  pcore_mono he.2.2 (Dvd.intro a (he.2.1 a))

/-- **Totalization of a partial commutative monoid.** Suppose `op` is a commutative
`Option`-valued operation on `M`, has a left unit `e`, and is associative with undefined
intermediate products propagated by `Option.bind`. There is a resource algebra on `Option M`
whose product on `some a` and `some b` is `op a b` and whose `none` is absorbing and the only
invalid element. Its unit is `some e`, and every core is `some e` embedded in `WithOne (Option M)`.
-/
theorem exists_of_partialCommMonoid (op : M → M → Option M) (e : M)
    (unit : ∀ a, op e a = some a)
    (comm : ∀ a b, op a b = op b a)
    (assoc : ∀ a b c, (op a b).bind (fun ab => op ab c) = (op b c).bind (op a)) :
    ∃ R : ResourceAlgebra (Option M),
      (∀ a b, R.mul (some a) (some b) = op a b) ∧
      (∀ a, R.mul none a = none) ∧
      (∀ a, R.Valid a ↔ a.isSome) ∧
      R.IsUnit (some e) ∧
      (∀ a, R.pcore a = ↑(some e)) := by
  let mul (a b : Option M) := a.bind fun a => b.bind (op a)
  have hunit (a) : mul (some e) a = a := by
    cases a with
    | none => rfl
    | some a => exact unit a
  let R : ResourceAlgebra (Option M) :=
    { mul := mul
      mul_assoc := by
        intro a b c
        cases a <;> cases b <;> cases c <;>
          first | rfl | apply Option.bind_fun_none | apply assoc
      mul_comm := by
        intro a b
        cases a <;> cases b <;> first | rfl | apply comm
      Valid := fun a => a.isSome
      pcore := fun _ => ↑(some e)
      pcore_mul := by
        intro a c hc
        obtain rfl := WithOne.coe_injective hc.symm
        exact hunit a
      pcore_idem := fun {_ _} hc => hc
      pcore_mono := by
        intro a b c hc _
        obtain rfl := WithOne.coe_injective hc.symm
        exact ⟨some e, rfl, some e, (hunit (some e)).symm⟩
      valid_mul_left := fun h => Option.isSome_of_isSome_bind h }
  exact ⟨R, fun _ _ => rfl, fun _ => rfl, fun _ => Iff.rfl, ⟨rfl, hunit, rfl⟩, fun _ => rfl⟩

end Cslib.ResourceAlgebra
